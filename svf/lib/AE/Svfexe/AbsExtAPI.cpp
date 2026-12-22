//===- AbsExtAPI.cpp -- Abstract Interpretation External API handler-----//
//
//                     SVF: Static Value-Flow Analysis
//
// Copyright (C) <2013->  <Yulei Sui>
//

// This program is free software: you can redistribute it and/or modify
// it under the terms of the GNU Affero General Public License as published by
// the Free Software Foundation, either version 3 of the License, or
// (at your option) any later version.

// This program is distributed in the hope that it will be useful,
// but WITHOUT ANY WARRANTY; without even the implied warranty of
// MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
// GNU Affero General Public License for more details.

// You should have received a copy of the GNU Affero General Public License
// along with this program.  If not, see <http://www.gnu.org/licenses/>.
//
//===----------------------------------------------------------------------===//


//
//  Created on: Sep 9, 2024
//      Author: Xiao Cheng, Jiawei Wang
//
//
#include "Graphs/SparseObjGraph.h"
#include "AE/Svfexe/AbsExtAPI.h"
#include "AE/Svfexe/QueryLedger.h"
#include "AE/Svfexe/RelationalOptions.h"
#include "AE/Svfexe/AEDetector.h"

#include <cmath>
#include "AE/Svfexe/AbstractInterpretation.h"
#include "Graphs/PAG.h"
#include "Util/Options.h"

#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <limits>
#include <optional>
#include <string_view>
#include <unordered_set>
#include <vector>

using namespace SVF;

namespace
{
// The strlen read reused by the detector, per thread (pre-scheduled runtime).
thread_local std::pair<const AbsExtAPI*, std::optional<std::pair<const CallICFGNode*, Interval>>> tlsStrlenRead;
} // namespace

namespace
{
struct WalkTimes
{
    std::array<std::atomic<std::uint64_t>, static_cast<unsigned>(WalkTimer::Count)> ns{}, calls{};
    const bool enabled = std::getenv("AE_WALK_TIME") != nullptr;
    ~WalkTimes()
    {
        if (!enabled)
            return;
        static const char* names[] = {"strlen", "string_copy", "memcpy", "memset", "weaken_byte_copy"};
        for (unsigned i = 0; i < static_cast<unsigned>(WalkTimer::Count); ++i)
            std::fprintf(stderr, "AE_WALK_TIME model=%s calls=%llu seconds=%.3f\n", names[i],
                         static_cast<unsigned long long>(calls[i].load()), ns[i].load() / 1e9);
    }
};
WalkTimes& walkTimes()
{
    static WalkTimes times;
    return times;
}
std::int64_t nowNs()
{
    return std::chrono::duration_cast<std::chrono::nanoseconds>(
               std::chrono::steady_clock::now().time_since_epoch()).count();
}
} // namespace

WalkTimerScope::WalkTimerScope(WalkTimer which) : which_(which)
{
    if (walkTimes().enabled)
        start_ = nowNs();
}

WalkTimerScope::~WalkTimerScope()
{
    if (start_ < 0)
        return;
    const auto i = static_cast<unsigned>(which_);
    walkTimes().ns[i].fetch_add(static_cast<std::uint64_t>(nowNs() - start_), std::memory_order_relaxed);
    walkTimes().calls[i].fetch_add(1, std::memory_order_relaxed);
}

std::optional<std::pair<const CallICFGNode*, Interval>>& AbsExtAPI::lastStrlenRead()
{
    if (tlsStrlenRead.first != this)
    {
        tlsStrlenRead.first = this;
        tlsStrlenRead.second.reset();
    }
    return tlsStrlenRead.second;
}

namespace
{
std::string_view externalName(const FunObjVar* fun)
{
    std::string_view name = fun->getName();
    if (!name.empty() && name.front() == '\1')
    {
        name.remove_prefix(1);
        if (!name.empty() && name.front() == '_')
            name.remove_prefix(1);
    }
    return name;
}

bool mayReturnNull(std::string_view name)
{
    // Classify by API contract. ALLOC_HEAP_RET also models resource handles
    // that can fail, whereas memory allocators retain the success assumption.
    static const std::unordered_set<std::string_view> nullable = {
        // Searches and tokenizers.
        "bsearch", "index", "memchr", "memmem", "memrchr", "rindex",
        "strcasestr", "strchr", "strpbrk", "strrchr", "strsep", "strstr",
        "strtok", "strtok_r", "strptime",
        // Streams, directories, file names and other resources.
        "dlerror", "dlopen", "dlsym", "fdopen", "fgets", "fgets_unlocked", "fopen",
        "fopen64", "freopen", "freopen64", "getcwd", "getmntent", "getmntent_r",
        "gets", "gzdopen", "gzgets", "initscr", "newwin", "opendir", "popen",
        "readdir", "readdir64", "realpath", "setmntent", "tempnam", "tmpfile",
        "tmpfile64", "tmpnam", "tmpnam_r", "ttyname",
        // Lookups and conversions.
        "asctime", "asctime_r", "bind_textdomain_codeset", "bindtextdomain",
        "crypt", "ctime", "ctime_r", "getenv", "getgrgid", "getgrnam",
        "gethostbyaddr", "gethostbyname", "gethostbyname2", "getlogin", "getpass",
        "getprotobyname", "getprotobynumber", "getpwent", "getpwnam", "getpwuid",
        "getservbyname", "getservbyport", "getspnam", "gmtime", "gmtime_r",
        "gnutls_check_version", "inet_ntop", "localtime", "localtime_r",
        "pthread_getspecific", "re_comp", "setlocale", "textdomain",
        "tgetstr", "tigetstr", "tgoto", "tparm", "XSetLocaleModifiers",
        // A failed pointer dynamic_cast and a previous default signal handler.
        "__dynamic_cast", "__sysv_signal", "signal",
        // memccpy returns NULL when the copied bytes contain no delimiter.
        "memccpy",
    };
    return nullable.count(name) != 0;
}

bool mayReturnSearchInterior(std::string_view name)
{
    static const std::unordered_set<std::string_view> searches = {
        "index", "memchr", "rindex", "strcasestr", "strchr", "strpbrk",
        "strrchr", "strsep", "strstr", "strtok", "strtok_r",
    };
    return searches.count(name) != 0;
}

SVF::Interval integerInterval(s64_t value)
{
    return SVF::Interval::singleton(SVF::Rational(value));
}

s64_t lowerInteger(const SVF::Interval& interval)
{
    return interval.lower().value().toInt64();
}
} // namespace
AbsExtAPI::AbsExtAPI(AbstractInterpretation* ae) : ae(ae)
{
    svfir = PAG::getPAG();
    icfg = svfir->getICFG();
    initExtFunMap();
}

void AbsExtAPI::initExtFunMap()
{
#define SSE_FUNC_PROCESS(LLVM_NAME, FUNC_NAME)                                 \
    auto sse_##FUNC_NAME = [this](const CallICFGNode* callNode) {              \
        assert(callNode->arg_size() >= 1 && "external function expects one argument"); \
        const SVFVar* argVar = callNode->getArgument(0);                       \
        const SVF::Interval argVal = ae->getInterval(argVar, callNode);         \
        SVF::Interval result = SVF::Interval::top();                          \
        if (argVal.isSingleton()) {                                           \
            u32_t rhs = lowerInteger(argVal);                                \
            result = integerInterval(FUNC_NAME(rhs));                         \
        }                                                                    \
        const SVFVar* retVar = callNode->getRetICFGNode()->getActualRet();     \
        ae->updateInterval(retVar, result, callNode);                         \
    };                                                                       \
    func_map[#FUNC_NAME] = sse_##FUNC_NAME;

    SSE_FUNC_PROCESS(isalnum, isalnum);
    SSE_FUNC_PROCESS(isalpha, isalpha);
    SSE_FUNC_PROCESS(isblank, isblank);
    SSE_FUNC_PROCESS(iscntrl, iscntrl);
    SSE_FUNC_PROCESS(isdigit, isdigit);
    SSE_FUNC_PROCESS(isgraph, isgraph);
    SSE_FUNC_PROCESS(isprint, isprint);
    SSE_FUNC_PROCESS(ispunct, ispunct);
    SSE_FUNC_PROCESS(isspace, isspace);
    SSE_FUNC_PROCESS(isupper, isupper);
    SSE_FUNC_PROCESS(isxdigit, isxdigit);
    SSE_FUNC_PROCESS(llvm.sin.f64, sin);
    SSE_FUNC_PROCESS(llvm.cos.f64, cos);
    SSE_FUNC_PROCESS(llvm.tan.f64, tan);
    SSE_FUNC_PROCESS(llvm.log.f64, log);
    SSE_FUNC_PROCESS(sinh, sinh);
    SSE_FUNC_PROCESS(cosh, cosh);
    SSE_FUNC_PROCESS(tanh, tanh);

    auto sse_svf_assert = [this](const CallICFGNode* callNode)
    {
        checkpoints.erase(callNode);
        QueryLedger::instance().visit(callNode, nullptr, "assert");
        if (ae->getInterval(callNode->getArgument(0), callNode) == SVF::Interval::singleton(SVF::Rational(1)))
        {
            SVFUtil::errs() << SVFUtil::sucMsg(
                                "The assertion is successfully verified!!\n");
        }
        else
        {
            QueryLedger::instance().alarm(callNode, nullptr, "assert");
            SVFUtil::errs()
                    << SVFUtil::errMsg("Assertion failure, this svf_assert cannot "
                               "be verified!!\n")
                    << callNode->toString() << "\n";
            assert(false);
        }
        return;
    };
    func_map["svf_assert"] = sse_svf_assert;

    auto svf_assert_eq = [this](const CallICFGNode* callNode)
    {
        const SVF::Interval arg0Val =
            ae->getInterval(callNode->getArgument(0), callNode);
        const SVF::Interval arg1Val =
            ae->getInterval(callNode->getArgument(1), callNode);
        if (arg0Val == arg1Val)
        {
            SVFUtil::errs() << SVFUtil::sucMsg(
                                "The assertion is successfully verified!!\n");
        }
        else
        {
            SVFUtil::errs()
                    << "svf_assert_eq Fail. " << callNode->toString() << "\n";
            assert(false);
        }
        return;
    };
    func_map["svf_assert_eq"] = svf_assert_eq;

    auto svf_print = [&](const CallICFGNode* callNode)
    {
        assert(callNode->arg_size() >= 2 && "svf_print expects two arguments");
        std::string text = strRead(callNode->getArgument(1), callNode);
        SVF::Interval itv = ae->getInterval(callNode->getArgument(0), callNode);
        std::cout << "Text: " << text
                  << ", Value: " << callNode->getArgument(0)->toString()
                  << ", PrintVal: " << itv.toString()
                  << ", Loc:" << callNode->getSourceLoc() << std::endl;
        return;
    };
    func_map["svf_print"] = svf_print;

    auto svf_set_value = [&](const CallICFGNode* callNode)
    {
        assert(callNode->arg_size() >= 3 && "set_value expects three arguments");
        const SVF::Interval lbVal =
            ae->getInterval(callNode->getArgument(1), callNode);
        const SVF::Interval ubVal =
            ae->getInterval(callNode->getArgument(2), callNode);
        assert(lbVal.isSingleton() && ubVal.isSingleton());
        SVF::Interval num = SVF::Interval::closed(lbVal.singletonValue(),
            ubVal.singletonValue());
        ae->updateInterval(callNode->getArgument(0), num, callNode);
        const ICFGNode* node =
            SVFUtil::cast<ValVar>(callNode->getArgument(0))->getICFGNode();
        for (const SVFStmt* stmt : node->getSVFStmts())
        {
            if (SVFUtil::isa<LoadStmt>(stmt))
            {
                const LoadStmt* load = SVFUtil::cast<LoadStmt>(stmt);
                const SVF::AddressSet ptrVal =
                    ae->getAddressSet(load->getRHSVar(), callNode);
                if (ptrVal.hasUnknownObject())
                    continue;
                for (SVF::Location location : ptrVal)
                    ae->updateMemoryValue(location, num,
                                          SVF::AddressSet::bottom(), callNode);
            }
        }
        return;
    };
    func_map["set_value"] = svf_set_value;

    auto sse_fread = [&](const CallICFGNode* callNode)
    {
        assert(callNode->arg_size() >= 3 && "fread expects at least three arguments");
        SVF::Interval block_count =
            ae->getInterval(callNode->getArgument(2), callNode);
        SVF::Interval block_size =
            ae->getInterval(callNode->getArgument(1), callNode);
        SVF::Interval block_byte = SVF::multiply(block_count, block_size);
        (void)block_byte;
    };
    func_map["fread"] = sse_fread;

    auto sse_sprintf = [&](const CallICFGNode* callNode)
    {
        // printf is difficult to predict since it has no byte size arguments
    };

    auto sse_snprintf = [&](const CallICFGNode* callNode)
    {
        assert(callNode->arg_size() >= 2 && "formatted-output function expects at least two arguments");
        // get elem size of arg2
        u32_t elemSize = 1;
        if (callNode->arg_size() > 2 &&
                callNode->getArgument(2)->getType()->isArrayTy())
        {
            elemSize = SVFUtil::dyn_cast<SVFArrayType>(
                           callNode->getArgument(2)->getType())
                       ->getTypeOfElement()
                       ->getByteSize();
        }
        SVF::Interval size = SVF::subtract(
                                 SVF::multiply(ae->getInterval(callNode->getArgument(1), callNode),
                                               integerInterval(elemSize)),
                                 integerInterval(1));
        (void)size;
    };
    func_map["__snprintf_chk"] = sse_snprintf;
    func_map["__vsprintf_chk"] = sse_sprintf;
    func_map["__sprintf_chk"] = sse_sprintf;
    func_map["snprintf"] = sse_snprintf;
    func_map["sprintf"] = sse_sprintf;
    func_map["vsprintf"] = sse_sprintf;
    func_map["vsnprintf"] = sse_snprintf;
    func_map["__vsnprintf_chk"] = sse_snprintf;
    func_map["swprintf"] = sse_snprintf;
    func_map["_snwprintf"] = sse_snprintf;

    auto sse_itoa = [&](const CallICFGNode* callNode)
    {
        assert(callNode->arg_size() >= 3 && "itoa expects three arguments");
        const SVF::Interval value =
            ae->getInterval(callNode->getArgument(0), callNode);
        if (!value.isSingleton())
            return;
        u32_t num = static_cast<u32_t>(value.singletonValue().toInt64());
        std::string snum = std::to_string(num);
        (void)snum;
    };
    func_map["itoa"] = sse_itoa;

    auto sse_strlen = [&](const CallICFGNode* callNode)
    {
        assert(callNode->arg_size() >= 1 && "strlen expects one argument");
        const SVFVar* retVar = callNode->getRetICFGNode()->getActualRet();
        Interval length = getStrlen(callNode->getArgument(0), callNode);
        if (callNode->getCalledFunction()->getName() == "strlen")
            lastStrlenRead().emplace(callNode, length);
        // Coarse model (Room #5006): the detector keeps getStrlen's [0, +inf) (no terminator is proved, so the
        // read check stays May); the returned value takes the allocation bound without a walk.
        if (RelationalOptions::coarseStrings())
            length = coarseStrlenValue(callNode->getArgument(0), callNode);
        if (RelationalOptions::StrlenBound() && callNode->getCalledFunction()->getName() == "strlen")
            if (const auto cap = checkedStrlenCap(callNode->getArgument(0), callNode, length))
                length.meetWith(Interval::closed(Rational(0), Rational(*cap)));
        ae->updateInterval(retVar, length, callNode);
    };
    func_map["strlen"] = sse_strlen;
    func_map["wcslen"] = sse_strlen;

    auto sse_recv = [&](const CallICFGNode* callNode)
    {
        assert(callNode->arg_size() >= 4 && "recv expects four arguments");
        SVF::Interval len =
            SVF::subtract(ae->getInterval(callNode->getArgument(2), callNode),
                          integerInterval(1));
        const SVFVar* retVar = callNode->getRetICFGNode()->getActualRet();
        ae->updateInterval(retVar, len, callNode);
    };
    func_map["recv"] = sse_recv;
    func_map["__recv"] = sse_recv;

    auto sse_free = [&](const CallICFGNode* callNode)
    {
        assert(callNode->arg_size() >= 1 && "free expects one argument");
        const SVF::AddressSet ptrVal =
            ae->getAddressSet(callNode->getArgument(0), callNode);
        static const bool traceFree = std::getenv("AE_I011_TRACE") != nullptr;
        if (traceFree)
            SVFUtil::errs() << "I011_FREE node=" << callNode->getId() << " arg=" << ptrVal.toString() << "\n";
        if (ptrVal.hasUnknownObject())
        {
            // I-011 hole A (regress free_unknown): `any` may be any live heap block, so every heap base the argument
            // may point to (Andersen) may be freed; with a black hole in that set, every heap base. Before, nothing.
            if (i011::on())
                freeAnyHeap(callNode, callNode->getArgument(0));
            return;
        }
        for (SVF::Location location : ptrVal.locations())
        {
            // I-011 hole A: an unmodelled external's pointer result (SVF's dummy object) may be any valid pointer, so
            // freeing it may free any heap block.
            const ObjVar* object = location.isNull() ? nullptr : ae->objectAt(location);
            if (i011::on() && object && SVFUtil::isa<DummyObjVar>(object))
            {
                freeAnyHeap(callNode, nullptr);
                continue;
            }
            if (!location.isNull())
                ae->markFreedMemory(location, callNode);
        }
    };
    // Add all free-related functions to func_map (one list with the dep-order route build, SparseObjGraph.cpp)
    const std::vector<std::string>& freeFunctions = freeModelFunctions();
    for (const auto& name : freeFunctions)
    {
        func_map[name] = sse_free;
    }
    // I-011 hole A (regress realloc_frees): realloc(p, n) ends p's block whether or not it moves it (C11 7.22.3.5: the
    // old object is deallocated), so p's targets are freed as free(p) frees them. Its result is the new heap object.
    if (i011::on())
        for (const char* name : {"realloc", "reallocf", "reallocarray"})
            func_map[name] = sse_free;
};

void AbsExtAPI::collectCheckPoint()
{
    // traverse every ICFGNode
    Set<std::string> ae_checkpoint_names = {"svf_assert"};
    Set<std::string> buf_checkpoint_names = {"UNSAFE_BUFACCESS",
                                             "SAFE_BUFACCESS"
                                            };
    Set<std::string> nullptr_checkpoint_names = {"UNSAFE_LOAD", "SAFE_LOAD"};

    for (auto it = svfir->getICFG()->begin(); it != svfir->getICFG()->end();
            ++it)
    {
        const ICFGNode* node = it->second;
        if (const CallICFGNode* call = SVFUtil::dyn_cast<CallICFGNode>(node))
        {
            if (const FunObjVar* fun = call->getCalledFunction())
            {
                if (ae_checkpoint_names.find(fun->getName()) !=
                        ae_checkpoint_names.end())
                {
                    checkpoints.insert(call);
                }
                if (Options::BufferOverflowCheck())
                {
                    if (buf_checkpoint_names.find(fun->getName()) !=
                            buf_checkpoint_names.end())
                    {
                        checkpoints.insert(call);
                    }
                }
                if (Options::NullDerefCheck())
                {
                    if (nullptr_checkpoint_names.find(fun->getName()) !=
                            nullptr_checkpoint_names.end())
                    {
                        checkpoints.insert(call);
                    }
                }
            }
        }
    }
}

void AbsExtAPI::checkPointAllSet()
{
    if (checkpoints.size() == 0)
    {
        return;
    }
    else
    {
        SVFUtil::errs() << SVFUtil::errMsg(
                            "At least one svf_assert has not been checked!!")
                        << "\n";
        for (const CallICFGNode* call : checkpoints)
            SVFUtil::errs() << call->toString() + "\n";
        assert(false);
    }
}

std::string AbsExtAPI::strRead(const ValVar* rhs, const ICFGNode* node)
{
    std::string str0;

    for (u32_t index = 0; index < Options::MaxFieldLimit(); index++)
    {
        const SVF::AddressSet expression =
            ae->getGepObjAddrs(rhs, integerInterval(index), node);
        if (!expression.isFinite() || expression.isBottom())
            break;
        SVF::Interval value = SVF::Interval::bottom();
        for (SVF::Location location : expression)
        {
            value.joinWith(ae->getMemoryInterval(location, node));
        }
        if (!value.isSingleton())
        {
            break;
        }
        if (static_cast<char>(value.singletonValue().toInt64()) == '\0')
        {
            break;
        }
        str0.push_back(static_cast<char>(value.singletonValue().toInt64()));
    }
    return str0;
}

std::optional<SVF::AddressSet> AbsExtAPI::hostedArgvContents(const LoadStmt* load)
{
    if (!RelationalOptions::HostedArgv() || !load->getLHSVar()->isPointer())
        return std::nullopt;
    // Without a hosted argv allocation (one with argc as its array size) no
    // base can be the argv vector, so the result is nullopt whatever the
    // base's addresses are. Stop before reading them: the memo key's read list
    // (NodeScalarReads.h, ModelInput) holds this model's inputs only when that
    // allocation exists (Room #3289, nlkain).
    static const bool hasHostedArgv = [this]
    {
        for (const SVFStmt* statement : svfir->getSVFStmtSet(SVFStmt::Addr))
            if (const auto* address = SVFUtil::dyn_cast<AddrStmt>(statement);
                    address && address->isHostedArgv() && !address->getArrSize().empty())
                return true;
        return false;
    }();
    if (!hasHostedArgv)
        return std::nullopt;
    const auto* pointer = load->getRHSVar();
    const auto* gep = pointer->getInEdges().size() == 1 ?
                      SVFUtil::dyn_cast<GepStmt>(*pointer->getInEdges().begin()) : nullptr;
    const auto* node = load->getICFGNode();
    const auto bases = ae->getAddressSet(gep ? gep->getRHSVar() : pointer, node);
    if (!bases.isSingleton())
        return std::nullopt;
    const auto* object = ae->objectAt(*bases.begin());
    const auto* vector = object ? SVFUtil::dyn_cast<BaseObjVar>(object) : nullptr;
    if (!vector || !vector->getICFGNode())
        return std::nullopt;
    const auto* startup = ae->hostedArgvAllocation(vector);
    if (!startup || !startup->hostedArgvFirstUntouched() ||
            startup->getICFGNode()->getFun() != node->getFun())
        return std::nullopt;
    const auto slotWidth = startup->getLHSVar()->getType()->getByteSize();
    if (load->getLHSVar()->getType()->getByteSize() != slotWidth)
        return std::nullopt;

    const auto* argc = startup->getArrSize().front();
    const auto firstUntouched = *startup->hostedArgvFirstUntouched();
    if (gep)
    {
        const auto& path = gep->getAccessPath();
        const auto& indices = gep->getOffsetVarAndGepTypePairVec();
        if (indices.size() != 1 || !indices.front().first ||
                !SVFUtil::isa<SVFPointerType>(indices.front().second) ||
                !path.gepSrcPointeeType()->isPointerTy() ||
                path.gepSrcPointeeType()->getByteSize() != slotWidth)
            return std::nullopt;
        const auto* index = indices.front().first;
        const auto* copy = index->getInEdges().size() == 1 ?
                           SVFUtil::dyn_cast<CopyStmt>(*index->getInEdges().begin()) : nullptr;
        if (copy && copy->getCopyKind() == CopyStmt::SEXT)
            index = SVFUtil::cast<ValVar>(copy->getRHSVar());
        if (index == argc && path.getIndexBitWidth() >= 32 &&
                ae->hostedArgvIndexBelowArgc(gep, startup, node, false, firstUntouched))
            return SVF::AddressSet::singleton(SVF::Location::null());
        if (!ae->hostedArgvIndexBelowArgc(gep, startup, node, true, firstUntouched))
            return std::nullopt;
    }
    else
    {
        const auto count = ae->getInterval(argc, node);
        if (firstUntouched || count.isBottom() || !count.lower().isFinite() ||
                count.lower().value() < Rational(1))
            return std::nullopt;
    }

    return ae->hostedArgvStrings();
}

AbsExtAPI::ExtAPIType AbsExtAPI::classifyMemoryTransfer(const FunObjVar* fun)
{
    if (!fun)
        return UNCLASSIFIED;
    ExtAPIType extType = UNCLASSIFIED;
    // get type of mem api
    for (const std::string& annotation :
            ExtAPI::getExtAPI()->getExtFuncAnnotations(fun))
    {
        if (annotation.find("MEMCPY") != std::string::npos)
            extType = MEMCPY;
        if (annotation.find("MEMSET") != std::string::npos)
            extType = MEMSET;
        if (annotation.find("STRCPY") != std::string::npos)
            extType = STRCPY;
        if (annotation.find("STRCAT") != std::string::npos)
            extType = STRCAT;
    }
    return extType;
}

void AbsExtAPI::freeAnyHeap(const CallICFGNode* call, const SVFVar* argument)
{
    auto* pta = ae->preAnalysis->getPointerAnalysis();
    static const PointsTo none;
    const PointsTo& pts = argument ? pta->getPts(argument->getId()) : none;
    const bool everyHeap = pts.empty() || pta->containBlackHoleNode(pts) ||
                           std::any_of(pts.begin(), pts.end(), [&](NodeID id)
    {
        return SVFUtil::isa<DummyObjVar>(svfir->getGNode(id));
    });
    NodeBS bases;
    if (everyHeap)
    {
        for (auto it = svfir->begin(); it != svfir->end(); ++it)
            if (const auto* base = SVFUtil::dyn_cast<BaseObjVar>(it->second))
                if (pta->isHeapMemObj(base->getId()) && !svfir->isNullOrBlkObj(base->getId()))
                    bases.set(base->getId());
    }
    else
        for (NodeID id : pts)
            if (!svfir->isNullOrBlkObj(id) && pta->isHeapMemObj(id))
                bases.set(svfir->getBaseObject(id)->getId());
    // A null argument (no points-to) to freeAnyHeap means "the call may free any heap block".
    for (NodeID id : bases)
        if (const auto* base = svfir->getObjVar(id))
            ae->markFreedMemory(ae->locationOf(base), call);
}

void AbsExtAPI::handleExtAPI(const CallICFGNode* call)
{
    lastStrlenRead().reset();
    const FunObjVar* fun = call->getCalledFunction();
    assert(fun && "FunObjVar* is nullptr");
    const ExtAPIType extType = classifyMemoryTransfer(fun);
    if (extType == UNCLASSIFIED)
    {
        if (func_map.find(fun->getName()) != func_map.end())
        {
            func_map[fun->getName()](call);
        }
        else
        {
            const SVFVar* ret = call->getRetICFGNode()->getActualRet();
            if (ret && !ret->getType()->isPointerTy())
                ae->updateInterval(ret, SVF::Interval::top(), call);
        }
    }
    // 1. memcpy functions like memcpy_chk, strncpy, annotate("MEMCPY"),
    // annotate("BUF_CHECK:Arg0, Arg2"), annotate("BUF_CHECK:Arg1, Arg2")
    else if (extType == MEMCPY)
    {
        SVF::Interval len = ae->getInterval(call->getArgument(2), call);
        handleMemcpy(call->getArgument(0), call->getArgument(1), len, 0, call);
    }
    else if (extType == MEMSET)
    {
        SVF::Interval len = ae->getInterval(call->getArgument(2), call);
        SVF::Interval elem = ae->getInterval(call->getArgument(1), call);
        handleMemset(call->getArgument(0), elem, len, call);
    }
    else if (extType == STRCPY)
    {
        handleStrcpy(call);
    }
    else if (extType == STRCAT)
    {
        // Both strcat and strncat are annotated as STRCAT.
        // Distinguish by name: strncat/wcsncat contain "ncat".
        const std::string& name = fun->getName();
        if (name.find("ncat") != std::string::npos)
            handleStrncat(call);
        else
            handleStrcat(call);
    }
    applyExternalWrites(call);
    const SVFVar* ret = call->getRetICFGNode()->getActualRet();
    if (ret && ret->isPointer() &&
            ((RelationalOptions::NullableExternalReturns() && mayReturnNull(externalName(fun))) ||
             (RelationalOptions::SearchInteriorReturns() && mayReturnSearchInterior(externalName(fun)))))
    {
        AddressSet addresses = ae->getAddressSet(ret, call);
        refinePointerReturn(fun, addresses);
        ae->updateAddressSet(ret, addresses, call);
    }
}

void AbsExtAPI::applyExternalWrites(const CallICFGNode* call)
{
    if (!Options::ExtUnmodelledWrites())
        return;
    for (const ExternalArgWrite& write : ExtAPI::getExtAPI()->externalArgWrites(call))
    {
        const ValVar* arg = call->getArgument(write.arg);
        if (std::getenv("AE_EXT_WRITE_DEBUG"))
        {
            const auto targets = ae->getAddressSet(arg, call);
            SVFUtil::errs() << "AE_EXT_WRITE_DEBUG call=" << call->getId() << " arg=" << write.arg
                            << " rule=" << int(write.rule) << " unknown=" << targets.hasUnknownObject()
                            << " finite=" << targets.isFinite() << " size=" << (targets.isFinite() ? targets.size() : 0)
                            << " pts=" << ae->preAnalysis->getPointerAnalysis()->getPts(arg->getId()).count();
            if (targets.isFinite())
                for (Location location : targets)
                {
                    const ObjVar* object = location.isNull() ? nullptr : ae->objectAt(location);
                    SVFUtil::errs() << " box:" << (object ? std::to_string(object->getId()) : std::string("null"));
                }
            for (NodeID id : ae->preAnalysis->getPointerAnalysis()->getPts(arg->getId()))
                SVFUtil::errs() << " pt:" << id;
            SVFUtil::errs() << '\n';
        }
        switch (write.rule)
        {
        case ExternalArgWrite::Whole:
            ae->weakenExternalPointees(arg, call);
            break;
        case ExternalArgWrite::Bounded:
        {
            SVF::Interval bytes = ae->getInterval(call->getArgument(write.size), call);
            if (write.count >= 0)
                bytes = SVF::multiply(bytes, ae->getInterval(call->getArgument(write.count), call));
            ae->weakenMemoryRange(arg, bytes, call);
            break;
        }
        case ExternalArgWrite::Nested:
            ae->weakenReachableMemory(arg, call);
            break;
        case ExternalArgWrite::AliasOut:
            // The slot itself is set at the return node; getline and strsep
            // also write the string the slot points to.
            if (write.writesSlotPointees())
                ae->weakenSlotPointees(arg, call);
            break;
        default:
            break;
        }
    }
    for (const std::string& global : ExtAPI::getExtAPI()->externalGlobalWrites(call->getCalledFunction()))
        ae->weakenGlobalObject(global, call);
}

void AbsExtAPI::applyExternalAliasOutputs(const RetICFGNode* ret)
{
    if (!Options::ExtUnmodelledWrites())
        return;
    const CallICFGNode* call = ret->getCallICFGNode();
    const FunObjVar* callee = call->getCalledFunction();
    ExtAPI* extapi = ExtAPI::getExtAPI();
    if (!callee || extapi->externalWriteKind(callee) == ExtAPI::NoExternalWrite)
        return;
    for (const ExternalArgWrite& write : extapi->externalArgWrites(call))
        if (write.rule == ExternalArgWrite::AliasOut)
            ae->storeExternalAlias(call, write.arg, write.size, write.aliasFlags(), ret);
    const SVFVar* result = ret->getActualRet();
    if (result && result->isPointer() && extapi->returnsUnknownObject(callee))
    {
        AddressSet addresses = ae->getAddressSet(result, ret);
        addresses.joinWith(ae->blackHoleAddressSet());
        ae->updateAddressSet(result, addresses, ret);
    }
}

void AbsExtAPI::refinePointerReturn(const FunObjVar* fun, AddressSet& addresses) const
{
    const auto name = externalName(fun);
    if (RelationalOptions::NullableExternalReturns() && mayReturnNull(name))
    {
        const AddressSet nullAddress = AddressSet::singleton(Location::null());
        if (((name == "strtok" || name == "strtok_r") &&
                (addresses.isBottom() || addresses.hasIntersection(nullAddress))) ||
                (name == "strsep" && (addresses.isBottom() || addresses == nullAddress)))
        {
            // The body copies the input pointer or loads *stringp. Untracked
            // tokenizer state can supply a token even when it gives no target.
            addresses.joinWith(ae->blackHoleAddressSet());
        }
        addresses.joinWith(nullAddress);
    }
    // Keep the argument alias and allow a match at an unknown interior offset.
    if (RelationalOptions::SearchInteriorReturns() && mayReturnSearchInterior(name))
        addresses.insert(Location::searchInterior());
}

// ===----------------------------------------------------------------------===//
//  Shared primitives for string/memory handlers
// ===----------------------------------------------------------------------===//

u32_t AbsExtAPI::getStringElementSize(const ValVar* var, const ICFGNode* node)
{
    const AddressSet targets = ae->getAddressSet(var, node);
    if (!targets.isFinite() || targets.empty())
        return 0;
    u32_t width = 0;
    for (Location target : targets)
    {
        const ObjVar* object = ae->objectAt(target);
        if (!object || svfir->isNullOrBlkObj(object->getId()) ||
                ae->isFreedMemory(target, node))
            return 0;
        const SVFType* type = svfir->getBaseObject(object->getId())->getType();
        while (const auto* array = SVFUtil::dyn_cast<SVFArrayType>(type))
            type = array->getTypeOfElement();
        if (!SVFUtil::isa<SVFIntegerType>(type) || !type->getByteSize() ||
                (width && width != type->getByteSize()))
            return 0;
        width = type->getByteSize();
    }
    return width;
}

Location AbsExtAPI::getStringField(const ObjVar& object, u32_t index)
{
    const auto* base = svfir->getBaseObject(object.getId());
    const auto* gep = SVFUtil::dyn_cast<GepObjVar>(&object);
    const APOffset offset = (gep ? gep->getConstantFieldIdx() : 0) + index;
    if (offset < 0 || offset >= base->getNumOfElements() ||
            offset >= base->getMaxFieldOffsetLimit() || offset >= Options::MaxFieldLimit())
        return Location::null();
    AbstractInterpretation::preCheckAdd(base->getId());
    const NodeID field = svfir->getGepObjVar(object.getId(), index);
    return ae->locationOf(SVFUtil::cast<ObjVar>(svfir->getSVFVar(field)));
}

Interval AbsExtAPI::getStringLastByte(const CallICFGNode* call,
                                      const Interval& length)
{
    Interval width = integerInterval(1);
    if (call->getCalledFunction()->getName().find("wcs") != std::string::npos)
    {
        const auto dst = getStringElementSize(call->getArgument(0), call);
        const auto src = getStringElementSize(call->getArgument(1), call);
        if ((dst > 1 || src > 1) && (dst <= 1 || src <= 1 || dst == src))
            width = integerInterval(dst > 1 ? dst : src);
        else
            width = Interval(Bound::finite(Rational(1)), Bound::plusInfinity());
    }
    return subtract(multiply(add(length, integerInterval(1)), width), integerInterval(1));
}

std::optional<s64_t> AbsExtAPI::checkedStrlenCap(const ValVar* value, const ICFGNode* node,
                                                  const Interval& scannedLength)
{
    if (scannedLength.isBottom() || !scannedLength.lower().isFinite() ||
            scannedLength.lower().value() < Rational(0) || !scannedLength.upper().isFinite())
        return std::nullopt;
    const AddressSet addresses = ae->getAddressSet(value, node);
    if (!addresses.isFinite() || addresses.empty())
        return std::nullopt;

    std::optional<s64_t> cap;
    for (Location location : addresses)
    {
        const auto* target = ae->objectAt(location);
        if (!target || svfir->isNullOrBlkObj(target->getId()) || ae->isFreedMemory(location, node))
            return std::nullopt;
        const auto* object = svfir->getBaseObject(target->getId());
        if (!object)
            return std::nullopt;

        std::int64_t offset = 0;
        if (const auto* field = SVFUtil::dyn_cast<GepObjVar>(target))
        {
            // Approximated GEP fields may stand for several offsets. Check a
            // direct constant projection of the base, with no earlier offset.
            if (value->getInEdges().size() != 1)
                return std::nullopt;
            const auto* gep = SVFUtil::dyn_cast<GepStmt>(*value->getInEdges().begin());
            if (!gep || !gep->isConstantOffset())
                return std::nullopt;
            const auto bases = ae->getAddressSet(gep->getRHSVar(), node);
            const auto byteOffset = ae->getGepByteOffset(gep, true);
            if (!bases.isSingleton() || ae->objectAt(*bases.begin()) != object ||
                    !byteOffset.isSingleton() || !byteOffset.singletonValue().tryToInt64(offset) ||
                    offset < 0 || field->getConstantFieldIdx() != offset)
                return std::nullopt;
        }
        else if (target != object)
            return std::nullopt;

        const AddrStmt* allocation = nullptr;
        const auto size = ae->getAllocationSizeAt(*object, node, allocation);
        if (!size || (allocation && allocation->isHostedArgv()))
            return std::nullopt;
        const auto extent = size->lowerBound;

        const s64_t available = static_cast<s64_t>(extent) - offset - 1;
        if (available < 0 || scannedLength.upper().value() > Rational(available))
            return std::nullopt;
        cap = cap ? std::max(*cap, available) : available;
    }
    return cap;
}

Interval AbsExtAPI::strlenReadLength(const CallICFGNode* call)
{
    if (lastStrlenRead() && lastStrlenRead()->first == call)
    {
        if (std::getenv("AE_VERIFY_STRLEN_SCAN") &&
                lastStrlenRead()->second != getStrlen(call->getArgument(0), call))
        {
            SVFUtil::errs() << "strlen scan changed between transfer and detector at "
                            << call->getId() << '\n';
            std::abort();
        }
        return lastStrlenRead()->second;
    }
    return getStrlen(call->getArgument(0), call);
}

Interval AbsExtAPI::coarseStrlenValue(const ValVar* var, const ICFGNode* node)
{
    // strlen(p) <= max over p's bases of (allocation size upper bound) - 1, if p's string ends inside its
    // object; a string that does not is an overflow the detector reports (May) at this call. The offset of p
    // is taken as 0, so an interior or negative offset never shrinks the bound. An unknown, freed, BlackHole
    // or argv target, or an unknown size, gives [0, +inf).
    const Interval unknown(Bound::finite(Rational(0)), Bound::plusInfinity());
    const AddressSet targets = ae->getAddressSet(var, node);
    if (!targets.isFinite() || targets.empty())
        return unknown;
    u32_t largest = 0;
    for (Location target : targets)
    {
        const ObjVar* object = target.isNull() ? nullptr : ae->objectAt(target);
        if (!object || svfir->isNullOrBlkObj(object->getId()) || ae->isFreedMemory(target, node))
            return unknown;
        const auto* base = svfir->getBaseObject(object->getId());
        const AddrStmt* allocation = nullptr;
        const auto size = base ? ae->getAllocationSizeAt(*base, node, allocation) : std::nullopt;
        if (!size || (allocation && allocation->isHostedArgv()) || size->upperBound == 0 ||
                size->upperBound == std::numeric_limits<u32_t>::max())
            return unknown;
        largest = std::max(largest, size->upperBound);
    }
    return Interval::closed(Rational(0), Rational(static_cast<s64_t>(largest) - 1));
}

Interval AbsExtAPI::getStrlen(const ValVar* var, const ICFGNode* node)
{
    const WalkTimerScope timer(WalkTimer::Strlen);
    const Interval unknown(Bound::finite(Rational(0)), Bound::plusInfinity());
    // Coarse model (Room #5006): no cell walk. Checks and copies see an unbounded length.
    if (RelationalOptions::coarseStrings())
        return unknown;
    const AddressSet targets = ae->getAddressSet(var, node);
    const auto* call = SVFUtil::dyn_cast<CallICFGNode>(node);
    if (call && call->getCalledFunction() &&
            call->getCalledFunction()->getName().find("wcs") == std::string::npos &&
            getStringElementSize(var, node) != 1)
        return unknown;
    if (!targets.isFinite() || targets.empty())
        return unknown;

    Interval result = Interval::bottom();
    for (Location target : targets)
    {
        const ObjVar* object = ae->objectAt(target);
        if (!object || svfir->isNullOrBlkObj(object->getId()) ||
                ae->isFreedMemory(target, node))
        {
            result.joinWith(unknown);
            continue;
        }
        u32_t lower = 0;
        bool nonzeroPrefix = true;
        std::optional<u32_t> terminator;
        for (u32_t index = 0; index < Options::MaxFieldLimit(); ++index)
        {
            const Location field = getStringField(*object, index);
            if (field.isNull())
                break;
            const Interval value = ae->getMemoryInterval(field, node);
            const bool zero = value.isZero();
            const bool excludesZero = nonzeroPrefix && !value.isBottom() &&
                                      !value.contains(Rational(0));
            nonzeroPrefix = false;
            if (zero || excludesZero)
            {
                const AddressSet addresses = ae->getMemoryAddressSet(field, node);
                const bool numeric = addresses.isBottom() || addresses.empty();
                if (numeric && zero)
                {
                    terminator = index;
                    break;
                }
                nonzeroPrefix = numeric && excludesZero;
                if (nonzeroPrefix)
                    ++lower;
            }
        }
        result.joinWith(terminator ? Interval::closed(Rational(lower), Rational(*terminator))
                                  : Interval(Bound::finite(Rational(lower)), Bound::plusInfinity()));
    }
    return result;
}

void AbsExtAPI::handleStrcpy(const CallICFGNode* call)
{
    handleStringCopy(call, getStrlen(call->getArgument(1), call), integerInterval(0));
}

void AbsExtAPI::handleStrcat(const CallICFGNode* call)
{
    handleStringCopy(call, getStrlen(call->getArgument(1), call),
                     getStrlen(call->getArgument(0), call));
}

void AbsExtAPI::handleStrncat(const CallICFGNode* call)
{
    handleStringCopy(call, getStrncatLength(call), getStrlen(call->getArgument(0), call));
}

Interval AbsExtAPI::getStrncatLength(const CallICFGNode* call)
{
    const Interval limit = ae->getInterval(call->getArgument(2), call);
    if (limit.isBottom() || !limit.lower().isFinite() ||
            limit.lower().value() < Rational(0))
        return Interval(Bound::finite(Rational(0)), Bound::plusInfinity());
    const Interval source = getStrlen(call->getArgument(1), call);
    return Interval(Bound::min(limit.lower(), source.lower()),
                    Bound::min(limit.upper(), source.upper()));
}

void AbsExtAPI::handleStringCopy(const CallICFGNode* call,
                                 const Interval& length, const Interval& start)
{
    const WalkTimerScope timer(WalkTimer::StringCopy);
    // Coarse model (Room #5006): no per-cell copy. Every destination base is weakened as the inexact copy
    // below already does (all fields Top and may-uninitialized, a weak walk marker, BlackHole or unknown
    // destinations through the points-to set or every cell). The result pointer is dst (PAG copy edge).
    if (RelationalOptions::coarseStrings())
    {
        ae->weakenByteCopyDestination(call->getArgument(0), call);
        return;
    }
    const auto* src = call->getArgument(1);
    const auto* dst = call->getArgument(0);
    const AddressSet targets = ae->getAddressSet(dst, call);
    const auto width = getStringElementSize(dst, call);
    const bool wideString = call->getCalledFunction()->getName().find("wcs") != std::string::npos;
    const auto admitsByteSpan = [&](const ValVar* pointer, const Rational& last)
    {
        const AddressSet addresses = ae->getAddressSet(pointer, call);
        if (!addresses.isFinite() || addresses.isBottom())
            return false;
        for (Location location : addresses)
        {
            const auto* object = ae->objectAt(location);
            if (!object || svfir->isNullOrBlkObj(object->getId()))
                return false;
            const auto* base = svfir->getBaseObject(object->getId());
            const auto* effective = ae->inferredHeapCellType(*object);
            const auto* field = SVFUtil::dyn_cast<GepObjVar>(object);
            const auto offset = field ? field->getConstantFieldIdx() : 0;
            const auto* cell = ae->boxMemoryCellType(*object);
            if (!field)
            {
                while (const auto* array = SVFUtil::dyn_cast<SVFArrayType>(cell))
                    cell = array->getTypeOfElement();
            }
            const auto* byte = cell ? SVFUtil::dyn_cast<SVFIntegerType>(cell) : nullptr;
            if (!byte || byte->getBitWidth() != 8 || (effective && effective != byte) ||
                    base->isFieldInsensitive() || offset < 0 ||
                    last + Rational(offset) >= Rational(std::min(base->getNumOfElements(),
                                                    base->getMaxFieldOffsetLimit())))
                return false;
        }
        return true;
    };
    if (wideString || width != 1 || getStringElementSize(src, call) != 1 ||
            !length.isSingleton() || !start.isSingleton() ||
            length.singletonValue() < Rational(0) || start.singletonValue() < Rational(0) ||
            !admitsByteSpan(src, length.singletonValue()) ||
            !admitsByteSpan(dst, start.singletonValue() + length.singletonValue()))
    {
        ae->weakenByteCopyDestination(dst, call);
        return;
    }
    const auto fieldLimit = static_cast<s64_t>(Options::MaxFieldLimit());
    const bool weak = targets.size() != 1;
    const auto minimumStart = lowerInteger(start);
    std::vector<const ObjVar*> liveTargets;
    for (Location target : targets)
    {
        const ObjVar* object = ae->objectAt(target);
        if (object && !svfir->isNullOrBlkObj(object->getId()) &&
                !ae->isFreedMemory(target, call))
            liveTargets.push_back(object);
    }
    for (u32_t index = 0; index < fieldLimit && Rational(index) <= length.singletonValue(); ++index)
    {
        const auto destination = minimumStart + index;
        Interval value = integerInterval(0);
        if (length.singletonValue() != Rational(index))
        {
            value = Interval::bottom();
            const AddressSet sources = ae->getGepObjAddrs(src, integerInterval(index), call);
            if (!sources.hasUnknownObject())
                for (Location source : sources)
                {
                    const AddressSet addresses = ae->getMemoryAddressSet(source, call);
                    if (!addresses.isBottom() && !addresses.empty())
                        value.joinWith(Interval::top());
                    else
                        value.joinWith(ae->getMemoryInterval(source, call));
                }
            if (value.isBottom())
                value = Interval::top();
        }

        for (const ObjVar* object : liveTargets)
        {
            const Location field = getStringField(*object, destination);
            if (field.isNull())
                continue;
            Interval stored = value;
            AddressSet addresses = AddressSet::bottom();
            if (weak)
            {
                if (ae->hasMemoryValue(field, call))
                {
                    stored.joinWith(ae->getMemoryInterval(field, call));
                    addresses = ae->getMemoryAddressSet(field, call);
                }
                else
                    stored = Interval::top();
            }
            ae->updateMemoryValue(field, stored, addresses, call);
        }
    }
}

/// An identical full-cell copy can use the typed memory transfer. For other
/// layouts the field indices do not identify corresponding byte ranges.
void AbsExtAPI::handleMemcpy(const ValVar* dst, const ValVar* src,
                             const SVF::Interval& len, u32_t start_idx,
                             const ICFGNode* node)
{
    // Both models: an exact copy only for singleton direct addresses and a constant full-cell length;
    // otherwise the destination is weakened (Room #5006 "coarse" needs no change here).
    const WalkTimerScope timer(WalkTimer::Memcpy);
    if (len.isZero())
        return;
    const auto* call = SVFUtil::dyn_cast<CallICFGNode>(node);
    const auto* callee = call ? call->getCalledFunction() : nullptr;
    const std::string name = callee ? callee->getName() : std::string();
    const bool rawCopy = name == "memcpy" || name == "memmove" || name == "__memcpy_chk" ||
                         name == "__memmove_chk" || name.rfind("llvm.memcpy.", 0) == 0 ||
                         name.rfind("llvm.memmove.", 0) == 0;
    if (rawCopy && start_idx == 0 && len.isSingleton())
    {
        const AddressSet sources = ae->getAddressSet(src, node);
        const AddressSet destinations = ae->getAddressSet(dst, node);
        if (sources.isSingleton() && destinations.isSingleton() &&
                !sources.begin()->isNull() && !destinations.begin()->isNull())
        {
            const Location source = *sources.begin();
            const Location destination = *destinations.begin();
            const auto* from = ae->objectAt(source);
            const auto* to = ae->objectAt(destination);
            if (from && to && SVFIRAdapter::directlyAddresses(*src, *from) &&
                    SVFIRAdapter::directlyAddresses(*dst, *to) &&
                    !ae->isFreedMemory(source, node) && !ae->isFreedMemory(destination, node))
            {
                const SVFType* type = SVFIRAdapter::memoryCellType(*from);
                if (type && SVFIRAdapter::isCompatibleMemoryAccess(type, SVFIRAdapter::memoryCellType(*to)) &&
                        len.singletonValue() == Rational(type->getByteSize()))
                {
                    ae->storeValue(dst, ae->getMemoryInterval(source, node),
                                   ae->getMemoryAddressSet(source, node), node, type);
                    return;
                }
            }
        }
    }
    ae->weakenByteCopyDestination(dst, node);
}

/// A byte fill can be assigned as a scalar only for a complete byte cell.
void AbsExtAPI::handleMemset(const ValVar* dst, const SVF::Interval& elem,
                             const SVF::Interval& len, const ICFGNode* node)
{
    const WalkTimerScope timer(WalkTimer::Memset);
    if (len.isZero())
        return;
    const auto* call = SVFUtil::dyn_cast<CallICFGNode>(node);
    const auto* callee = call ? call->getCalledFunction() : nullptr;
    const std::string name = callee ? callee->getName() : std::string();
    const bool byteFill = name == "memset" || name == "__memset_chk" || name.rfind("llvm.memset.", 0) == 0;
    const AddressSet targets = ae->getAddressSet(dst, node);
    if (byteFill && elem.isZero() && !len.isBottom() &&
            Bound::finite(Rational(0)) <= len.lower() &&
            targets.isSingleton() && !targets.begin()->isNull())
    {
        const auto* object = ae->objectAt(*targets.begin());
        const auto* base = object ? SVFUtil::dyn_cast<BaseObjVar>(object) : nullptr;
        if (base && SVFIRAdapter::directlyAddresses(*dst, *base) &&
                !ae->isFreedMemory(*targets.begin(), node))
        {
            ae->zeroMemoryObject(*base, node, &len);
            return;
        }
    }
    if (byteFill && len.isSingleton() && len.singletonValue() == Rational(1) &&
            targets.isSingleton() && !targets.begin()->isNull())
    {
        const auto* to = ae->objectAt(*targets.begin());
        const SVFType* type = to ? SVFIRAdapter::memoryCellType(*to) : nullptr;
        const auto* byte = type ? SVFUtil::dyn_cast<SVFIntegerType>(type) : nullptr;
        if (byte && byte->getBitWidth() == 8 && byte->getByteSize() == 1 &&
                SVFIRAdapter::directlyAddresses(*dst, *to) && !ae->isFreedMemory(*targets.begin(), node))
        {
            ae->storeValue(dst, wrapIntegerInterval(elem, 8, true), AddressSet::bottom(), node, byte);
            return;
        }
    }
    ae->weakenByteCopyDestination(dst, node);
}

/**
 * This function, getRangeLimitFromType, calculates the lower and upper bounds of
 * a numeric range for a given SVFType. It is used to determine the possible value
 * range of integer types. If the type is an SVFIntegerType, it calculates the bounds
 * based on the size and signedness of the type. The calculated bounds are returned
 * as an SVF::Interval representing the lower (lb) and upper (ub) limits of the range.
 *
 * @param type   The SVFType for which to calculate the value range.
 *
 * @return       An SVF::Interval representing the lower and upper bounds of the range.
 */
SVF::Interval AbsExtAPI::getRangeLimitFromType(const SVFType* type)
{
    if (const SVFIntegerType* intType = SVFUtil::dyn_cast<SVFIntegerType>(type))
    {
        u32_t bits = type->getByteSize() * 8;
        s64_t ub = 0;
        s64_t lb = 0;
        if (bits >= 32)
        {
            if (intType->isSigned())
            {
                ub = static_cast<s64_t>(std::numeric_limits<s32_t>::max());
                lb = static_cast<s64_t>(std::numeric_limits<s32_t>::min());
            }
            else
            {
                ub = static_cast<s64_t>(std::numeric_limits<u32_t>::max());
                lb = static_cast<s64_t>(std::numeric_limits<u32_t>::min());
            }
        }
        else if (bits == 16)
        {
            if (intType->isSigned())
            {
                ub = static_cast<s64_t>(std::numeric_limits<s16_t>::max());
                lb = static_cast<s64_t>(std::numeric_limits<s16_t>::min());
            }
            else
            {
                ub = static_cast<s64_t>(std::numeric_limits<u16_t>::max());
                lb = static_cast<s64_t>(std::numeric_limits<u16_t>::min());
            }
        }
        else if (bits == 8)
        {
            if (intType->isSigned())
            {
                ub = static_cast<s64_t>(std::numeric_limits<int8_t>::max());
                lb = static_cast<s64_t>(std::numeric_limits<int8_t>::min());
            }
            else
            {
                ub = static_cast<s64_t>(std::numeric_limits<uint8_t>::max());
                lb = static_cast<s64_t>(std::numeric_limits<uint8_t>::min());
            }
        }
        return SVF::Interval::closed(SVF::Rational(lb), SVF::Rational(ub));
    }
    else if (SVFUtil::isa<SVFOtherType>(type))
    {
        // handle other type like float double, set s32_t as the range
        s64_t ub = static_cast<s64_t>(std::numeric_limits<s32_t>::max());
        s64_t lb = static_cast<s64_t>(std::numeric_limits<s32_t>::min());
        return SVF::Interval::closed(SVF::Rational(lb), SVF::Rational(ub));
    }
    else
    {
        return SVF::Interval::top();
        // other types, return top interval
    }
}
