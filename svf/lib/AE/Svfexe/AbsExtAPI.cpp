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
#include "AE/Svfexe/AbsExtAPI.h"
#include "AE/Svfexe/QueryLedger.h"
#include "AE/Svfexe/RelationalOptions.h"
#include "AE/Svfexe/AEDetector.h"

#include <cmath>
#include "AE/Svfexe/AbstractInterpretation.h"
#include "Graphs/PAG.h"
#include "Util/Options.h"

#include <algorithm>
#include <optional>
#include <unordered_map>
#include <vector>

using namespace SVF;

namespace
{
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
        if (ptrVal.hasUnknownObject())
            return;
        for (SVF::Location location : ptrVal)
        {
            if (!location.isNull())
                ae->markFreedMemory(location, callNode);
        }
    };
    // Add all free-related functions to func_map
    std::vector<std::string> freeFunctions =
    {
        "VOS_MemFree",       "cfree",        "free",
        "free_all_mem",      "freeaddrinfo", "gcry_mpi_release",
        "gcry_sexp_release", "globfree",     "nhfree",
        "obstack_free",      "safe_cfree",   "safe_free",
        "safefree",          "safexfree",    "sm_free",
        "vim_free",          "xfree",        "SSL_CTX_free",
        "SSL_free",          "XFree"
    };

    for (const auto& name : freeFunctions)
    {
        func_map[name] = sse_free;
    }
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
    const AddrStmt* startup = nullptr;
    for (const auto* stmt : vector->getICFGNode()->getSVFStmts())
        if (const auto* address = SVFUtil::dyn_cast<AddrStmt>(stmt))
            if (address->hostedArgvFirstUntouched() && address->getRHSVar() == vector)
                startup = address;
    if (!startup || startup->getICFGNode()->getFun() != node->getFun())
        return std::nullopt;

    const auto* argc = startup->getArrSize().front();
    const auto firstUntouched = *startup->hostedArgvFirstUntouched();
    if (gep)
    {
        const auto& path = gep->getAccessPath();
        const auto& indices = gep->getOffsetVarAndGepTypePairVec();
        if (indices.size() != 1 || !indices.front().first ||
                !SVFUtil::isa<SVFPointerType>(indices.front().second) ||
                !path.gepSrcPointeeType()->isPointerTy())
            return std::nullopt;
        const auto* index = indices.front().first;
        const auto* copy = index->getInEdges().size() == 1 ?
                           SVFUtil::dyn_cast<CopyStmt>(*index->getInEdges().begin()) : nullptr;
        if (copy && copy->getCopyKind() == CopyStmt::SEXT)
            index = SVFUtil::cast<ValVar>(copy->getRHSVar());
        if (firstUntouched != 0)
        {
            const auto constant = path.constantIndex(indices.front().first);
            const auto* type = SVFUtil::dyn_cast<SVFIntegerType>(index->getType());
            if (!constant && !type)
                return std::nullopt;
            const Interval slot = constant ? integerInterval(*constant) :
                wrapIntegerInterval(ae->getInterval(index, node),
                                    std::min(path.getIndexBitWidth(), type->getBitWidth()), true);
            if (slot.isBottom() || !slot.lower().isFinite() ||
                    slot.lower().value() < Rational(firstUntouched))
                return std::nullopt;
        }
        if (index == argc && path.getIndexBitWidth() >= 32)
            return SVF::AddressSet::singleton(SVF::Location::null());
        if (!ae->hostedArgvIndexBelowArgc(gep, startup, node, true))
            return std::nullopt;
    }
    else
    {
        const auto count = ae->getInterval(argc, node);
        if (firstUntouched || count.isBottom() || !count.lower().isFinite() ||
                count.lower().value() < Rational(1))
            return std::nullopt;
    }

    SVF::AddressSet strings = SVF::AddressSet::bottom();
    for (const auto* stmt : icfg->getGlobalICFGNode()->getSVFStmts())
        if (const auto* address = SVFUtil::dyn_cast<AddrStmt>(stmt))
        {
            const auto* storage = address->getRHSVar();
            if (storage->getName() == "__svf_hosted_arg_a" || storage->getName() == "__svf_hosted_arg_b")
                strings.insert(ae->locationOf(storage));
        }
    return strings.size() == 2 ? std::optional(strings) : std::nullopt;
}

void AbsExtAPI::handleExtAPI(const CallICFGNode* call)
{
    const FunObjVar* fun = call->getCalledFunction();
    assert(fun && "FunObjVar* is nullptr");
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
    else
    {
    }

    return;
}

// ===----------------------------------------------------------------------===//
//  Shared primitives for string/memory handlers
// ===----------------------------------------------------------------------===//

/// Get the byte size of each element for a pointer/array variable.
/// Shared by handleMemcpy, handleMemset, and getStrlen to avoid duplication.
u32_t AbsExtAPI::getElementSize(const ValVar* var)
{
    if (var->getType()->isArrayTy())
    {
        return SVFUtil::dyn_cast<SVFArrayType>(var->getType())
               ->getTypeOfElement()
               ->getByteSize();
    }
    if (var->getType()->isPointerTy())
        return 1;
    assert(false && "unsupported type for element size");
    return 1;
}

/// Check if an interval length is usable for memory operations.
/// Returns false for bottom (no information) or unbounded lower bound
/// (cannot determine a concrete start for iteration).
bool AbsExtAPI::isValidLength(const SVF::Interval& len)
{
    return !len.isBottom() && len.lower().isFinite();
}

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

        u32_t extent = 0;
        if (object->isConstantByteSize())
            extent = object->getByteSizeOfObj();
        else if (const auto* allocationNode = object->getICFGNode())
            for (const auto* stmt : allocationNode->getSVFStmts())
                if (const auto* address = SVFUtil::dyn_cast<AddrStmt>(stmt);
                        address && address->getRHSVar() == object && !address->isHostedArgv())
                    extent = ae->getAllocaInstByteSize(address).lowerBound;

        const s64_t available = static_cast<s64_t>(extent) - offset - 1;
        if (available < 0 || scannedLength.upper().value() > Rational(available))
            return std::nullopt;
        cap = cap ? std::max(*cap, available) : available;
    }
    return cap;
}

Interval AbsExtAPI::getStrlen(const ValVar* var, const ICFGNode* node)
{
    const Interval unknown(Bound::finite(Rational(0)), Bound::plusInfinity());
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
    const auto* src = call->getArgument(1);
    const AddressSet targets = ae->getAddressSet(call->getArgument(0), call);
    const bool precise = length.isSingleton() && start.isSingleton();
    const auto fieldLimit = static_cast<s64_t>(Options::MaxFieldLimit());
    const bool weak = !targets.isFinite() || targets.size() != 1;
    const auto minimumStart = lowerInteger(start);
    std::vector<const ObjVar*> liveTargets;
    for (Location target : targets)
    {
        const ObjVar* object = ae->objectAt(target);
        if (object && !svfir->isNullOrBlkObj(object->getId()) &&
                !ae->isFreedMemory(target, call))
            liveTargets.push_back(object);
    }
    for (u32_t index = 0; index < fieldLimit; ++index)
    {
        Interval value = Interval::top();
        auto destination = static_cast<s64_t>(index);
        if (precise)
        {
            if (length.singletonValue() < Rational(index) ||
                    minimumStart >= fieldLimit - index)
                break;
            destination += minimumStart;
            if (length.singletonValue() == Rational(index))
                value = integerInterval(0);
            else
            {
                value = Interval::bottom();
                const AddressSet sources = ae->getGepObjAddrs(src, integerInterval(index), call);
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
        }
        else if (index < minimumStart)
            continue;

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

/// Copy the bounded number of fields used by the external model.
void AbsExtAPI::handleMemcpy(const ValVar* dst, const ValVar* src,
                             const SVF::Interval& len, u32_t start_idx,
                             const ICFGNode* node)
{
    // A full scalar copy accesses the same cells as ordinary loads and stores.
    // A synthetic GEP at offset zero can name a different PAG object.
    if (start_idx == 0 && len.isSingleton())
    {
        const AddressSet sources = ae->getAddressSet(src, node);
        const AddressSet destinations = ae->getAddressSet(dst, node);
        if (sources.isSingleton() && destinations.isSingleton() &&
                !sources.begin()->isNull() && !destinations.begin()->isNull())
        {
            const Location source = *sources.begin();
            const Location destination = *destinations.begin();
            const auto* srcBase = SVFUtil::dyn_cast<BaseObjVar>(ae->objectAt(source));
            const auto* dstBase = SVFUtil::dyn_cast<BaseObjVar>(ae->objectAt(destination));
            if (srcBase && dstBase && srcBase->getType() == dstBase->getType() &&
                    SVFUtil::isa<SVFIntegerType>(srcBase->getType()) &&
                    len.singletonValue() == Rational(srcBase->getType()->getByteSize()) &&
                    !ae->isFreedMemory(source, node) && !ae->isFreedMemory(destination, node))
            {
                ae->storeValue(dst, ae->getMemoryInterval(source, node),
                               ae->getMemoryAddressSet(source, node), node);
                return;
            }
        }
    }

    const u32_t elemSize = getElementSize(dst);
    const u32_t size = len.isBottom() || !len.lower().isFinite() ? 0 :
                       static_cast<u32_t>(std::clamp<s64_t>(lowerInteger(len), 0, Options::MaxFieldLimit()));
    const u32_t range = size / elemSize;

    const auto foldOrderedCopy = [&](const AddressSet& sources, const AddressSet& destinations)
    {
        if (sources.size() < 2 || destinations.empty())
            return false;
        auto& state = ae->ensureState(node);
        if (state.isBottom() || state.numerical().kind() != DomainKind::Box ||
                static_cast<const BoxDomain&>(state.numerical()).config().diagnostics)
            return false;

        struct SourceCell
        {
            Variable key;
            std::size_t order;
            Interval number = Interval::bottom();
            AddressSet addresses = AddressSet::bottom();
            bool present = false;
        };
        struct DestinationCell
        {
            Location location;
            std::optional<std::size_t> source;
        };
        std::vector<SourceCell> cells;
        std::unordered_map<NodeID, std::size_t> byID;
        cells.reserve(sources.size());
        byID.reserve(sources.size());
        std::size_t order = 0;
        // Use the last position of each effective cell in the original source order.
        for (Location source : sources)
        {
            const ObjVar* object = ae->objectAt(source);
            if (!object)
                continue;
            const Variable key = ae->memoryVariable(*object, state);
            const auto [position, inserted] = byID.emplace(key.id(), cells.size());
            if (inserted)
                cells.push_back({key, order++});
            else
                cells[position->second].order = order++;
        }

        std::vector<DestinationCell> targets;
        targets.reserve(destinations.size());
        std::optional<NumericType> destinationType;
        for (Location destination : destinations)
        {
            const ObjVar* object = ae->objectAt(destination);
            if (!object)
                continue;
            const Variable key = ae->memoryVariable(*object, state);
            if (destinationType && *destinationType != key.type())
                return false;
            destinationType = key.type();
            auto found = byID.find(key.id());
            if (found == byID.end())
                targets.push_back({destination, std::nullopt});
            else
                targets.push_back({destination, found->second});
        }
        if (targets.empty())
            return true;

        std::optional<std::size_t> last, previous;
        const auto registerPresent = [&](std::size_t index)
        {
            if (!last || cells[index].order > cells[*last].order)
            {
                previous = last;
                last = index;
            }
            else if (!previous || cells[index].order > cells[*previous].order)
                previous = index;
        };
        for (std::size_t index = 0; index < cells.size(); ++index)
        {
            auto& cell = cells[index];
            cell.number = state.interval(cell.key);
            // Avoid a typed assignment that can narrow the payload or make
            // the numeric state bottom before later sources are read.
            if (!cell.number.isBottom() && cell.key.type() != *destinationType)
                return false;
            cell.addresses = state.addressSet(cell.key);
            cell.present = !cell.number.isBottom() || !cell.addresses.isBottom();
            if (cell.present)
                registerPresent(index);
        }

        if (!last)
            return true;

        for (const auto& target : targets)
        {
            // A self-copy after a non-self write reads the value just written.
            // Otherwise the last present source provides the final value.
            const auto selected = target.source == last && previous ? *previous : *last;
            const auto& value = cells[selected];
            ae->updateMemoryValue(target.location, value.number, value.addresses, node);
            if (target.source && *target.source != selected)
            {
                // Later destinations can read this write through the alias.
                auto& alias = cells[*target.source];
                alias.number = value.number;
                alias.addresses = value.addresses;
                if (!alias.present)
                {
                    alias.present = true;
                    registerPresent(*target.source);
                }
            }
        }
        return true;
    };

    for (u32_t index = 0; index < range; ++index)
    {
        const SVF::AddressSet sources = ae->getGepObjAddrs(src, integerInterval(index), node);
        const SVF::AddressSet destinations = ae->getGepObjAddrs(dst, integerInterval(index + start_idx), node);
        if (!sources.isFinite() || !destinations.isFinite()) continue;
        if (foldOrderedCopy(sources, destinations))
            continue;
        for (SVF::Location destination : destinations)
            for (SVF::Location source : sources)
            {
                const auto number = ae->getMemoryInterval(source, node);
                const auto addresses = ae->getMemoryAddressSet(source, node);
                if (!number.isBottom() || !addresses.isBottom())
                    ae->updateMemoryValue(destination, number, addresses, node);
            }
    }
}

/// Core memset: fill dst with `elem` for `len` bytes.
/// Note: elemSize here uses the pointee type's full size (not array element
/// size) to match how LLVM memset/wmemset intrinsics measure `len`. For a
/// pointer to wchar_t[100], elemSize = sizeof(wchar_t[100]), so range_val
/// reflects the number of top-level GEP fields, not individual array elements.
void AbsExtAPI::handleMemset(const ValVar* dst, const SVF::Interval& elem,
                             const SVF::Interval& len, const ICFGNode* node)
{
    if (!isValidLength(len) || len.lower().value() <= SVF::Rational(0))
        return;

    u32_t elemSize = 1;
    if (dst->getType()->isArrayTy())
    {
        elemSize = SVFUtil::dyn_cast<SVFArrayType>(dst->getType())
                   ->getTypeOfElement()
                   ->getByteSize();
    }
    else if (dst->getType()->isPointerTy())
    {
        elemSize = 1;
    }
    else
    {
        assert(false && "unsupported type for element size");
    }
    u32_t size = std::min((u32_t)Options::MaxFieldLimit(),
                          static_cast<u32_t>(lowerInteger(len)));
    u32_t range_val = size / elemSize;

    for (u32_t index = 0; index < range_val; index++)
    {
        if (ae->getAddressSet(dst, node).isBottom())
            break;
        const SVF::AddressSet locations =
            ae->getGepObjAddrs(dst, integerInterval(index), node);
        if (!locations.isFinite())
            break;
        for (SVF::Location location : locations)
        {
            if (ae->hasMemoryValue(location, node))
            {
                SVF::Interval value = ae->getMemoryInterval(location, node);
                value.joinWith(elem);
                ae->updateMemoryValue(location, value,
                                      ae->getMemoryAddressSet(location, node),
                                      node);
            }
            else
            {
                ae->updateMemoryValue(location, elem, SVF::AddressSet::bottom(),
                                      node);
            }
        }
    }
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
