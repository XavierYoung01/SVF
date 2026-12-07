//===- AEDetector.cpp -- Vulnerability Detectors---------------------------------//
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
//  Created on: May 1, 2025
//      Author: Xiao Cheng, Jiawei Wang, Mingxiu Wang
//

#include <AE/Svfexe/AEDetector.h>
#include <AE/Svfexe/AbsExtAPI.h>
#include <AE/Svfexe/AbstractInterpretation.h>
#include "AE/Core/AddressDomain.h"
#include "AE/Svfexe/RelationalOptions.h"
#include <limits>
#include <algorithm>

using namespace SVF;

namespace
{
Interval integerInterval(s64_t value)
{
    return Interval::singleton(Rational(value));
}

bool upperAtLeast(const Interval& interval, u32_t size)
{
    return interval.upper().isPlusInfinity() ||
           (interval.upper().isFinite() && interval.upper().value() >= Rational(size));
}

bool isLibcCtypeTable(const BaseObjVar* obj)
{
    return RelationalOptions::LibcValueModels() && obj &&
           (obj->getName() == "__svf_libc_ctype_table_a" ||
            obj->getName() == "__svf_libc_ctype_table_b");
}

Interval accessOffsetForObject(const BufOverflowDetector& detector, const SVFVar* object,
                               const Interval& offset)
{
    if (SVFUtil::isa<BaseObjVar>(object))
        return offset;
    if (const auto* field = SVFUtil::dyn_cast<GepObjVar>(object))
        return add(detector.getGepObjOffsetFromBase(field), offset);
    assert(SVFUtil::isa<DummyObjVar>(object) && "Unknown object type");
    return Interval::top();
}
}

/**
 * @brief Detects buffer overflow issues within a given ICFG node.
 *
 * This function handles both non-call nodes, where it analyzes GEP (GetElementPtr)
 * instructions for potential buffer overflows, and call nodes, where it checks
 * for external API calls that may cause overflows.
 *
 * @param as Reference to the abstract state.
 * @param node Pointer to the ICFG node.
 */
AbstractInterpretation& BufOverflowDetector::analysis() const
{
    return analysis_ ? *analysis_ : AbstractInterpretation::getAEInstance();
}

void BufOverflowDetector::detect(const ICFGNode* node)
{
    auto& ae = analysis();
    if (!SVFUtil::isa<CallICFGNode>(node))
    {
        // Handle non-call nodes by analyzing GEP instructions
        for (const SVFStmt* stmt : node->getSVFStmts())
        {
            if (const GepStmt* gep = SVFUtil::dyn_cast<GepStmt>(stmt))
            {
                if (!observer_)
                    QueryLedger::instance().visit(node, gep, "buffer-overflow");
                PAG* svfir = PAG::getPAG();

                // Update the GEP object offset from its base
                const AddressSet lhsVal = ae.getAddressSet(gep->getLHSVar(), node);
                const AddressSet objAddrs = ae.getAddressSet(gep->getRHSVar(), node);
                bool hasUnknownSizeTarget = objAddrs.isBottom() || !objAddrs.isFinite();
                const AddressSet targets = hasUnknownSizeTarget ? AddressSet::bottom() : objAddrs;
                const bool ctypeTable = std::any_of(targets.begin(), targets.end(),
                    [&](Location location)
                    {
                        const auto* object = ae.objectAt(location);
                        return object && isLibcCtypeTable(svfir->getBaseObject(object->getId()));
                    });
                const Interval gepOffset = ae.getGepByteOffset(gep, ctypeTable);
                updateGepObjOffsetFromBase(node, lhsVal, objAddrs, gepOffset);
                for (const auto& addr : targets)
                {
                    const ObjVar* object = ae.objectAt(addr);
                    NodeID objId = object ? object->getId() : PAGBase::NullPtr;
                    if (!object || svfir->isNullOrBlkObj(objId) ||
                            ae.isFreedMemory(addr, node))
                    {
                        if (std::getenv("AE_RELATIONAL_SIZE_DEBUG"))
                            SVFUtil::errs() << "AE_SIZE_SKIP gep=" << gep->getEdgeID() << " node=" << node->getId()
                                            << " reason=" << (!object ? "noobj" : svfir->isNullOrBlkObj(objId) ? "nullblk" : "freed") << '\n';
                        hasUnknownSizeTarget = true;
                        continue;
                    }
                    u32_t size = 0;
                    u32_t lower = 0;
                    bool knownSize = false;
                    const AddrStmt* allocation = nullptr;
                    // like `int arr[10]` which has constant size before runtime
                    if (svfir->getBaseObject(objId)->isConstantByteSize())
                    {
                        size = svfir->getBaseObject(objId)->getByteSizeOfObj();
                        lower = size;
                        knownSize = true;
                    }
                    else
                    {
                        // like `int len = ***; int arr[len]`, whose size can only be known in runtime
                        const ICFGNode* addrNode = svfir->getBaseObject(objId)->getICFGNode();
                        if (!addrNode)
                        {
                            hasUnknownSizeTarget = true;
                            continue;
                        }
                        for (const SVFStmt* stmt2 : addrNode->getSVFStmts())
                        {
                            if (const AddrStmt* addrStmt = SVFUtil::dyn_cast<AddrStmt>(stmt2))
                            {
                                const auto bounds = ae.getAllocaInstByteSize(addrStmt);
                                size = bounds.upperBound;
                                lower = bounds.lowerBound;
                                knownSize = true;
                                allocation = addrStmt;
                            }
                        }
                    }

                    if (!knownSize)
                    {
                        hasUnknownSizeTarget = true;
                        continue;
                    }
                    if (observer_)
                    {
                        const auto* field = SVFUtil::dyn_cast<GepObjVar>(object);
                        const Interval base = field && !hasGepObjOffsetFromBase(field) ? Interval::top() :
                                              accessOffsetForObject(*this, object, integerInterval(0));
                        observer_({node, gep, gep->getRHSVar(), nullptr, svfir->getBaseObject(objId),
                                   allocation, base, gepOffset, object});
                        continue;
                    }
                    // Calculate access offset and check for potential overflow
                    Interval accessOffset = accessOffsetForObject(*this, object, gepOffset);
                    if (std::getenv("AE_RELATIONAL_SIZE_DEBUG") && upperAtLeast(accessOffset, lower))
                        SVFUtil::errs() << "AE_SIZE_CAND gep=" << gep->getEdgeID() << " node=" << node->getId()
                                        << " alloc=" << (allocation ? 1 : 0) << " base=" << SVFUtil::isa<BaseObjVar>(object)
                                        << " size=" << size << " off=" << accessOffset.toString() << '\n';
                    bool outOfBounds = upperAtLeast(accessOffset, lower) ||
                        (ctypeTable && (accessOffset.isBottom() || !accessOffset.lower().isFinite() ||
                                       accessOffset.lower().value() < Rational(0)));
                    if (allocation && allocation->isHostedArgv())
                    {
                        const auto& indices = gep->getOffsetVarAndGepTypePairVec();
                        if (!SVFUtil::isa<BaseObjVar>(object) || indices.size() != 1 ||
                                !SVFUtil::isa<SVFPointerType>(indices.front().second) ||
                                !gep->getAccessPath().gepSrcPointeeType()->isPointerTy())
                            outOfBounds = true;
                        else
                        {
                            const auto* index = indices.front().first;
                            const auto constant = gep->getAccessPath().constantIndex(index);
                            const Interval indexRange = constant ? integerInterval(*constant) :
                                ae.getInterval(index, node);
                            outOfBounds = (outOfBounds || indexRange.isBottom() ||
                                !indexRange.lower().isFinite() ||
                                indexRange.lower().value() < Rational(0)) &&
                                !ae.hostedArgvIndexBelowArgc(gep, allocation, node, false);
                        }
                    }
                    else if (outOfBounds && allocation && SVFUtil::isa<BaseObjVar>(object))
                        outOfBounds = !ae.relationalOffsetBelowSize(gep, allocation, node);
                    if (outOfBounds)
                    {
                        addBugToReporter(stmt->getICFGNode(),
                        {Interval::closed(Rational(lower), Rational(size)), accessOffset}, stmt);
                    }
                }
                if (observer_ && hasUnknownSizeTarget)
                    observer_({node, gep, gep->getRHSVar(), nullptr, nullptr, nullptr,
                               Interval::top(), gepOffset});
                if (hasUnknownSizeTarget)
                    addBugToReporter(node,
                {
                    Interval(Bound::finite(Rational(0)), Bound::plusInfinity()),
                    gepOffset
                }, stmt);
            }
        }
    }
    else
    {
        // Handle call nodes by checking for external API calls
        const CallICFGNode* callNode = SVFUtil::cast<CallICFGNode>(node);
        if (SVFUtil::isExtCall(callNode->getCalledFunction()))
        {
            if (!observer_)
                QueryLedger::instance().visit(node, nullptr, "buffer-overflow");
            detectExtAPI(callNode);
        }
    }
}

/**
 * @brief Handles stub functions within the ICFG node.
 *
 * This function is a placeholder for handling stub functions within the ICFG node.
 *
 * @param node Pointer to the ICFG node.
 */
void BufOverflowDetector::handleStubFunctions(const SVF::CallICFGNode* callNode)
{
    if (observer_)
        return;
    // get function name
    std::string funcName = callNode->getCalledFunction()->getName();
    auto& ae = analysis();
    if (funcName == "SAFE_BUFACCESS")
    {
        ae.getUtils()->checkpoints.erase(callNode);
        if (callNode->arg_size() < 2)
            return;
        Interval val = ae.getInterval(callNode->getArgument(1), callNode);
        if (val.isBottom())
        {
            val = integerInterval(0);
            assert(false && "SAFE_BUFACCESS size is bottom");
        }
        const ValVar* arg0Val = callNode->getArgument(0);
        bool isSafe = canSafelyAccessMemory(arg0Val, val, callNode);
        if (isSafe)
        {
            SVFUtil::outs() << SVFUtil::sucMsg("success: expected safe buffer access at SAFE_BUFACCESS")
                            << " — " << callNode->toString() << "\n";
            return;
        }
        else
        {
            SVFUtil::outs() << SVFUtil::errMsg("failure: unexpected buffer overflow at SAFE_BUFACCESS")
                            << " — Position: " << callNode->getSourceLoc() << "\n";
            assert(false);
        }
    }
    else if (funcName == "UNSAFE_BUFACCESS")
    {
        ae.getUtils()->checkpoints.erase(callNode);
        if (callNode->arg_size() < 2) return;
        Interval val = ae.getInterval(callNode->getArgument(1), callNode);
        if (val.isBottom())
        {
            assert(false && "UNSAFE_BUFACCESS size is bottom");
        }
        const ValVar* arg0Val = callNode->getArgument(0);
        bool isSafe = canSafelyAccessMemory(arg0Val, val, callNode);
        if (!isSafe)
        {
            SVFUtil::outs() << SVFUtil::sucMsg("success: expected buffer overflow at UNSAFE_BUFACCESS")
                            << " — " << callNode->toString() << "\n";
            return;
        }
        else
        {
            SVFUtil::outs() << SVFUtil::errMsg("failure: buffer overflow expected at UNSAFE_BUFACCESS, but none detected")
                            << " — Position: " << callNode->getSourceLoc() << "\n";
            assert(false);
        }
    }
}

/**
 * @brief Initializes external API buffer overflow check rules.
 *
 * This function sets up rules for various memory-related functions like memcpy,
 * memset, etc., defining which arguments should be checked for buffer overflows.
 */
void BufOverflowDetector::initExtAPIBufOverflowCheckRules()
{
    extAPIBufOverflowCheckRules["llvm_memcpy_p0i8_p0i8_i64"] = {{0, 2}, {1, 2}};
    extAPIBufOverflowCheckRules["llvm_memcpy_p0_p0_i64"] = {{0, 2}, {1, 2}};
    extAPIBufOverflowCheckRules["llvm_memcpy_p0i8_p0i8_i32"] = {{0, 2}, {1, 2}};
    extAPIBufOverflowCheckRules["llvm_memcpy"] = {{0, 2}, {1, 2}};
    extAPIBufOverflowCheckRules["llvm_memmove"] = {{0, 2}, {1, 2}};
    extAPIBufOverflowCheckRules["llvm_memmove_p0i8_p0i8_i64"] = {{0, 2}, {1, 2}};
    extAPIBufOverflowCheckRules["llvm_memmove_p0_p0_i64"] = {{0, 2}, {1, 2}};
    extAPIBufOverflowCheckRules["llvm_memmove_p0i8_p0i8_i32"] = {{0, 2}, {1, 2}};
    extAPIBufOverflowCheckRules["__memcpy_chk"] = {{0, 2}, {1, 2}};
    extAPIBufOverflowCheckRules["memmove"] = {{0, 2}, {1, 2}};
    extAPIBufOverflowCheckRules["bcopy"] = {{0, 2}, {1, 2}};
    extAPIBufOverflowCheckRules["memccpy"] = {{0, 3}, {1, 3}};
    extAPIBufOverflowCheckRules["__memmove_chk"] = {{0, 2}, {1, 2}};
    extAPIBufOverflowCheckRules["llvm_memset"] = {{0, 2}};
    extAPIBufOverflowCheckRules["llvm_memset_p0i8_i32"] = {{0, 2}};
    extAPIBufOverflowCheckRules["llvm_memset_p0i8_i64"] = {{0, 2}};
    extAPIBufOverflowCheckRules["llvm_memset_p0_i64"] = {{0, 2}};
    extAPIBufOverflowCheckRules["__memset_chk"] = {{0, 2}};
    extAPIBufOverflowCheckRules["wmemset"] = {{0, 2}};
    extAPIBufOverflowCheckRules["strncpy"] = {{0, 2}, {1, 2}};
    extAPIBufOverflowCheckRules["iconv"] = {{1, 2}, {3, 4}};
}

/**
 * @brief Handles external API calls related to buffer overflow detection.
 *
 * This function checks the type of external memory API (e.g., memcpy, memset, strcpy, strcat)
 * and applies the corresponding buffer overflow checks based on predefined rules.
 *
 * @param call Pointer to the call ICFG node.
 */
void BufOverflowDetector::detectExtAPI(const CallICFGNode* call)
{
    assert(call->getCalledFunction() && "FunObjVar* is nullptr");
    auto& ae = analysis();

    AbsExtAPI::ExtAPIType extType = AbsExtAPI::UNCLASSIFIED;

    // Determine the type of external memory API
    for (const std::string &annotation : ExtAPI::getExtAPI()->getExtFuncAnnotations(call->getCalledFunction()))
    {
        if (annotation.find("MEMCPY") != std::string::npos)
            extType = AbsExtAPI::MEMCPY;
        if (annotation.find("MEMSET") != std::string::npos)
            extType = AbsExtAPI::MEMSET;
        if (annotation.find("STRCPY") != std::string::npos)
            extType = AbsExtAPI::STRCPY;
        if (annotation.find("STRCAT") != std::string::npos)
            extType = AbsExtAPI::STRCAT;
    }

    // The observer resolves the same rule for LLVM's intrinsic spelling.
    // The existing alarm path keeps its original exact-name lookup.
    const auto& name = call->getCalledFunction()->getName();
    auto rule = extAPIBufOverflowCheckRules.find(name);
    if (observer_ && rule == extAPIBufOverflowCheckRules.end())
    {
        if (name.compare(0, 12, "llvm.memcpy.") == 0)
            rule = extAPIBufOverflowCheckRules.find("llvm_memcpy");
        else if (name.compare(0, 13, "llvm.memmove.") == 0)
            rule = extAPIBufOverflowCheckRules.find("llvm_memmove");
        else if (name.compare(0, 12, "llvm.memset.") == 0)
            rule = extAPIBufOverflowCheckRules.find("llvm_memset");
    }
    BufferOverflowInfo info;
    if (extType == AbsExtAPI::MEMCPY || extType == AbsExtAPI::MEMSET)
    {
        if (rule == extAPIBufOverflowCheckRules.end())
        {
            SVFUtil::errs() << "Warning: " << name << " is not in the rules, please implement it\n";
            return;
        }
        for (const auto& [buffer, size] : rule->second)
        {
            if (observer_ && (buffer >= call->arg_size() || size >= call->arg_size()))
                continue;
            const auto* count = call->getArgument(size);
            const Interval offset = subtract(ae.getInterval(count, call), integerInterval(1));
            const auto* arg = call->getArgument(buffer);
            if (!canSafelyAccessMemory(arg, offset, call, &info, count))
                addBugToReporter(call, info);
        }
    }
    else if (extType == AbsExtAPI::STRCPY)
    {
        if (!detectStrcpy(call, info))
        {
            addBugToReporter(call, info);
        }
    }
    else if (extType == AbsExtAPI::STRCAT)
    {
        if (!detectStrcat(call, info))
        {
            addBugToReporter(call, info);
        }
    }
    else if (call->getCalledFunction()->getName() == "strlen" && call->arg_size() >= 1)
    {
        // strlen reads bytes 0..len (len = the terminator index).
        const ValVar* string = call->getArgument(0);
        const auto length = ae.getUtils()->strlenReadLength(call);
        if (!ae.getUtils()->checkedStrlenCap(string, call, length) && !observer_)
            addBugToReporter(call, {Interval::top(), length});
    }
    else
    {
        // Handle other cases
    }
}

/**
 * @brief Retrieves the access offset for a given object and GEP statement.
 *
 * This function calculates the access offset for a base object or a sub-object of an
 * aggregate object (using GEP). If the object is a dummy object, it returns a top interval value.
 *
 * @param objId The ID of the object.
 * @param gep Pointer to the GEP statement.
 * @return The interval value of the access offset.
 */
Interval BufOverflowDetector::getAccessOffset(SVF::NodeID objId, const SVF::GepStmt* gep)
{
    const auto* object = PAG::getPAG()->getSVFVar(objId);
    if (SVFUtil::isa<BaseObjVar>(object) || SVFUtil::isa<GepObjVar>(object))
        return accessOffsetForObject(*this, object,
                                     analysis().getGepByteOffset(gep));
    assert(SVFUtil::isa<DummyObjVar>(object) && "Unknown object type");
    return Interval::top();
}

/**
 * @brief Updates the offset of a GEP object from its base.
 *
 * This function calculates and stores the offset of a GEP object from its base
 * object using the addresses and offsets provided.
 *
 * @param gepAddrs The addresses of the GEP objects.
 * @param objAddrs The addresses of the base objects.
 * @param offset The interval value of the offset.
 */
void BufOverflowDetector::updateGepObjOffsetFromBase(const ICFGNode* node,
        const SVF::AddressSet& gepAddrs,
        const SVF::AddressSet& objAddrs,
        const SVF::Interval& offset)
{
    if (!gepAddrs.isFinite() || (!RelationalOptions::JoinGepOffsets() &&
                                (!objAddrs.isFinite() || objAddrs.isBottom())))
        return;

    auto& ae = analysis();
    gepTargets_.clear();
    for (const auto location : gepAddrs)
        if (const auto* object = ae.objectAt(location))
            if (const auto* target = SVFUtil::dyn_cast<GepObjVar>(object))
                gepTargets_.push_back(target);
    if (gepTargets_.empty())
        return;

    if (RelationalOptions::JoinGepOffsets())
    {
        joinGepOffsets(node, objAddrs, offset);
        return;
    }

    bool filled = false;
    bool assignedBaseOffset = false;
    for (const auto location : objAddrs)
    {
        const auto* source = ae.objectAt(location);
        if (!source)
            continue;
        if (SVFUtil::isa<BaseObjVar>(source))
        {
            // Base sources overwrite every destination with the same offset.
            if (!assignedBaseOffset)
                for (const auto* target : gepTargets_)
                    addToGepObjOffsetFromBase(target, offset);
            filled = true;
            assignedBaseOffset = true;
#ifdef NDEBUG
            return;
#endif
        }
        else if (const auto* gep = SVFUtil::dyn_cast<GepObjVar>(source))
        {
#ifdef NDEBUG
            if (filled)
                continue;
#endif
            const auto found = gepObjOffsetFromBase.find(gep);
            if (found == gepObjOffsetFromBase.end())
            {
                assert(observer_ && "GEP RHS object has no offset from base");
                continue;
            }
            if (!filled)
            {
                // The first known GEP source seeds only unset destinations.
                // Once they exist, subsequent GEP sources leave them alone.
                const Interval combined = SVF::add(found->second, offset);
                for (const auto* target : gepTargets_)
                    gepObjOffsetFromBase.try_emplace(target, combined);
                filled = true;
            }
        }
    }
}

Interval BufOverflowDetector::getGepObjOffsetFromBase(const GepObjVar* obj) const
{
    const auto offset = gepObjOffsetFromBase.find(obj);
    if (offset != gepObjOffsetFromBase.end())
        return offset->second;
    if (RelationalOptions::JoinGepOffsets())
        return Interval::top();
    assert(false && "GepObjVar not found in gepObjOffsetFromBase");
    abort();
}

void BufOverflowDetector::joinGepOffsets(const ICFGNode* node,
        const SVF::AddressSet& sources, const Interval& offset)
{
    // A field object identifies an allocation base and a summarized field.
    // Several actual offsets for that base can map to the same field.
    Map<const BaseObjVar*, Interval> contributions;
    Set<const GepObjVar*> sourceFields;
    bool unknownSource = !sources.isFinite() || sources.isBottom() || offset.isBottom();
    if (!unknownSource)
        for (Location location : sources)
        {
            const auto* object = analysis().objectAt(location);
            if (!object)
            {
                unknownSource = true;
                continue;
            }
            if (const auto* field = SVFUtil::dyn_cast<GepObjVar>(object))
            {
                sourceFields.insert(field);
                auto entry = contributions.try_emplace(field->getBaseObj(), Interval::bottom()).first;
                entry->second.joinWith(add(getGepObjOffsetFromBase(field), offset));
            }
            else if (const auto* base = SVFUtil::dyn_cast<BaseObjVar>(object);
                     base && !base->isBlackHoleObj())
            {
                auto entry = contributions.try_emplace(base, Interval::bottom()).first;
                entry->second.joinWith(offset);
            }
            else
                unknownSource = true;
        }

    // Read every source before writing any target. A summary slot can be
    // both an input and an output of the same GEP.
    for (const auto* target : gepTargets_)
    {
        const auto contribution = contributions.find(target->getBaseObj());
        const Interval next = unknownSource || contribution == contributions.end()
                              ? Interval::top() : contribution->second;
        const auto& oldOffsets = std::as_const(gepObjOffsetFromBase);
        const auto entry = oldOffsets.find(target);
        if (entry == oldOffsets.end())
        {
            gepObjOffsetFromBase.try_emplace(target, next);
            continue;
        }
        if (next.isSubsetOf(entry->second))
            continue;

        Interval joined = entry->second;
        joined.joinWith(next);
        auto& growth = gepOffsetGrowth[target];
        const bool selfFeeding = sourceFields.count(target) != 0;
        if (selfFeeding || growth >= Options::WidenDelay())
        {
            Interval widened = entry->second;
            widened.widenWith(joined);
            joined = std::move(widened);
        }
        else
            ++growth;
        if (std::getenv("AE_GEP_OFFSET_TRACE"))
            SVFUtil::errs() << "AE_GEP_OFFSET_JOIN\t" << node->getId() << '\t'
                            << target->getId() << '\t' << selfFeeding << '\t'
                            << entry->second.toString() << '\t' << next.toString() << '\t'
                            << joined.toString() << '\n';
        gepObjOffsetFromBase.insert_or_assign(target, std::move(joined));
    }
}

/**
 * @brief Detects buffer overflow in 'strcpy' function calls.
 *
 * This function checks if the destination buffer can safely accommodate the
 * source string being copied, accounting for the null terminator.
 *
 * @param as Reference to the abstract state.
 * @param call Pointer to the call ICFG node.
 * @return True if the memory access is safe, false otherwise.
 */
bool BufOverflowDetector::detectStrcpy(const CallICFGNode *call, BufferOverflowInfo& info)
{
    const ValVar* arg0Val = call->getArgument(0);
    const ValVar* arg1Val = call->getArgument(1);
    auto& ae = analysis();
    Interval strLen = ae.getUtils()->getStrlen(arg1Val, call);
    return canSafelyAccessMemory(arg0Val, ae.getUtils()->getStringLastByte(call, strLen), call, &info);
}

bool BufOverflowDetector::detectStrcat(const CallICFGNode *call, BufferOverflowInfo& info)
{
    auto& ae = analysis();
    const std::vector<std::string> strcatGroup = {"__strcat_chk", "strcat", "__wcscat_chk", "wcscat"};
    const std::vector<std::string> strncatGroup = {"__strncat_chk", "strncat", "__wcsncat_chk", "wcsncat"};

    const auto& name = call->getCalledFunction()->getName();
    if (std::find(strcatGroup.begin(), strcatGroup.end(), name) != strcatGroup.end() ||
            std::find(strncatGroup.begin(), strncatGroup.end(), name) != strncatGroup.end())
    {
        const ValVar* destination = call->getArgument(0);
        const Interval length = ae.getUtils()->getStrlen(destination, call);
        return canSafelyAccessMemory(destination,
                                     ae.getUtils()->getStringLastByte(call, length), call, &info);
    }
    else
    {
        assert(false && "Unknown strcat function, please add it to strcatGroup or strncatGroup");
        abort();
    }
}

/**
 * @brief Checks if a memory access is safe given a specific buffer length.
 *
 * This function ensures that a given memory access, starting at a specific value,
 * does not exceed the allocated size of the buffer.
 *
 * @param as Reference to the abstract state.
 * @param value Pointer to the SVF var.
 * @param len The interval value representing the length of the memory access.
 * @return True if the memory access is safe, false otherwise.
 */
bool BufOverflowDetector::canSafelyAccessMemory(const ValVar* value, const Interval& len,
        const ICFGNode* node, BufferOverflowInfo* info, const SVFVar* count)
{
    if (info) *info = {};
    PAG* svfir = PAG::getPAG();
    auto& ae = analysis();

    const AddressSet addresses = ae.getAddressSet(value, node);
    if (addresses.isBottom() || !addresses.isFinite())
    {
        if (observer_)
            observer_({node, nullptr, value, count, nullptr, nullptr, Interval::top(), len});
        return false;
    }
    for (Location location : addresses)
    {
        const ObjVar* object = ae.objectAt(location);
        if (location.isNull() || ae.isFreedMemory(location, node) || !object ||
                svfir->getBaseObject(object->getId())->isBlackHoleObj())
        {
            if (!observer_)
                return false;
            observer_({node, nullptr, value, count, nullptr, nullptr, Interval::top(), len});
        }
    }

    for (const auto& addr : addresses)
    {
        const ObjVar* object = ae.objectAt(addr);
        NodeID objId = object ? object->getId() : PAGBase::NullPtr;
        if (observer_ && (!object || addr.isNull() || ae.isFreedMemory(addr, node) ||
                          svfir->getBaseObject(objId)->isBlackHoleObj()))
            continue;
        const AddrStmt* allocation = nullptr;
        u32_t size = 0;
        u32_t lower = 0;
        // if the object is a constant size object, get the size directly
        if (svfir->getBaseObject(objId)->isConstantByteSize())
        {
            size = svfir->getBaseObject(objId)->getByteSizeOfObj();
            lower = size;
        }
        else
        {
            // if the object is not a constant size object, get the size from the addrStmt
            const ICFGNode* addrNode = svfir->getBaseObject(objId)->getICFGNode();
            if (!addrNode)
            {
                if (observer_)
                    continue;
                return false;
            }
            for (const SVFStmt* stmt2 : addrNode->getSVFStmts())
            {
                if (const AddrStmt* addrStmt = SVFUtil::dyn_cast<AddrStmt>(stmt2))
                {
                    allocation = addrStmt;
                    const auto bounds = ae.getAllocaInstByteSize(addrStmt);
                    size = bounds.upperBound;
                    lower = bounds.lowerBound;
                }
            }
        }

        if (observer_)
        {
            const auto* field = SVFUtil::dyn_cast<GepObjVar>(object);
            const Interval base = field && !hasGepObjOffsetFromBase(field) ? Interval::top() :
                                  accessOffsetForObject(*this, object, integerInterval(0));
            observer_({node, nullptr, value, count, svfir->getBaseObject(objId), allocation, base, len, object});
            continue;
        }

        Interval offset = integerInterval(0);
        // if the object is a GepObjVar, get the offset from the base object
        if (SVFUtil::isa<GepObjVar>(svfir->getSVFVar(objId)))
        {
            offset = add(getGepObjOffsetFromBase(SVFUtil::cast<GepObjVar>(svfir->getSVFVar(objId))), len);
        }
        else if (SVFUtil::isa<BaseObjVar>(svfir->getSVFVar(objId)))
        {
            // if the object is a BaseObjVar, get the offset directly
            offset = len;
        }

        // if the offset is greater than the size, return false
        if (upperAtLeast(offset, lower))
        {
            if (info) *info = {Interval::closed(Rational(lower), Rational(size)), offset};
            return false;
        }
    }
    return true;
}

void NullptrDerefDetector::detect(const ICFGNode* node)
{
    if (SVFUtil::isa<CallICFGNode>(node))
    {
        // external API like memset(*dst, elem, sz)
        // we check if it's external api and check the corrisponding index
        const CallICFGNode* callNode = SVFUtil::cast<CallICFGNode>(node);
        if (SVFUtil::isExtCall(callNode->getCalledFunction()))
        {
            QueryLedger::instance().visit(node, nullptr, "null-dereference");
            detectExtAPI(callNode);
        }
    }
    else
    {
        for (const auto& stmt: node->getSVFStmts())
        {
            if (const GepStmt* gep = SVFUtil::dyn_cast<GepStmt>(stmt))
            {
                QueryLedger::instance().visit(node, gep, "null-dereference");
                // like llvm bitcode `p = gep p, idx`
                // we check rhs p's all address are valid mem
                const ValVar* rhs = gep->getRHSVar();
                if (!canSafelyDerefPtr(rhs, node))
                {
                    addBugToReporter(stmt->getICFGNode(), stmt);
                }
            }
            else if (const LoadStmt* load = SVFUtil::dyn_cast<LoadStmt>(stmt))
            {
                // This query classifies the loaded pointer value. A load
                // returning a number has no loaded pointer to classify.
                const ValVar* lhs = load->getLHSVar();
                if (!lhs->isPointer())
                    continue;
                QueryLedger::instance().visit(node, load, "null-dereference");
                if (!canSafelyDerefPtr(lhs, node))
                {
                    addBugToReporter(stmt->getICFGNode(), stmt);
                }
            }
        }
    }
}

void NullptrDerefDetector::handleStubFunctions(const CallICFGNode* callNode)
{
    std::string funcName = callNode->getCalledFunction()->getName();
    auto& ae = AbstractInterpretation::getAEInstance();
    if (funcName == "UNSAFE_LOAD")
    {
        // void UNSAFE_LOAD(void* ptr);
        ae.getUtils()->checkpoints.erase(callNode);
        if (callNode->arg_size() < 1)
            return;

        const ValVar* arg0Val = callNode->getArgument(0);
        // opt may directly dereference a null pointer and call UNSAFE_LOAD(null)
        bool isSafe = canSafelyDerefPtr(arg0Val, callNode) && arg0Val->getId() != 0;
        SVFUtil::outs() << "[UNSAFE_LOAD] node=" << callNode->getId()
                        << " arg0=" << arg0Val->getId() << " isSafe=" << isSafe
                        << "\n";
        if (!isSafe)
        {
            SVFUtil::outs() << SVFUtil::sucMsg("success: expected null dereference at UNSAFE_LOAD")
                            << " — " << callNode->toString() << "\n";
            return;
        }
        else
        {
            SVFUtil::outs() << SVFUtil::errMsg("failure: null dereference expected at UNSAFE_LOAD, but none detected")
                            << " — Position: " << callNode->getSourceLoc() << "\n";
            assert(false);
        }
    }
    else if (funcName == "SAFE_LOAD")
    {
        // void SAFE_LOAD(void* ptr);
        ae.getUtils()->checkpoints.erase(callNode);
        if (callNode->arg_size() < 1) return;
        const ValVar* arg0Val = callNode->getArgument(0);
        // opt may directly dereference a null pointer and call UNSAFE_LOAD(null)ols
        bool isSafe = canSafelyDerefPtr(arg0Val, callNode) && arg0Val->getId() != 0;
        if (isSafe)
        {
            SVFUtil::outs() << SVFUtil::sucMsg("success: expected safe dereference at SAFE_LOAD")
                            << " — " << callNode->toString() << "\n";
            return;
        }
        else
        {
            SVFUtil::outs() << SVFUtil::errMsg("failure: unexpected null dereference at SAFE_LOAD")
                            << " — Position: " << callNode->getSourceLoc() << "\n";
            assert(false);
        }
    }
}

void NullptrDerefDetector::detectExtAPI(const CallICFGNode* call)
{
    assert(call->getCalledFunction() && "FunObjVar* is nullptr");
    // get ext type
    // get argument index which are nullptr deref checkpoints for extapi
    std::vector<u32_t> tmp_args;
    for (const std::string &annotation: ExtAPI::getExtAPI()->getExtFuncAnnotations(call->getCalledFunction()))
    {
        if (annotation.find("MEMCPY") != std::string::npos)
        {
            if (call->arg_size() < 4)
            {
                // for memcpy(void* dest, const void* src, size_t n)
                tmp_args.push_back(0);
                tmp_args.push_back(1);
            }
            else
            {
                // for unsigned long iconv(void* cd, char **restrict inbuf, unsigned long *restrict inbytesleft, char **restrict outbuf, unsigned long *restrict outbytesleft)
                tmp_args.push_back(1);
                tmp_args.push_back(2);
                tmp_args.push_back(3);
                tmp_args.push_back(4);
            }
        }
        else if (annotation.find("MEMSET") != std::string::npos)
        {
            // for memset(void* dest, elem, sz)
            tmp_args.push_back(0);
        }
        else if (annotation.find("STRCPY") != std::string::npos)
        {
            // for strcpy(void* dest, void* src)
            tmp_args.push_back(0);
            tmp_args.push_back(1);
        }
        else if (annotation.find("STRCAT") != std::string::npos)
        {
            // for strcat(void* dest, const void* src)
            // for strncat(void* dest, const void* src, size_t n)
            tmp_args.push_back(0);
            tmp_args.push_back(1);
        }
    }

    for (const auto &arg: tmp_args)
    {
        if (call->arg_size() <= arg)
            continue;
        const ValVar* argVal = call->getArgument(arg);
        if (argVal && !canSafelyDerefPtr(argVal, call))
        {
            addBugToReporter(call);
        }
    }
}

bool NullptrDerefDetector::canSafelyDerefPtr(const ValVar* value,
        const ICFGNode* node)
{
    auto& ae = AbstractInterpretation::getAEInstance();
    const SVF::AddressSet addresses = ae.getAddressSet(value, node);
    if (addresses.isBottom() || !addresses.isFinite())
        return false;
    for (SVF::Location location : addresses)
    {
        if (location.isNull())
            return false;
        const ObjVar* object = ae.objectAt(location);
        const BaseObjVar* base =
            object ? PAG::getPAG()->getBaseObject(object->getId()) : nullptr;
        if (!base || base->isBlackHoleObj() ||
                ae.isFreedMemory(location, node))
            return false;
    }
    return true;
}
