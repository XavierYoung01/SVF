//===- AbstractStateManager.cpp -- AE state-access implementations ---//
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
// State-access bodies factored out of AbstractInterpretation.cpp /
// SparseAbstractInterpretation.cpp.  Class declarations stay in their
// respective headers; this file just hosts the implementations of the
// methods that used to live on the (now-folded) AbstractStateManager —
// trace lookup, value get/has/update, GEP / load / store helpers, and
// def/use queries — for dense and semi-sparse.  Full-sparse stubs and
// SVFG-backed overrides live in SparseAbstractInterpretation.cpp.
//

#include "AE/Svfexe/AbstractInterpretation.h"

#include "Graphs/PAG.h"
#include "AE/Svfexe/RelationalOptions.h"
#include "Util/CheckedInt64.h"
#include "Util/Options.h"

#include <cassert>
#include <algorithm>
#include <cstdlib>
#include <iostream>

namespace SVF
{

namespace
{

s64_t finiteEndpoint(const SVF::Bound& bound, s64_t fallback)
{
    if (!bound.isFinite())
        return fallback;
    std::int64_t result = 0;
    return bound.value().tryToInt64(result) ? result : fallback;
}

SVF::Interval finiteInterval(s64_t lower, s64_t upper)
{
    return SVF::Interval::closed(SVF::Rational(lower), SVF::Rational(upper));
}

Interval gepIndexInterval(const Interval& value, const ValVar& index,
                          const AccessPath& path)
{
    const auto width = path.getIndexBitWidth();
    const auto* type = SVFUtil::dyn_cast<SVFIntegerType>(index.getType());
    if (width && type && type->getBitWidth() > 64 && type->getBitWidth() > width)
        return wrapIntegerInterval(value, width, true);
    return value;
}

s64_t scaleGepIndex(s64_t index, u32_t elements)
{
    const s64_t limit = Options::MaxFieldLimit();
    if (elements && index > limit / elements)
        return limit;

    std::int64_t scaled;
    return CheckedInt64::mul(index, elements, scaled) ? scaled : CheckedInt64::Min;
}

bool constantInterval(const ValVar* value, SVF::Interval& interval)
{
    if (const auto* integer = SVFUtil::dyn_cast<ConstIntValVar>(value))
    {
        interval =
            SVF::Interval::singleton(SVFIRAdapter::integerConstant(*integer));
        return true;
    }
    if (const auto* floating = SVFUtil::dyn_cast<ConstFPValVar>(value))
    {
        interval = SVFIRAdapter::floatingConstant(floating->getFPValue());
        return true;
    }
    return false;
}

} // namespace

void AbstractInterpretation::updateInterval(const SVFVar* variable,
        const SVF::Interval& interval,
        const ICFGNode* node)
{
    updateValue(variable, interval, SVF::AddressSet::bottom(), node);
}

void AbstractInterpretation::updateAddressSet(const SVFVar* variable,
        const SVF::AddressSet& addresses,
        const ICFGNode* node)
{
    updateValue(variable, SVF::Interval::bottom(), addresses, node);
}

SVF::Interval AbstractInterpretation::getGepElementIndex(const GepStmt* gep)
{
    const ICFGNode* node = gep->getICFGNode();
    if (gep->isConstantOffset())
        return SVF::Interval::singleton(
                   SVF::Rational(static_cast<s64_t>(gep->accumulateConstantOffset())));

    SVF::Interval result = SVF::Interval::singleton(SVF::Rational());
    for (int index =
                static_cast<int>(gep->getOffsetVarAndGepTypePairVec().size()) - 1;
            index >= 0; --index)
    {
        const ValVar* variable =
            gep->getOffsetVarAndGepTypePairVec()[index].first;
        const SVFType* type =
            gep->getOffsetVarAndGepTypePairVec()[index].second;

        s64_t lower = 0;
        s64_t upper = 0;
        if (const auto constant = gep->getAccessPath().constantIndex(variable))
            lower = upper = *constant;
        else
        {
            const auto value = gepIndexInterval(getInterval(variable, node), *variable,
                                                gep->getAccessPath());
            // The interpreter uses field zero for an unavailable index.
            if (!value.isBottom())
            {
                lower = finiteEndpoint(value.lower(), 0);
                upper = finiteEndpoint(value.upper(), Options::MaxFieldLimit());
            }
        }

        if (SVFUtil::isa<SVFPointerType>(type))
        {
            const auto elements = gep->getAccessPath().getElementNum(
                                      gep->getAccessPath().gepSrcPointeeType());
            lower = scaleGepIndex(lower, elements);
            upper = scaleGepIndex(upper, elements);
        }
        else if (type && Options::ModelArrays())
        {
            const std::vector<u32_t>& flattened =
                PAG::getPAG()->getTypeInfo(type)->getFlattenedElemIdxVec();
            // Keep only the in-array indices. For a four-element array,
            // an unknown index gives [0, 3] and [1, 4] gives [1, 3].
            // If the ranges do not overlap, treat the offset as unknown.
            lower = std::max<s64_t>(lower, 0);
            upper = std::min(upper, static_cast<s64_t>(flattened.size()) - 1);
            if (lower > upper)
                return SVF::Interval::top();
            lower = PAG::getPAG()->getFlattenedElemIdx(type, lower);
            upper = PAG::getPAG()->getFlattenedElemIdx(type, upper);
        }
        else if (type)
        {
            lower = upper = 0;
        }
        result = SVF::add(result, finiteInterval(lower, upper));
    }
    result.meetWith(
        finiteInterval(0, static_cast<s64_t>(Options::MaxFieldLimit())));
    return result.isBottom() ? SVF::Interval::singleton(SVF::Rational()) : result;
}

SVF::Interval AbstractInterpretation::getGepByteOffset(const GepStmt* gep, bool preserveSignedRange)
{
    const ICFGNode* node = gep->getICFGNode();
    if (gep->isConstantOffset())
        return SVF::Interval::singleton(SVF::Rational(
                                            static_cast<s64_t>(gep->accumulateConstantByteOffset())));

    SVF::Interval result = SVF::Interval::singleton(SVF::Rational());
    for (int index =
                static_cast<int>(gep->getOffsetVarAndGepTypePairVec().size()) - 1;
            index >= 0; --index)
    {
        const ValVar* variable =
            gep->getOffsetVarAndGepTypePairVec()[index].first;
        const SVFType* type =
            gep->getOffsetVarAndGepTypePairVec()[index].second;

        if (SVFUtil::isa<SVFArrayType>(type) ||
                SVFUtil::isa<SVFPointerType>(type))
        {
            u32_t elementSize = 1;
            if (const auto* array = SVFUtil::dyn_cast<SVFArrayType>(type))
                elementSize = array->getTypeOfElement()->getByteSize();
            else
                elementSize =
                    gep->getAccessPath().gepSrcPointeeType()->getByteSize();

            if (preserveSignedRange)
            {
                const auto constant = gep->getAccessPath().constantIndex(variable);
                Interval index = constant ? finiteInterval(*constant, *constant) :
                    getInterval(variable, node);
                const auto* integer = SVFUtil::dyn_cast<SVFIntegerType>(variable->getType());
                const auto width = gep->getAccessPath().getIndexBitWidth();
                if (!constant && width && integer)
                {
                    if (index.isBottom())
                        index = Interval::top();
                    index = wrapIntegerInterval(index, std::min(width, integer->getBitWidth()), true);
                    // A widened character index keeps the source-width range
                    // even when the native interval for its load is Top.
                    for (const ValVar* input = variable; input->getInEdges().size() == 1;)
                    {
                        const auto* copy = SVFUtil::dyn_cast<CopyStmt>(*input->getInEdges().begin());
                        if (!copy || (copy->getCopyKind() != CopyStmt::SEXT &&
                                      copy->getCopyKind() != CopyStmt::ZEXT))
                            break;
                        input = SVFUtil::cast<ValVar>(copy->getRHSVar());
                        const auto* source = SVFUtil::dyn_cast<SVFIntegerType>(input->getType());
                        const bool sign = copy->getCopyKind() == CopyStmt::SEXT;
                        if (!source || source->getBitWidth() > width ||
                                (!sign && source->getBitWidth() == width))
                            break;
                        index.meetWith(integerRange(source->getBitWidth(), sign));
                        if (!sign)
                            break;
                    }
                }
                if (index.isBottom())
                    return Interval::top();
                const auto elementBytes = finiteInterval(elementSize, elementSize);
                result = SVF::add(result, SVF::multiply(index, elementBytes));
                continue;
            }
            s64_t lower;
            s64_t upper;
            if (const auto constant = gep->getAccessPath().constantIndex(variable))
                lower = upper = *constant;
            else
            {
                const auto value = gepIndexInterval(getInterval(variable, node), *variable,
                                                    gep->getAccessPath());
                lower = finiteEndpoint(value.lower(), 0);
                upper = finiteEndpoint(value.upper(), Options::MaxFieldLimit());
            }
            lower = scaleGepIndex(std::max<s64_t>(0, lower), elementSize);
            upper = scaleGepIndex(std::max<s64_t>(0, upper), elementSize);
            result = SVF::add(result, finiteInterval(lower, upper));
        }
        else if (const auto* structure = SVFUtil::dyn_cast<SVFStructType>(type))
        {
            const s64_t offset =
                gep->getAccessPath().getStructFieldOffset(variable, structure);
            result =
                SVF::add(result, SVF::Interval::singleton(SVF::Rational(offset)));
        }
        else
        {
            assert(false && "GEP type pair must be array, pointer, or structure");
            std::abort();
        }
    }
    return result;
}

SVF::AddressSet AbstractInterpretation::getGepObjAddrs(
    const ValVar* pointer, const SVF::Interval& offset, const ICFGNode* node)
{
    const SVF::AddressSet bases = getAddressSet(pointer, node);
    SVF::AddressSet result = SVF::AddressSet::bottom();
    if (offset.isBottom() || !bases.isFinite())
        return result;
    const auto endpoint = [](const SVF::Bound& bound)
    {
        return bound.isMinusInfinity() ? std::numeric_limits<s64_t>::min() :
               bound.isPlusInfinity() ? std::numeric_limits<s64_t>::max() :
               bound.value().toInt64();
    };
    const auto limit = static_cast<s64_t>(Options::MaxFieldLimit());
    const auto singleton = offset.isSingleton();
    // An unknown offset covers the modeled fields starting at the pointee.
    const auto lowestOffset = offset.isTop() ? 0 : -limit;
    // PAG takes the magnitude of negative offsets. Retain exact backward
    // offsets and exclude the one value with no signed magnitude.
    const auto minimum = singleton ? CheckedInt64::Min + 1 : lowestOffset;
    const auto lower = std::clamp(endpoint(offset.lower()), minimum, limit);
    const auto upper = singleton ? lower : std::min(endpoint(offset.upper()), limit);
    for (APOffset index = lower; index <= upper; ++index)
        for (SVF::Location location : bases)
        {
            const ObjVar* object = objectAt(location);
            if (!object || svfir->isNullOrBlkObj(object->getId()))
                continue;
            const ObjVar* base = object;
            if (isFreedMemory(location, node))
                base = SVFUtil::cast<ObjVar>(svfir->getGNode(svfir->getBlackHoleNode()));
            const NodeID field = svfir->getGepObjVar(base->getId(), index);
            result.insert(locationOf(SVFUtil::cast<ObjVar>(svfir->getGNode(field))));
        }
    return result;
}

AbstractInterpretation::AllocationSizeBounds
AbstractInterpretation::getAllocaInstByteSize(const AddrStmt* address)
{
    const ICFGNode* node = address->getICFGNode();
    const auto* object = SVFUtil::dyn_cast<ObjVar>(address->getRHSVar());
    if (!object)
    {
        assert(false && "Addr rhs value is not ObjVar");
        std::abort();
    }
    const BaseObjVar* base = svfir->getBaseObject(object->getId());
    if (!base)
        return {0, Options::MaxFieldLimit()};
    if (address->isHostedArgv())
    {
        const auto argc = getInterval(address->getArrSize().front(), node);
        const u64_t width = address->getLHSVar()->getType()->getByteSize();
        const auto bytes = [width](s64_t count)
        {
            const u64_t slots = static_cast<u64_t>(std::max<s64_t>(0, count)) + 1;
            return static_cast<u32_t>(std::min<u64_t>(
                slots * width, std::numeric_limits<u32_t>::max()));
        };
        const auto maxArgc = std::numeric_limits<std::int32_t>::max();
        return {bytes(std::clamp<s64_t>(finiteEndpoint(argc.lower(), 0), 0, maxArgc)),
                bytes(std::clamp<s64_t>(finiteEndpoint(argc.upper(), maxArgc), 0, maxArgc))};
    }
    if (base->isConstantByteSize())
    {
        const u32_t size = base->getByteSizeOfObj();
        return {size, size};
    }

    u64_t lower = address->getArrSize().empty() ? 0 : 1;
    u64_t upper = 1;
    const auto multiply = [](u64_t product, u64_t factor)
    {
        return factor != 0 && product > Options::MaxFieldLimit() / factor
               ? Options::MaxFieldLimit() : product * factor;
    };
    for (const SVFVar* value : address->getArrSize())
    {
        const SVF::Interval size = getInterval(value, node);
        const u64_t lb = size.isBottom() ? 0 : static_cast<u64_t>(std::clamp<s64_t>(
                finiteEndpoint(size.lower(), 0), 0, Options::MaxFieldLimit()));
        const u64_t ub = size.isBottom() ? Options::MaxFieldLimit() :
                         static_cast<u64_t>(std::clamp<s64_t>(
                                                finiteEndpoint(size.upper(), Options::MaxFieldLimit()),
                                                0, Options::MaxFieldLimit()));
        lower = multiply(lower, lb);
        upper = multiply(upper, ub);
    }
    return {static_cast<u32_t>(std::min(lower, upper)), static_cast<u32_t>(upper)};
}

SVF::Interval AbstractInterpretation::unknownInterval(const SVFVar* var) const
{
    // The upstream Box interpreter uses mathematical intervals for unknown
    // numerical inputs. Machine-range guards belong to relational execution.
    return SVF::Interval::top();
}

bool AbstractInterpretation::hostedArgvIndexBelowArgc(
        const GepStmt* gep, const AddrStmt* address, const ICFGNode* node, bool strict, u32_t firstSlot)
{
    const auto& path = gep->getAccessPath();
    const auto& indices = gep->getOffsetVarAndGepTypePairVec();
    if (indices.size() != 1 || !indices.front().first ||
            !SVFUtil::isa<SVFPointerType>(indices.front().second) ||
            !path.gepSrcPointeeType()->isPointerTy() || path.getIndexBitWidth() < 32 ||
            path.gepSrcPointeeType()->getByteSize() != address->getLHSVar()->getType()->getByteSize())
        return false;

    const auto* index = indices.front().first;
    const auto* argc = address->getArrSize().front();
    const auto* copy = index->getInEdges().size() == 1 ?
                       SVFUtil::dyn_cast<CopyStmt>(*index->getInEdges().begin()) : nullptr;
    if (copy && copy->getCopyKind() == CopyStmt::SEXT)
        index = SVFUtil::cast<ValVar>(copy->getRHSVar());
    const Interval count = getInterval(argc, node);
    if (index == argc)
        return !strict && (firstSlot == 0 || (!count.isBottom() && count.lower().isFinite() &&
                                             count.lower().value() >= Rational(firstSlot)));

    const auto constant = path.constantIndex(indices.front().first);
    const auto* integer = SVFUtil::dyn_cast<SVFIntegerType>(index->getType());
    if (!constant && !integer)
        return false;
    Interval slot = constant ? finiteInterval(*constant, *constant) : getInterval(index, node);
    if (!constant && integer->getBitWidth() <= path.getIndexBitWidth())
        slot.meetWith(integerRange(integer->getBitWidth(), true));
    else if (!constant)
        slot = wrapIntegerInterval(slot, path.getIndexBitWidth(), true);
    if (!strict && firstSlot <= 1 && RelationalOptions::GetoptBounds() &&
            node->getFun() == address->getICFGNode()->getFun() && index->getInEdges().size() == 1)
        if (const auto* load = SVFUtil::dyn_cast<LoadStmt>(*index->getInEdges().begin());
                load && load->isGetoptOptind())
            return true;
    if (slot.isBottom() || count.isBottom() || !slot.lower().isFinite() ||
            slot.lower().value() < Rational(firstSlot) || !slot.upper().isFinite())
        return false;
    const auto lower = count.lower().isFinite() ?
                       std::max(count.lower().value(), Rational(0)) : Rational(0);
    return strict ? slot.upper().value() < lower : slot.upper().value() <= lower;
}

const SVF::AbstractDomain& AbstractInterpretation::
getAbstractState(const ICFGNode* node) const
{
    return state(node);
}

bool AbstractInterpretation::hasAbsState(const ICFGNode* node) const
{
    return abstractTrace_.count(node) != 0;
}

SVF::Location AbstractInterpretation::locationOf(const ObjVar* object) const
{
    if (!object)
        return SVF::Location::null();
    adapter_.registerObject(*object);
    return adapter_.location(*object);
}

const ObjVar* AbstractInterpretation::objectAt(SVF::Location location) const
{
    return location.isNull() ? nullptr : &adapter_.object(location);
}

AbstractInterpretation::State AbstractInterpretation::topState()
const
{
    return State(makeNumericalDomain(false), adapter_.memoryLayout(), true, addressStorage_);
}

AbstractInterpretation::State AbstractInterpretation::
bottomState() const
{
    return State(makeNumericalDomain(true), adapter_.memoryLayout(), true, addressStorage_);
}

std::unique_ptr<SVF::NumericalDomain>
AbstractInterpretation::makeNumericalDomain(bool bottom) const
{
    BoxSemanticConfig config;
    config.storage = boxStorage_;
    return std::make_unique<SVF::BoxDomain>(bottom ? SVF::BoxDomain::bottom(config)
                                            : SVF::BoxDomain::top(config));
}

AbstractInterpretation::State& AbstractInterpretation::
ensureState(const ICFGNode* node)
{

    auto iterator = abstractTrace_.find(node);
    if (iterator == abstractTrace_.end())
        iterator = abstractTrace_.emplace(node, topState()).first;
    return iterator->second;
}

const AbstractInterpretation::State& AbstractInterpretation::
state(const ICFGNode* node) const
{

    const auto iterator = abstractTrace_.find(node);
    if (iterator == abstractTrace_.end())
    {
        assert(false && "no dense abstract state for ICFG node");
        std::abort();
    }
    return iterator->second;
}

void AbstractInterpretation::resetAbstractState(const ICFGNode* node)
{
    abstractTrace_.insert_or_assign(node, topState());
    definedValues_[node].clear();
}

void AbstractInterpretation::copyAbstractState(const ICFGNode* source,
        const ICFGNode* destination)
{
    abstractTrace_.insert_or_assign(destination, state(source));
    definedValues_[destination] = definedValues_[source];
}

std::unique_ptr<SVF::AbstractDomain> AbstractInterpretation::
cloneAbstractState(const ICFGNode* node) const
{
    return state(node).clone();
}

bool AbstractInterpretation::equivalentValues(const State& left, const State& right) const
{
    return left.hasSameValues(right);
}

void AbstractInterpretation::assignInterval(State& denseState,
        SVF::Variable variable,
        const SVF::Interval& interval)
{
    denseState.setInterval(variable, interval);
}

void AbstractInterpretation::constrainInterval(
    State& denseState, SVF::Variable variable,
    const SVF::Interval& interval) const
{
    if (interval.isBottom())
        return;

    // Constraints refine an initialized observation. Keep Top observations
    // defined even when they need no Box payload slot.
    if (denseState.interval(variable).isBottom())
        denseState.setInterval(variable, SVF::Interval::top());

    SVF::LinearConstraintSet constraints;
    SVF::LinearExpression expression(variable);
    if (interval.lower().isFinite())
    {
        constraints.emplace_back(
            expression - SVF::LinearExpression(interval.lower().value()),
            interval.lower().isStrict() ? SVF::ConstraintKind::GreaterThan
            : SVF::ConstraintKind::GreaterEqual);
    }
    if (interval.upper().isFinite())
    {
        constraints.emplace_back(
            expression - SVF::LinearExpression(interval.upper().value()),
            interval.upper().isStrict() ? SVF::ConstraintKind::LessThan
            : SVF::ConstraintKind::LessEqual);
    }
    denseState.numerical().assumeAll(constraints);
}

void AbstractInterpretation::assignValue(State& denseState,
        SVF::Variable variable,
        const SVF::Interval& interval,
        const SVF::AddressSet& addresses)
{
    // SVF's synthetic extractvalue/extractelement edges can give even an
    // integer-typed SSA value an address facet. Preserve both facets through
    // assignment and a later store, just as for pointer-typed unknown values.
    assignInterval(denseState, variable, interval);
    denseState.setAddressSet(variable, addresses);
}

void AbstractInterpretation::assignMemoryValue(
    State& denseState, SVF::Variable content,
    const SVF::Interval& interval, const SVF::AddressSet& addresses)
{
    assignInterval(denseState, content, interval);
    denseState.setAddressSet(content, addresses);
}

SVF::Variable AbstractInterpretation::memoryVariable(
    const ObjVar& object, const State& denseState) const
{
    // Original's getIDFromAddr redirects freed-object accesses to its
    // BlackHole memory cell. This is an interpreter policy, not Address Top.
    if (denseState.lifetimes().mayBeFreed(adapter_.location(object)))
        return adapter_.contentVariable(*SVFUtil::cast<ObjVar>(
                                            svfir->getGNode(svfir->getBlackHoleNode())));
    return adapter_.contentVariable(object);
}

void AbstractInterpretation::forgetValue(State& denseState,
        SVF::Variable variable) const
{
    denseState.resetValue(variable);
}

SVF::Interval AbstractInterpretation::getInterval(const ValVar* var,
        const ICFGNode* node)
{
    const SVF::Interval result = getDefinedInterval(var, node);
    // Upstream reads the stored interval even when an uninitialized
    // alternative is present; initialization remains a separate detector fact.
    return result;
}

SVF::Interval AbstractInterpretation::getDefinedInterval(const ValVar* var,
        const ICFGNode* node)
{
    SVF::Interval constant;
    if (constantInterval(var, constant))
        return constant;
    // PAG also uses its canonical unknown pointer as the numeric source of
    // nondeterministic external-input stores (STORE_TOP annotations).
    if (var->getId() == svfir->getBlkPtr() ||
            SVFUtil::isa<BlackHoleValVar>(var))
        return SVF::Interval::top();
    if (!adapter_.contains(*var))
        return SVF::Interval::top();

    State& denseState = ensureState(node);
    const SVF::Variable variable = adapter_.variable(*var);
    if (!denseState.hasValue(variable) && !definedValues_[node].test(var->getId()))
    {
        assignValue(denseState, variable,
                    var->isPointer() ? SVF::Interval::bottom() : SVF::Interval::top(),
                    var->isPointer() ? blackHoleAddressSet() : SVF::AddressSet::bottom());
        definedValues_[node].set(var->getId());
    }
    // Global initializers can refer to a function/global before its AddrStmt.
    // This is an unresolved symbolic value, not an uninitialized memory load.
    if ((SVFUtil::isa<FunValVar>(var) || SVFUtil::isa<GlobalValVar>(var)) &&
            !denseState.hasValue(variable))
        return SVF::Interval::top();
    return denseState.interval(variable);
}

SVF::Interval AbstractInterpretation::getInterval(const ObjVar* var,
        const ICFGNode* node)
{
    const State& denseState = ensureState(node);
    const SVF::Variable content = memoryVariable(*var, denseState);
    return denseState.interval(content);
}

SVF::Interval AbstractInterpretation::getInterval(const SVFVar* var,
        const ICFGNode* node)
{
    if (const auto* object = SVFUtil::dyn_cast<ObjVar>(var))
        return getInterval(object, node);
    if (const auto* value = SVFUtil::dyn_cast<ValVar>(var))
        return getInterval(value, node);
    assert(false && "unsupported SVF variable kind");
    std::abort();
}

SVF::AddressSet AbstractInterpretation::getAddressSet(const ValVar* var,
        const ICFGNode* node)
{
    if (var->getId() == PAGBase::NullPtr ||
            SVFUtil::isa<ConstNullPtrValVar>(var))
        return SVF::AddressSet::singleton(SVF::Location::null());
    if (var->getId() == svfir->getBlkPtr() ||
            SVFUtil::isa<BlackHoleValVar>(var))
        return blackHoleAddressSet();
    if (!adapter_.contains(*var))
        return SVF::AddressSet::bottom();
    State& denseState = ensureState(node);
    const SVF::Variable variable = adapter_.variable(*var);
    if (!denseState.hasValue(variable) && !definedValues_[node].test(var->getId()))
    {
        assignValue(denseState, variable,
                    var->isPointer() ? SVF::Interval::bottom() : SVF::Interval::top(),
                    var->isPointer() ? blackHoleAddressSet() : SVF::AddressSet::bottom());
        definedValues_[node].set(var->getId());
    }
    return denseState.addressSet(variable);
}

SVF::AddressSet AbstractInterpretation::getAddressSet(const ObjVar* var,
        const ICFGNode* node)
{
    const State& denseState = ensureState(node);
    const SVF::Variable content = memoryVariable(*var, denseState);
    SVF::AddressSet contents = denseState.addressSet(content);
    // A sparse route can start at a later write, and subobjects may use
    // separate cells. The vector summary still includes its startup values.
    if (hostedArgvAllocation(var))
        contents.joinWith(hostedArgvStartupContents());
    return contents;
}

SVF::AddressSet AbstractInterpretation::getAddressSet(const SVFVar* var,
        const ICFGNode* node)
{
    if (const auto* object = SVFUtil::dyn_cast<ObjVar>(var))
        return getAddressSet(object, node);
    if (const auto* value = SVFUtil::dyn_cast<ValVar>(var))
        return getAddressSet(value, node);
    assert(false && "unsupported SVF variable kind");
    std::abort();
}

bool AbstractInterpretation::hasAbsValue(const ValVar* var,
        const ICFGNode* node) const
{
    if (SVFUtil::isa<ConstIntValVar>(var) ||
            SVFUtil::isa<ConstFPValVar>(var))
        return true;
    const auto found = abstractTrace_.find(node);
    const auto defined = definedValues_.find(node);
    return found != abstractTrace_.end() && adapter_.contains(*var) &&
           (found->second.hasValue(adapter_.variable(*var)) ||
            (defined != definedValues_.end() && defined->second.test(var->getId())));
}

bool AbstractInterpretation::hasAbsValue(const ObjVar* var,
        const ICFGNode* node) const
{
    const auto stateIterator = abstractTrace_.find(node);
    if (stateIterator == abstractTrace_.end())
        return false;
    // Defined Top is a real incoming definition even without a payload slot.
    // Inspect both guards because aggregate cells can carry either facet.
    const SVF::Variable content = adapter_.contentVariable(*var);
    return stateIterator->second.hasValue(content);
}

bool AbstractInterpretation::hasAbsValue(const SVFVar* var,
        const ICFGNode* node) const
{
    if (const auto* object = SVFUtil::dyn_cast<ObjVar>(var))
        return hasAbsValue(object, node);
    if (const auto* value = SVFUtil::dyn_cast<ValVar>(var))
        return hasAbsValue(value, node);
    return false;
}

bool AbstractInterpretation::numericalValueMayBeUninitialized(
    const ValVar* var, const ICFGNode* node) const
{
    if (!var || !adapter_.contains(*var))
        return true;
    const auto stateIterator = abstractTrace_.find(node);
    return stateIterator == abstractTrace_.end() ||
           stateIterator->second.numericalMayBeUninitialized(
               adapter_.variable(*var));
}

void AbstractInterpretation::updateValue(const ValVar* var,
        const SVF::Interval& interval,
        const SVF::AddressSet& addresses,
        const ICFGNode* node)
{
    definedValues_[node].set(var->getId());
    if (adapter_.contains(*var))
        assignValue(ensureState(node), adapter_.variable(*var), interval,
                    addresses);
}

void AbstractInterpretation::addUninitializedNumericalAlternative(
    const ValVar* var, const ICFGNode* node)
{
    if (var && adapter_.contains(*var))
        ensureState(node).addUninitializedNumericalAlternative(
            adapter_.variable(*var));
}

void AbstractInterpretation::updateValue(const ObjVar* var,
        const SVF::Interval& interval,
        const SVF::AddressSet& addresses,
        const ICFGNode* node)
{
    State& denseState = ensureState(node);
    assignMemoryValue(denseState, memoryVariable(*var, denseState), interval,
                      addresses);
}

SVF::Interval AbstractInterpretation::getMemoryInterval(
    SVF::Location location, const ICFGNode* node)
{
    if (location.isNull())
        return SVF::Interval::bottom();
    return getInterval(&adapter_.object(location), node);
}

const AddrStmt* AbstractInterpretation::hostedArgvAllocation(const ObjVar* object) const
{
    if (!RelationalOptions::HostedArgv() || !object)
        return nullptr;
    const auto* base = svfir->getBaseObject(object->getId());
    if (!base || !base->getICFGNode())
        return nullptr;
    for (const auto* stmt : base->getICFGNode()->getSVFStmts())
        if (const auto* address = SVFUtil::dyn_cast<AddrStmt>(stmt);
                address && address->isHostedArgv() && address->getRHSVar() == base)
            return address;
    return nullptr;
}

const SVF::AddressSet& AbstractInterpretation::hostedArgvStrings() const
{
    if (!hostedArgumentStrings)
    {
        SVF::AddressSet strings = SVF::AddressSet::bottom();
        for (const auto* stmt : icfg->getGlobalICFGNode()->getSVFStmts())
            if (const auto* address = SVFUtil::dyn_cast<AddrStmt>(stmt))
            {
                const auto* storage = address->getRHSVar();
                if (storage->getName() == "__svf_hosted_arg_a" ||
                        storage->getName() == "__svf_hosted_arg_b")
                    strings.insert(locationOf(storage));
            }
        hostedArgumentStrings = strings.size() == 2 ? strings : SVF::AddressSet::top();
    }
    return *hostedArgumentStrings;
}

SVF::AddressSet AbstractInterpretation::hostedArgvStartupContents() const
{
    SVF::AddressSet contents = hostedArgvStrings();
    contents.insert(SVF::Location::null());
    return contents;
}

SVF::AddressSet AbstractInterpretation::getMemoryAddressSet(
    SVF::Location location, const ICFGNode* node)
{
    if (location.isNull())
        return SVF::AddressSet::bottom();
    return getAddressSet(&adapter_.object(location), node);
}

bool AbstractInterpretation::hasMemoryValue(SVF::Location location,
        const ICFGNode* node) const
{
    return !location.isNull() && hasAbsValue(&adapter_.object(location), node);
}

void AbstractInterpretation::updateMemoryValue(
    SVF::Location location, const SVF::Interval& interval,
    const SVF::AddressSet& addresses, const ICFGNode* node)
{
    if (!location.isNull())
        updateValue(&adapter_.object(location), interval, addresses, node);
}

void AbstractInterpretation::markFreedMemory(SVF::Location location,
        const ICFGNode* node)
{
    if (!location.isNull())
        ensureState(node).lifetimes().release(location);
}

bool AbstractInterpretation::isFreedMemory(SVF::Location location,
        const ICFGNode* node) const
{
    if (abstractTrace_.count(node) == 0 || location.isNull())
        return false;
    return state(node).lifetimes().mayBeFreed(location);
}

void AbstractInterpretation::updateValue(const SVFVar* var,
        const SVF::Interval& interval,
        const SVF::AddressSet& addresses,
        const ICFGNode* node)
{
    if (const auto* object = SVFUtil::dyn_cast<ObjVar>(var))
        updateValue(object, interval, addresses, node);
    else if (const auto* scalar = SVFUtil::dyn_cast<ValVar>(var))
        updateValue(scalar, interval, addresses, node);
    else
    {
        assert(false && "unsupported SVF variable kind");
        std::abort();
    }
}

void AbstractInterpretation::loadValue(const ValVar* pointer, const SVFType* accessType,
                                       SVF::Interval& interval,
                                       SVF::AddressSet& addresses,
                                       bool& numericalMayBeUninitialized,
                                       const ICFGNode* node)
{
    numericalMayBeUninitialized = false;
    auto joinCell = [&](const ObjVar* object, const Interval& contents, const AddressSet& storedAddresses)
    {
        // A new view changes the range of initialized bits. It does not
        // supply an initialized value for a cell with neither value facet.
        if (contents.isBottom() && storedAddresses.isBottom())
            return;
        const SVFType* cellType = object ? SVFIRAdapter::memoryCellType(*object) : nullptr;
        if (SVFIRAdapter::isCompatibleMemoryAccess(accessType, cellType))
        {
            interval.joinWith(contents);
            addresses.joinWith(storedAddresses);
            return;
        }

        const auto* access = accessType ? SVFUtil::dyn_cast<SVFIntegerType>(accessType) : nullptr;
        const auto* cell = cellType ? SVFUtil::dyn_cast<SVFIntegerType>(cellType) : nullptr;
        addresses.joinWith(accessType && accessType->isPointerTy() ? AddressSet::top() : storedAddresses);
        if (!access || !access->getBitWidth())
        {
            interval.joinWith(Interval::top());
            return;
        }

        const unsigned width = access->getBitWidth();
        const unsigned cellWidth = cell ? cell->getBitWidth() : 0;
        // Only a direct address guarantees that this access starts at the
        // cell's first byte. A summarized offset cannot supply low bits.
        if (svfir->hasLittleEndianLayout() && SVFIRAdapter::directlyAddresses(*pointer, *object) &&
                width < cellWidth && width % 8 == 0 && cellWidth % 8 == 0 &&
                !contents.isBottom() && contents.isSubsetOf(integerRange(cellWidth, true)))
            interval.joinWith(wrapIntegerInterval(contents, width, true));
        else
            interval.joinWith(integerRange(width, width != 1));
    };
    if (!adapter_.contains(*pointer))
    {
        interval = SVF::Interval::bottom();
        addresses = SVF::AddressSet::bottom();
        const SVF::AddressSet pointees = getAddressSet(pointer, node);
        if (pointees.hasUnknownObject())
        {

            interval = SVF::Interval::top();
            addresses = SVF::AddressSet::top();
            return;
        }
        for (SVF::Location location : pointees)
        {
            joinCell(objectAt(location), getMemoryInterval(location, node),
                     getMemoryAddressSet(location, node));
        }
        return;
    }
    State& denseState = ensureState(node);
    const SVF::AddressSet pointees = getAddressSet(pointer, node);
    if (pointees.hasUnknownObject())
    {

        interval = SVF::Interval::top();
        addresses = SVF::AddressSet::top();
        return;
    }

    interval = SVF::Interval::bottom();
    addresses = SVF::AddressSet::bottom();
    for (SVF::Location location : pointees.locations())
    {
        const ObjVar* object = objectAt(location);
        if (!object || svfir->isNullOrBlkObj(object->getId()))
            continue;
        // A sparse route need not include the allocation's memory cell.
        if (hostedArgvAllocation(object))
            addresses.joinWith(hostedArgvStartupContents());
        if (denseState.memoryLayout().contains(location))
        {
            const SVF::Variable content = memoryVariable(*object, denseState);
            numericalMayBeUninitialized |=
                denseState.numericalMayBeUninitialized(content);
            joinCell(object, denseState.interval(content), denseState.addressSet(content));
        }
    }
}

bool AbstractInterpretation::canStrongStore(
    const SVF::AddressSet& pointees, const ObjVar& object, const State& state)
{
    const BaseObjVar* base = svfir->getBaseObject(object.getId());
    {
        const NodeID id = object.getId();
        const auto* pta = preAnalysis->getPointerAnalysis();
        return pointees.isSingleton() && base && !svfir->isNullOrBlkObj(id) &&
               !pta->isHeapMemObj(id) && !base->isFieldInsensitive() &&
               !hostedArgvAllocation(base) &&
               !pta->isLocalVarInRecursiveFun(id) &&
               (!pta->isArrayMemObj(id) || svfir->isGepObjVar(id)) &&
               base->getType()->getTypeInfo()->getNumOfFlattenElements() <=
               base->getMaxFieldOffsetLimit() &&
               !state.lifetimes().mayBeFreed(adapter_.location(object));
    }

}

NodeBS AbstractInterpretation::overlappingStoreCells(
    const SVFType* access, const ObjVar& object) const
{
    const SVFType* cell = SVFIRAdapter::memoryCellType(object);
    if (!access || (access->getByteSize() && cell && !cell->isArrayTy() &&
                    !cell->isStructTy() && access->getByteSize() <= cell->getByteSize()))
        return {};
    // There is no byte-span index for these field IDs. Include the whole base
    // when the starting cell cannot contain the write.
    const BaseObjVar* base = svfir->getBaseObject(object.getId());
    NodeBS fields = svfir->getAllFieldsObjVars(base);
    fields.set(base->getId());
    fields.set(object.getId());
    return fields;
}

void AbstractInterpretation::weakenMemoryCell(
    const ObjVar& object, const AddressSet& writtenAddresses, const ICFGNode* node)
{
    auto& state = ensureState(node);
    if (!state.memoryLayout().contains(adapter_.location(object)))
        return;
    const Variable content = memoryVariable(object, state);
    const SVFType* type = SVFIRAdapter::memoryCellType(object);
    const auto* cell = type ? SVFUtil::dyn_cast<SVFIntegerType>(type) : nullptr;
    const unsigned width = cell ? cell->getBitWidth() : 0;
    const bool mayBeUninitialized = state.numericalMayBeUninitialized(content);
    AddressSet addresses = state.addressSet(content);
    addresses.joinWith(writtenAddresses);
    if (type && type->isPointerTy())
        addresses = AddressSet::top();
    assignMemoryValue(state, content, width ? integerRange(width, width != 1) : Interval::top(), addresses);
    if (mayBeUninitialized)
        state.addUninitializedNumericalAlternative(content);
    recordMemoryDefinition(object, node);
}

void AbstractInterpretation::weakenByteCopyDestination(const ValVar* pointer, const ICFGNode* node)
{
    const AddressSet targets = getAddressSet(pointer, node);
    NodeBS destinations;
    if (targets.hasUnknownObject())
    {
        // Points-to analysis can still name candidate bases when Box lost an
        // address facet. If it also has an unknown target, weaken all cells.
        const auto& points = preAnalysis->getPointerAnalysis()->getPts(pointer->getId());
        if (points.empty() || preAnalysis->getPointerAnalysis()->containBlackHoleNode(points))
        {
            if (std::getenv("AE_BOX_WIDTH_CENSUS"))
                SVFUtil::errs() << "AE_BOX_WIDTH_UNRESOLVED copy " << node->getId() << '\n';
            for (const auto& [location, content] : ensureState(node).memoryLayout().cells())
                if (const auto* object = objectAt(location))
                    if (!svfir->isNullOrBlkObj(object->getId()))
                        destinations.set(object->getId());
        }
        else
            for (NodeID id : points)
                if (!svfir->isNullOrBlkObj(id))
                    destinations.set(id);
    }
    else
        for (Location location : targets)
            if (const auto* object = location.isNull() ? nullptr : objectAt(location))
                if (!svfir->isNullOrBlkObj(object->getId()))
                    destinations.set(object->getId());

    NodeBS cells;
    for (NodeID id : destinations)
    {
        const BaseObjVar* base = svfir->getBaseObject(id);
        cells |= svfir->getAllFieldsObjVars(base);
        cells.set(base->getId());
        cells.set(id);
    }
    for (NodeID id : cells)
        if (const auto* object = svfir->getObjVar(id))
            weakenMemoryCell(*object, AddressSet::bottom(), node);
}

void AbstractInterpretation::storeValue(const ValVar* pointer,
                                        const SVF::Interval& interval,
                                        const SVF::AddressSet& addresses,
                                        const ICFGNode* node, const SVFType* accessType)
{
    State& denseState = ensureState(node);
    const SVF::AddressSet pointees = getAddressSet(pointer, node);
    NodeBS weakened;
    auto write = [&](SVF::Location location)
    {
        if (!denseState.memoryLayout().contains(location))
            return;
        const ObjVar* object = objectAt(location);
        if (!object || svfir->isNullOrBlkObj(object->getId()))
            return;
        const SVF::Variable content = memoryVariable(*object, denseState);
        const NodeBS overlapping = overlappingStoreCells(accessType, *object);
        if (!overlapping.empty())
        {
            for (NodeID id : overlapping)
                if (weakened.test_and_set(id))
                    if (const auto* affected = svfir->getObjVar(id))
                        weakenMemoryCell(*affected, addresses, node);
            return;
        }
        const SVFType* cellType = SVFIRAdapter::memoryCellType(*object);
        if (accessType && !SVFIRAdapter::isCompatibleMemoryAccess(accessType, cellType))
        {
            weakenMemoryCell(*object, addresses, node);
            return;
        }
        if (canStrongStore(pointees, *object, denseState))
        {
            assignMemoryValue(denseState, content, interval, addresses);
            return;
        }
        // This cell may not be written (or may summarize several concrete
        // cells). Retain the unchanged alternative, including initialization
        // and address facets. Sequential weak writes overapproximate the
        // choice of one target; they do not assert that all targets changed.
        {
            State written = topState();
            assignMemoryValue(written, content, interval, addresses);
            denseState.joinValueFrom(content, written, content);
        }
    };

    if (pointees.hasUnknownObject())
    {
        if (std::getenv("AE_BOX_WIDTH_CENSUS"))
        {
            auto* pta = preAnalysis->getPointerAnalysis();
            const auto& points = pta->getPts(pointer->getId());
            if (points.empty() || pta->containBlackHoleNode(points))
                SVFUtil::errs() << "AE_BOX_WIDTH_UNRESOLVED store " << node->getId() << '\n';
        }
        for (const auto& [location, content] :
                denseState.memoryLayout().cells())
        {

            (void)content;
            write(location);
        }
    }
    else
    {
        for (SVF::Location location : pointees.locations())
            write(location);
    }
}

void AbstractInterpretation::assumeBranch(const IntraCFGEdge* edge,
        State& denseState)
{
    if (!isBranchEdgeFeasibleAt(edge, edge->getSrcNode()))
        denseState = bottomState();
}

bool AbstractInterpretation::isBranchEdgeFeasibleAt(
    const IntraCFGEdge* edge, const ICFGNode* predecessor)
{
    const SVFVar* condition = edge->getCondition();
    assert(condition && "branch condition is missing");
    if (condition->getInEdges().empty())
    {
        const auto* branch =
            SVFUtil::cast<BranchStmt>(edge->getSrcNode()->getSVFStmts().back());
        if (branch->getNumSuccessors() == 2 &&
                branch->getSuccessorCondValue(0) == 1 &&
                branch->getSuccessorCondValue(1) == 0)
        {
            Interval value = getInterval(condition, predecessor);
            value.meetWith(
                Interval::singleton(Rational(edge->getSuccessorCondValue())));
            return !value.isBottom();
        }
        return isSwitchBranchEdgeFeasible(edge,
                                          getInterval(condition, predecessor));
    }
    if (!SVFUtil::isa<CmpStmt>(*condition->getInEdges().begin()))
        return isSwitchBranchEdgeFeasible(edge, getInterval(condition, predecessor));
    SVF::Interval result = getInterval(condition, predecessor);
    result.meetWith(SVF::Interval::singleton(
                        SVF::Rational(edge->getSuccessorCondValue())));
    return !result.isBottom();
}

} // namespace SVF
