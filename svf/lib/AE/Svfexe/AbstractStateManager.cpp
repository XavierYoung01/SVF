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
#include "Util/ExtAPI.h"

#include <cassert>
#include <algorithm>
#include <cstdlib>
#include <iostream>
#include <map>
#include <set>
#include <vector>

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

// Diagnostic (Room #4767/#4770): AE_GEP_ORIGIN=1 attributes each field object created during the analysis
// to the GEP whose element index created it, with the index interval and how it was mapped.
enum GepFlag : unsigned { GepBottom = 1, GepUnbounded = 2, GepClamped = 4, GepDisjoint = 8, GepNegative = 16 };
const char* gepClass(unsigned flags)
{
    return flags & GepDisjoint ? "disjoint->Top" : flags & GepClamped ? "clamped-to-array" :
           flags & GepUnbounded ? "unbounded" : flags & GepNegative ? "negative" :
           flags & GepBottom ? "bottom->0" : "finite";
}
struct GepOrigin
{
    struct Site
    {
        std::string fun, loc, offset, index;
        unsigned flags = 0;
        unsigned long long created = 0, best = 0;
        std::map<NodeID, unsigned long long> bases;
    };
    std::map<const void*, Site> sites;
    std::map<NodeID, std::string> names;
    std::map<NodeID, std::map<std::string, unsigned long long>> byClass;
    std::map<NodeID, unsigned long long> created;
    unsigned flags = 0;
    std::string index;
    const GepStmt* current = nullptr;
    ~GepOrigin()
    {
        std::map<std::string, unsigned long long> total;
        for (const auto& [b, m] : byClass)
            for (const auto& [c, n] : m)
                total[c] += n;
        for (const auto& [c, n] : total)
            fprintf(stderr, "AE_GEP_ORIGIN_CLASS %s %llu\n", c.c_str(), n);
        std::vector<std::pair<unsigned long long, NodeID>> order;
        for (const auto& [b, n] : created)
            order.push_back({n, b});
        std::sort(order.rbegin(), order.rend());
        for (std::size_t i = 0; i < order.size() && i < 80; ++i)
        {
            const NodeID b = order[i].second;
            std::string cls;
            for (const auto& [c, n] : byClass[b])
                cls += " " + c + "=" + std::to_string(n);
            fprintf(stderr, "AE_GEP_ORIGIN_BASE %u %s created=%llu%s\n", b, names[b].c_str(), order[i].first, cls.c_str());
            std::vector<std::pair<unsigned long long, const Site*>> s;
            for (const auto& [k, site] : sites)
                if (site.bases.count(b))
                    s.push_back({site.bases.at(b), &site});
            std::sort(s.begin(), s.end(), [](const auto& x, const auto& y) { return x.first > y.first; });
            for (std::size_t j = 0; j < s.size() && j < 4; ++j)
                fprintf(stderr, "AE_GEP_ORIGIN_SITE base=%u fields=%llu class=%s index=%s offset=%s fun=%s %s\n", b, s[j].first,
                        (s[j].second->offset == "loop-address-growth" || s[j].second->offset == "string-model" ? s[j].second->offset.c_str() : gepClass(s[j].second->flags)), s[j].second->index.c_str(), s[j].second->offset.c_str(),
                        s[j].second->fun.c_str(), s[j].second->loc.c_str());
        }
    }
};
GepOrigin& gepOrigin()
{
    static GepOrigin origin;
    return origin;
}
const bool gepOriginOn = std::getenv("AE_GEP_ORIGIN") != nullptr;

} // namespace

/// Diagnostic (Room #4776): AE_UNKNOWN_CAP=N folds every field offset >= N of an object without a constant byte
/// size into one summary cell at offset N. The summary takes only weak updates (canStrongStore, string copy).
long aeUnknownCap()
{
    static const long cap = std::getenv("AE_UNKNOWN_CAP") ? std::atol(std::getenv("AE_UNKNOWN_CAP")) : -1;
    return cap;
}
/// Static per-base criterion (Reviewer #4780): no constant byte size and no all-constant size operand.
std::set<NodeID>& aeUnknownCapBases()
{
    static std::set<NodeID> bases;
    return bases;
}
void aeUnknownCapInit(PAG* pag)
{
    static bool done = false;
    if (done || aeUnknownCap() < 0)
        return;
    done = true;
    for (const SVFStmt* statement : pag->getSVFStmtSet(SVFStmt::Addr))
    {
        const auto* address = SVFUtil::cast<AddrStmt>(statement);
        const BaseObjVar* base = pag->getBaseObject(address->getRHSVarID());
        if (!base || base->isConstantByteSize() || pag->isNullOrBlkObj(base->getId()))
            continue;
        bool constantOperand = !address->getArrSize().empty();
        for (const SVFVar* size : address->getArrSize())
            constantOperand = constantOperand && SVFUtil::isa<ConstIntValVar>(size);
        if (constantOperand)
            continue;
        aeUnknownCapBases().insert(base->getId());
    }
    // S_b exists from the start, so walk markers (memset/calloc) cover it.
    for (NodeID id : aeUnknownCapBases())
        pag->getGepObjVar(id, aeUnknownCap());
    fprintf(stderr, "AE_UNKNOWN_CAP N=%ld bases=%zu\n", aeUnknownCap(), aeUnknownCapBases().size());
}
bool aeUnknownCapped(const BaseObjVar* base)
{
    return aeUnknownCap() >= 0 && base && aeUnknownCapBases().count(base->getId());
}
bool aeUnknownCapSummary(const ObjVar* object)
{
    const auto* gep = object ? SVFUtil::dyn_cast<GepObjVar>(object) : nullptr;
    return gep && gep->getConstantFieldIdx() == aeUnknownCap() &&
           aeUnknownCapped(PAG::getPAG()->getBaseObject(object->getId()));
}
/// The field object for offset `index` from `object`, folded when capped.
NodeID aeCappedGepObjVar(PAG* pag, const ObjVar* object, APOffset index)
{
    const BaseObjVar* root = pag->getBaseObject(object->getId());
    if (aeUnknownCapped(root))
    {
        const auto* gep = SVFUtil::dyn_cast<GepObjVar>(object);
        const APOffset total = (gep ? gep->getConstantFieldIdx() : 0) + index;
        if (total >= aeUnknownCap())
            return pag->getGepObjVar(root->getId(), aeUnknownCap());
    }
    return pag->getGepObjVar(object->getId(), index);
}

/// AE_GEP_ORIGIN for creators outside getGepObjAddrs (loop address growth, string models).
bool aeGepOriginOn() { return gepOriginOn; }
void aeGepOriginNote(const char* cls, const BaseObjVar* root, const std::string& fun, const std::string& where)
{
    static std::set<std::string> keys;
    GepOrigin& o = gepOrigin();
    const NodeID b = root->getId();
    if (!o.names.count(b))
        o.names[b] = root->getValueName() + "@" +
                     (root->getICFGNode() && root->getICFGNode()->getFun() ? root->getICFGNode()->getFun()->getName() : std::string("glob")) +
                     " " + (root->getICFGNode() ? root->getICFGNode()->getSourceLoc() : std::string());
    o.byClass[b][cls]++;
    o.created[b]++;
    GepOrigin::Site& site = o.sites[&*keys.insert(std::string(cls) + "|" + fun + "|" + where).first];
    if (site.fun.empty())
    {
        site.fun = fun;
        site.loc = where;
        site.offset = cls;
    }
    site.bases[b]++;
    site.created++;
}

namespace
{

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
    // v2.4.2: computeConstantOffset clamps an array index >= n to n - 1 and
    // drops a negative one, which names a wrong element. Such constants take
    // the loop below, which meets the index with [0, n - 1] and returns Top
    // when the two do not overlap.
    const auto inArray = [&]()
    {
        if (!Options::ModelArrays())
            return true;
        for (const auto& [variable, type] : gep->getOffsetVarAndGepTypePairVec())
            if (const auto* array = type ? SVFUtil::dyn_cast<SVFArrayType>(type) : nullptr)
                if (const auto constant = gep->getAccessPath().constantIndex(variable))
                    if (*constant < 0 || static_cast<std::uint64_t>(*constant) >=
                            PAG::getPAG()->getTypeInfo(array)->getFlattenedElemIdxVec().size())
                        return false;
        return true;
    };
    if (gepOriginOn)
    {
        gepOrigin().flags = 0;
        gepOrigin().index.clear();
        gepOrigin().current = gep;
    }
    if (gep->isConstantOffset() && inArray())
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
            if (gepOriginOn)
            {
                gepOrigin().index += (gepOrigin().index.empty() ? "" : "+") + value.toString();
                gepOrigin().flags |= value.isBottom() ? GepBottom :
                                     (!value.lower().isFinite() || !value.upper().isFinite()) ? GepUnbounded : 0;
            }
        }
        if (gepOriginOn && SVFUtil::isa<SVFPointerType>(type) && lower < 0)
            gepOrigin().flags |= GepNegative;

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
            if (gepOriginOn && (lower < 0 || upper >= static_cast<s64_t>(flattened.size())))
                gepOrigin().flags |= GepClamped;
            lower = std::max<s64_t>(lower, 0);
            upper = std::min(upper, static_cast<s64_t>(flattened.size()) - 1);
            if (lower > upper)
            {
                if (gepOriginOn)
                    gepOrigin().flags |= GepDisjoint;
                return SVF::Interval::top();
            }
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
    const bool unclamped = RelationalOptions::UnclampedDetectorOffsets();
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

            if (preserveSignedRange || unclamped)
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
    if (unclamped && !preserveSignedRange && !result.isBottom() && !result.isSingleton() &&
            result.upper().isFinite() && result.upper().value() > Rational(Options::MaxFieldLimit()))
        return Interval(result.lower(), Bound::plusInfinity());
    return result;
}

SVF::AddressSet AbstractInterpretation::getGepObjAddrs(
    const ValVar* pointer, const SVF::Interval& offset, const ICFGNode* node)
{
    const SVF::AddressSet bases = getAddressSet(pointer, node);
    SVF::AddressSet result = SVF::AddressSet::bottom();
    const GepStmt* originSite = gepOriginOn ? gepOrigin().current : nullptr;
    if (gepOriginOn)
        gepOrigin().current = nullptr;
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
            const u32_t before = gepOriginOn ? svfir->getTotalNodeNum() : 0;
            const NodeID field = aeCappedGepObjVar(svfir, base, index);
            if (gepOriginOn && svfir->getTotalNodeNum() != before)
            {
                GepOrigin& o = gepOrigin();
                const BaseObjVar* root = svfir->getBaseObject(base->getId());
                const NodeID b = root ? root->getId() : base->getId();
                if (!o.names.count(b))
                    o.names[b] = (root ? root->getValueName() : std::string("?")) + "@" +
                                 (root && root->getICFGNode() && root->getICFGNode()->getFun() ? root->getICFGNode()->getFun()->getName() : std::string("glob")) + " " + (root && root->getICFGNode() ? root->getICFGNode()->getSourceLoc() : std::string()) + " " + (root ? root->getSourceLoc() : std::string());
                const char* cls = originSite ? gepClass(o.flags) : "non-gep";
                o.byClass[b][cls]++;
                o.created[b]++;
                GepOrigin::Site& site = o.sites[originSite];
                if (site.fun.empty())
                {
                    site.fun = !originSite ? "non-gep" : originSite->getICFGNode()->getFun() ? originSite->getICFGNode()->getFun()->getName() : "glob";
                    site.loc = originSite ? originSite->getICFGNode()->getSourceLoc() : "";
                }
                site.flags |= originSite ? o.flags : 0;
                site.bases[b]++;
                site.created++;
                if (offset.toString() != site.offset && site.offset.size() < 120)
                    site.offset += (site.offset.empty() ? "" : "|") + offset.toString();
                if (originSite && o.index.size() && site.index.find(o.index) == std::string::npos && site.index.size() < 120)
                    site.index += (site.index.empty() ? "" : "|") + o.index;
            }
            result.insert(locationOf(SVFUtil::cast<ObjVar>(svfir->getGNode(field))));
        }
    if (bases.contains(Location::searchInterior()))
        result.insert(Location::searchInterior());
    if (gepOriginOn)
        gepOrigin().current = nullptr;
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

static const Option<bool> AllocationSizeState(
    "ae-allocation-size-state",
    "Carry allocation extents in the current Box state for memory access checks",
    true);

bool AbstractInterpretation::allocationSizeStateEnabled()
{
    return AllocationSizeState();
}

void AbstractInterpretation::recordAllocationSize(const AddrStmt* address)
{
    if (!AllocationSizeState())
        return;
    const auto* base = SVFUtil::dyn_cast<BaseObjVar>(address->getRHSVar());
    if (!base || base->isConstantByteSize() || base->isBlackHoleObj() || base->isFunction())
        return;
    const auto* node = address->getICFGNode();
    const Interval unknown(Bound::finite(Rational(0)), Bound::plusInfinity());
    Interval result = unknown;
    if (address->isHostedArgv())
    {
        const auto bounds = getAllocaInstByteSize(address);
        const auto max = std::numeric_limits<u32_t>::max();
        result = Interval(Bound::finite(Rational(bounds.lowerBound)),
                          bounds.upperBound == max ? Bound::plusInfinity() :
                          Bound::finite(Rational(bounds.upperBound)));
    }
    else if (!address->getArrSize().empty())
    {
        result = Interval::singleton(Rational(1));
        for (const auto* factor : address->getArrSize())
        {
            const auto* type = SVFUtil::dyn_cast<SVFIntegerType>(factor->getType());
            const auto value = getInterval(factor, node);
            const Interval bytes = !type || value.isBottom() ? unknown :
                wrapIntegerInterval(value, type->getBitWidth(), false);
            result = multiply(result, bytes);
        }
    }
    ensureState(node).observeAllocationSize(base->getId(), result);
}

std::optional<AbstractInterpretation::AllocationSizeBounds>
AbstractInterpretation::getAllocationSizeAt(
    const BaseObjVar& base, const ICFGNode* access, const AddrStmt*& allocation)
{
    allocation = nullptr;
    if (base.isConstantByteSize())
    {
        const auto size = base.getByteSizeOfObj();
        return AllocationSizeBounds{size, size};
    }
    if (const auto* origin = base.getICFGNode())
        for (const auto* stmt : origin->getSVFStmts())
            if (const auto* addr = SVFUtil::dyn_cast<AddrStmt>(stmt);
                    addr && (!AllocationSizeState() || addr->getRHSVar() == &base))
                allocation = addr;
    if (!AllocationSizeState())
        return allocation ? std::optional{getAllocaInstByteSize(allocation)} : std::nullopt;
    const auto* size = hasAbsState(access) ? state(access).allocationSize(base.getId()) : nullptr;
    if (!size)
        return std::nullopt;
    const auto clamp = [](const Bound& endpoint)
    {
        constexpr auto max = std::numeric_limits<u32_t>::max();
        if (endpoint.isPlusInfinity() ||
                (endpoint.isFinite() && endpoint.value() >= Rational(max)))
            return max;
        return static_cast<u32_t>(std::max<s64_t>(0, finiteEndpoint(endpoint, 0)));
    };
    auto lower = clamp(size->lower());
    // The legacy offset ablation needs its proof ceiling. Signed
    // detector offsets may use the full dynamic extent.
    if ((!RelationalOptions::UnclampedDetectorOffsets() ||
            RelationalOptions::DynamicExtentCeiling()) &&
            (!allocation || !allocation->isHostedArgv()))
        lower = std::min(lower, Options::MaxFieldLimit());
    return AllocationSizeBounds{lower, clamp(size->upper())};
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

bool AbstractInterpretation::needsWalkValue(const ObjVar& object, const State& state) const
{
    if (!state.hasWalkMarkers())
        return false;
    const auto* base = staticMemoryCell(object).base;
    const auto* marker = state.walkMarker(base->getId());
    if (!marker)
        return false;
    const auto content = memoryVariable(object, state);
    return content.id() == svfir->getBlackHoleNode() ||
           !marker->represented.test(object.getId()) || !state.hasValue(content);
}

void AbstractInterpretation::representWalkValue(const ObjVar& object, State& state) const
{
    if (state.hasWalkMarkers())
        state.representWalkField(staticMemoryCell(object).base->getId(), object.getId());
}

void AbstractInterpretation::materializeWalkValue(const ObjVar& object, State& state) const
{
    static const bool traceWalks = std::getenv("AE_WALK_VALUES") != nullptr;
    if (!needsWalkValue(object, state))
    {
        if (traceWalks)
            if (const auto* field = SVFUtil::dyn_cast<GepObjVar>(&object))
            {
                const auto content = memoryVariable(object, state);
                if (!state.hasValue(content))
                    SVFUtil::errs() << "AE_WALK_VALUE absent base=" << field->getBaseNode()
                                    << " field=" << field->getId()
                                    << " initial=" << state.interval(content).toString()
                                    << " addresses=" << state.addressSet(content).toString() << '\n';
            }
        return;
    }
    const auto* base = staticMemoryCell(object).base;
    const auto effect = state.walkMarker(base->getId())->effect;
    const auto content = memoryVariable(object, state);
    const auto* type = inferredHeapCellType(object);
    if (!type)
        type = boxMemoryCellType(object);
    const auto* integer = type ? SVFUtil::dyn_cast<SVFIntegerType>(type) : nullptr;
    const bool pointer = type && type->isPointerTy();
    const bool exactZeroType = (integer && integer->getBitWidth()) ||
                               (pointer && svfir->hasZeroNullPointerLayout()) ||
                               content.type().kind == NumericKind::IEEEFloat;
    const bool blackHole = content.id() == svfir->getBlackHoleNode();
    const bool weak = (effect & State::WeakenedAlternative) || !exactZeroType || blackHole;
    State incoming = topState();
    if (weak)
    {
        const unsigned width = integer ? integer->getBitWidth() : 0;
        incoming.setInterval(content, width && !blackHole ? integerRange(width, width != 1) : Interval::top());
        if (pointer || blackHole)
            incoming.setAddressSet(content, AddressSet::top());
    }
    else if (pointer)
        incoming.setAddressSet(content, AddressSet::singleton(Location::null()));
    else
        incoming.setInterval(content, Interval::singleton(Rational(0)));
    const bool absent = !state.hasValue(content);
    if (traceWalks)
        SVFUtil::errs() << "AE_WALK_VALUE materialized base=" << base->getId()
                        << " field=" << object.getId()
                        << " before=" << state.interval(content).toString()
                        << " incoming=" << incoming.interval(content).toString()
                        << " addresses=" << incoming.addressSet(content).toString() << '\n';
    if (absent)
        state.assignValueFrom(content, incoming, content);
    else
        state.joinValueFrom(content, incoming, content);
    // Decision B prototype (-ae-absent-top): with lazy markers a NoWalk path that holds the field is already
    // in the payload, and a route source without the field and without a marker is marked by the merge, so NoWalk
    // adds the uninitialized alternative only when the field has no value.
    const bool noWalkUninitialized = (effect & State::NoWalk) && (!RelationalOptions::AbsentTop() || absent);
    if (weak || noWalkUninitialized)
    {
        state.addUninitializedNumericalAlternative(content);
        state.addUninitializedAddressAlternative(content);
    }
    // This projection is local to a read or route source. It did not
    // create a memory definition and cannot suppress the latent effect at
    // another node whose incoming memory route skips this one.
}

void AbstractInterpretation::recordWalk(State& state, const BaseObjVar& base,
        State::WalkEffect effect, const NodeBS& fields, bool replaces) const
{
    if (!RelationalOptions::WalkMarkers())
        return;
    NodeBS represented;
    for (NodeID id : fields)
        if (state.memoryLayout().contains(Location(id)))
            if (const auto* object = svfir->getObjVar(id);
                    object && (replaces || !needsWalkValue(*object, state)))
                represented.set(id);
    state.observeWalk(base.getId(), effect, std::move(represented), replaces);
}

void AbstractInterpretation::recordWeakWalks(const NodeBS& destinations, const ICFGNode* node)
{
    if (!RelationalOptions::WalkMarkers() || destinations.empty())
        return;
    NodeBS bases;
    for (NodeID id : destinations)
        bases.set(svfir->getBaseObject(id)->getId());
    auto& state = ensureState(node);
    for (NodeID id : bases)
    {
        const auto* base = svfir->getBaseObject(id);
        NodeBS fields = svfir->getAllFieldsObjVars(base);
        fields.set(id);
        recordWalk(state, *base, State::WeakWalk, fields);
    }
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

bool AbstractInterpretation::observeUnroutedRead(const ObjVar& object, bool addressFacet,
        const ICFGNode* node, const State& box)
{
    if (!lacksMemoryRoute(object, node, box))
        return false;
    auto& reads = addressFacet ? unroutedPointerReads_ : unroutedIntegerReads_;
    reads.emplace(node->getId(), object.getId());
    return RelationalOptions::UnroutedLoads();
}

bool AbstractInterpretation::externalGlobalObject(const ObjVar& object) const
{
    const BaseObjVar* base = svfir->getBaseObject(object.getId());
    return base && ExtAPI::getExtAPI()->isExternalGlobal(base->getId());
}

bool AbstractInterpretation::observeExternalGlobalRead(const ObjVar& object, bool addressFacet,
        const ICFGNode* node)
{
    if (!externalGlobalObject(object))
        return false;
    auto& reads = addressFacet ? externalGlobalPointerReads_ : externalGlobalIntegerReads_;
    reads.emplace(node->getId(), object.getId());
    return RelationalOptions::ExternalGlobals();
}

void AbstractInterpretation::reportUnroutedReads() const
{
    const auto& globals = ExtAPI::getExtAPI()->externalGlobals();
    SVFUtil::outs() << "AE_EXTERNAL_GLOBALS flag=" << (RelationalOptions::ExternalGlobals() ? "on" : "off")
                    << " objects=" << globals.size()
                    << " integer_reads=" << externalGlobalIntegerReads_.size()
                    << " pointer_reads=" << externalGlobalPointerReads_.size() << '\n';
    for (const auto& [object, name] : globals)
        SVFUtil::outs() << "AE_EXTERNAL_GLOBAL object=" << object << " name=" << name << '\n';
    SVFUtil::outs() << "AE_UNROUTED_LOADS flag=" << (RelationalOptions::UnroutedLoads() ? "on" : "off")
                    << " integer=" << unroutedIntegerReads_.size()
                    << " pointer=" << unroutedPointerReads_.size() << '\n';
    const auto print = [&](const auto& reads, const char* kind)
    {
        for (const auto& [node, object] : reads)
            SVFUtil::outs() << "AE_UNROUTED_READ kind=" << kind << " node=" << node
                            << " object=" << object << ' ' << icfg->getICFGNode(node)->getSourceLoc() << '\n';
    };
    print(unroutedIntegerReads_, "integer");
    print(unroutedPointerReads_, "pointer");
}

static Interval unroutedInterval(const SVFType* type)
{
    const auto* integer = type ? SVFUtil::dyn_cast<SVFIntegerType>(type) : nullptr;
    unsigned width = integer ? integer->getBitWidth() : 0;
    return width ? integerRange(width, width != 1) : Interval::top();
}

/// Decision B (-ae-absent-top, Reviewer #4691): canStrongStore refuses strong stores to locals of recursive
/// functions, so the entry store of a parameter is weak and keeps the slot's Uninitialized default. A frame's own
/// slot is initialized once a store through the local's own alloca lies on every path from the function entry; a
/// callee cannot unwrite it (the weak join already covers its values). Other frames' unwritten slots are other
/// concrete cells, so a read of the current frame's slot need not include them.
bool AbstractInterpretation::recursiveLocalMustWritten(const ObjVar& object, const SVFVar* pointer,
        const ICFGNode* node) const
{
    if (!RelationalOptions::AbsentTop() || !node || !pointer || !SVFUtil::isa<BaseObjVar>(&object))
        return false;
    // Only a direct read (Reviewer #4701): a pointer to the local may reach another frame's slot, still unwritten.
    const auto direct = [&]
    {
        if (!pointer->hasIncomingEdges(SVFStmt::Addr))
            return false;
        for (auto it = pointer->getIncomingEdgesBegin(SVFStmt::Addr);
                it != pointer->getIncomingEdgesEnd(SVFStmt::Addr); ++it)
            if ((*it)->getSrcID() == object.getId())
                return true;
        return false;
    };
    if (!direct())
        return false;
    const auto* pta = preAnalysis->getPointerAnalysis();
    if (!pta->isLocalVarInRecursiveFun(object.getId()))
        return false;
    const FunObjVar* fun = node->getFun();
    if (!fun || object.getFunction() != fun)
        return false;
    // The C modes read from several threads; the per-function result is computed once under the lock.
    std::lock_guard<std::mutex> lock(recursiveMustWrittenMutex_);
    auto found = recursiveMustWritten_.find(fun);
    if (found == recursiveMustWritten_.end())
    {
        // Directly written scalar locals of this function, per node.
        const auto written = [&](const ICFGNode* n)
        {
            NodeBS gen;
            for (const SVFStmt* stmt : n->getSVFStmts())
            {
                const auto* store = SVFUtil::dyn_cast<StoreStmt>(stmt);
                if (!store)
                    continue;
                const SVFVar* pointer = store->getLHSVar();
                if (!pointer || !pointer->hasIncomingEdges(SVFStmt::Addr))
                    continue;
                for (auto it = pointer->getIncomingEdgesBegin(SVFStmt::Addr);
                        it != pointer->getIncomingEdgesEnd(SVFStmt::Addr); ++it)
                {
                    const NodeID target = (*it)->getSrcID();
                    const auto* base = SVFUtil::dyn_cast<BaseObjVar>(svfir->getGNode(target));
                    if (base && base->getFunction() == fun && !base->isFieldInsensitive() &&
                            base->getType() && base->getType()->getTypeInfo() &&
                            base->getType()->getTypeInfo()->getNumOfFlattenElements() == 1)
                        gen.set(target);
                }
            }
            return gen;
        };
        const auto successors = [&](const ICFGNode* n)
        {
            std::vector<const ICFGNode*> next;
            if (const auto* call = SVFUtil::dyn_cast<CallICFGNode>(n))
            {
                if (call->getRetICFGNode())
                    next.push_back(call->getRetICFGNode());
            }
            else
                for (const ICFGEdge* edge : n->getOutEdges())
                    if (SVFUtil::isa<IntraCFGEdge>(edge) && edge->getDstNode()->getFun() == fun)
                        next.push_back(edge->getDstNode());
            return next;
        };
        // IN sets; an absent entry is the universe (not reached yet). Meet is intersection.
        Map<NodeID, NodeBS> in;
        const ICFGNode* entry = icfg->getFunEntryICFGNode(fun);
        in[entry->getId()] = NodeBS();
        FIFOWorkList<const ICFGNode*> work;
        work.push(entry);
        while (!work.empty())
        {
            const ICFGNode* n = work.pop();
            NodeBS out = in[n->getId()];
            out |= written(n);
            for (const ICFGNode* succ : successors(n))
            {
                auto it = in.find(succ->getId());
                if (it == in.end())
                {
                    in[succ->getId()] = out;
                    work.push(succ);
                }
                else
                {
                    NodeBS met = it->second;
                    met &= out;
                    if (met != it->second)
                    {
                        it->second = met;
                        work.push(succ);
                    }
                }
            }
        }
        found = recursiveMustWritten_.emplace(fun, std::move(in)).first;
    }
    const auto at = found->second.find(node->getId());
    return at != found->second.end() && at->second.test(object.getId());
}

SVF::Interval AbstractInterpretation::getInterval(const ObjVar* var,
        const ICFGNode* node)
{
    const bool reachable = hasAbsState(node);
    State& denseState = ensureState(node);
    materializeWalkValue(*var, denseState);
    const SVF::Variable content = memoryVariable(*var, denseState);
    const Interval interval = denseState.interval(content);
    // Decision B prototype (Reviewer #4674 item 5): model and detector reads resolve a maybe-uninitialized cell as
    // loadValue does, to the type's full value.
    if (RelationalOptions::AbsentTop() && reachable && denseState.numericalMayBeUninitialized(content))
    {
        Interval joined = interval;
        joined.joinWith(unroutedInterval(boxMemoryCellType(*var)));
        return joined;
    }
    // Room #2709 U2: widen the requested facet whatever the declared type.
    if (reachable && interval.isBottom() &&
            observeUnroutedRead(*var, false, node, denseState))
        return unroutedInterval(boxMemoryCellType(*var));
    // Room #2773: the library may have rewritten a declaration-only global.
    if (reachable && observeExternalGlobalRead(*var, false, node))
    {
        Interval joined = interval;
        joined.joinWith(unroutedInterval(boxMemoryCellType(*var)));
        return joined;
    }
    return interval;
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
    const bool reachable = hasAbsState(node);
    State& denseState = ensureState(node);
    materializeWalkValue(*var, denseState);
    const SVF::Variable content = memoryVariable(*var, denseState);
    SVF::AddressSet contents = denseState.addressSet(content);
    if (RelationalOptions::AbsentTop() && reachable &&
            (static_cast<unsigned>(denseState.addressInitialization().value(content)) &
             static_cast<unsigned>(InitializationState::Uninitialized)) != 0)
        return AddressSet::top();
    // A sparse route can start at a later write, and subobjects may use
    // separate cells. The vector summary still includes its startup values.
    if (hostedArgvAllocation(var))
        contents.joinWith(hostedArgvStartupContents());
    if (reachable && contents.isBottom() &&
            observeUnroutedRead(*var, true, node, denseState))
        return AddressSet::top();
    if (reachable && observeExternalGlobalRead(*var, true, node))
        return AddressSet::top();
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
    return stateIterator->second.hasValue(content) || needsWalkValue(*var, stateIterator->second);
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
    representWalkValue(*var, denseState);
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
    const auto* base = staticMemoryCell(*object).base;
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
                                       const ICFGNode* node, u64_t alignment)
{
    numericalMayBeUninitialized = false;
    const bool pointerResult = accessType && accessType->isPointerTy();
    auto joinCell = [&](const ObjVar* object, const Interval& contents, const AddressSet& storedAddresses)
    {
        // An addressless result from one possible cell is an unknown
        // pointer, even when a different cell supplies a known pointer.
        if (pointerResult && storedAddresses.isBottom())
            addresses.joinWith(AddressSet::top());
        if (contents.isBottom() && storedAddresses.isBottom())
            return;
        const SVFType* cellType = object ? accessCellType(*object, accessType, alignment) : nullptr;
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
                !inferredHeapCellType(*object) && width < cellWidth && width % 8 == 0 && cellWidth % 8 == 0 &&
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
        if (!pointees.isFinite() || (pointerResult && pointees.isBottom()))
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
    if (!pointees.isFinite() || (pointerResult && pointees.isBottom()))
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
        {
            if (pointerResult)
                addresses.joinWith(AddressSet::top());
            continue;
        }
        const bool hasSlot = denseState.memoryLayout().contains(location);
        if (hasSlot)
            materializeWalkValue(*object, denseState);
        // Room #2773: join the full value; the slot's own value still joins below.
        if (observeExternalGlobalRead(*object, pointerResult, node))
        {
            if (pointerResult)
                addresses.joinWith(AddressSet::top());
            else
                interval.joinWith(unroutedInterval(accessType));
        }
        if ((!pointerResult || !hostedArgvAllocation(object)) &&
                observeUnroutedRead(*object, pointerResult, node, denseState))
        {
            if (pointerResult)
                addresses.joinWith(AddressSet::top());
            else
            {
                interval.joinWith(unroutedInterval(accessType));
                numericalMayBeUninitialized = true;
            }
            continue;
        }
        if (hasSlot)
        {
            const SVF::Variable content = memoryVariable(*object, denseState);
            const bool cellMayBeUninitialized = denseState.numericalMayBeUninitialized(content);
            numericalMayBeUninitialized |= cellMayBeUninitialized;
            // Decision B prototype (Reviewer #4574 part (b)): a cell that may be uninitialized on some path reads as
            // the type's full value, as the unrouted branch above does; the Box getter returns only the initialized
            // payload.
            if (RelationalOptions::AbsentTop() && !recursiveLocalMustWritten(*object, pointer, node))
            {
                const bool addressMayBeUninitialized =
                    (static_cast<unsigned>(denseState.addressInitialization().value(content)) &
                     static_cast<unsigned>(InitializationState::Uninitialized)) != 0;
                // A pointer store initializes only the address facet, a scalar store only the numerical one.
                if (pointerResult ? addressMayBeUninitialized : cellMayBeUninitialized)
                {
                    if (pointerResult)
                        addresses.joinWith(AddressSet::top());
                    else
                        interval.joinWith(unroutedInterval(accessType));
                }
            }
            // The object read includes hosted argv's startup alternatives
            // before joinCell decides whether the pointer is addressless.
            const auto value = denseState.interval(content);
            const auto stored = getAddressSet(object, node);
            static const bool traceWalkReads = std::getenv("AE_WALK_VALUES") != nullptr;
            if (traceWalkReads)
                if (const auto* field = SVFUtil::dyn_cast<GepObjVar>(object))
                    SVFUtil::errs() << "AE_WALK_READ node=" << node->getId()
                                    << " location=" << node->getSourceLoc()
                                    << " base=" << field->getBaseNode()
                                    << " field=" << field->getId()
                                    << " value=" << value.toString()
                                    << " addresses=" << stored.toString() << '\n';
            joinCell(object, value, stored);
        }
        // A sparse route need not include the allocation's memory cell.
        else if (hostedArgvAllocation(object))
            joinCell(object, Interval::bottom(), hostedArgvStartupContents());
        else if (pointerResult)
            addresses.joinWith(AddressSet::top());
    }
}

bool AbstractInterpretation::canStrongStore(
    const SVF::AddressSet& pointees, const ObjVar& object, const State& state)
{
    if (!pointees.isSingleton() || aeUnknownCapSummary(&object))
        return false;
    const BaseObjVar* base = staticMemoryCell(object).base;
    {
        const NodeID id = object.getId();
        const auto* pta = preAnalysis->getPointerAnalysis();
        return base && !svfir->isNullOrBlkObj(id) &&
               !pta->isHeapMemObj(id) && !base->isFieldInsensitive() &&
               !hostedArgvAllocation(base) &&
               !pta->isLocalVarInRecursiveFun(id) &&
               (!pta->isArrayMemObj(id) || svfir->isGepObjVar(id)) &&
               base->getType()->getTypeInfo()->getNumOfFlattenElements() <=
               base->getMaxFieldOffsetLimit() &&
               !state.lifetimes().mayBeFreed(adapter_.location(object));
    }

}

void AbstractInterpretation::inferHeapCellTypes()
{
    auto* pta = preAnalysis->getPointerAnalysis();
    // The frontend's scalar guess can hide a malloc'd record's layout.
    // Use a record layout only when the allocation is one whole record
    // and all GEPs based on it use a constant member of that same layout.
    for (const SVFStmt* statement : svfir->getSVFStmtSet(SVFStmt::Gep))
    {
        const auto* gep = SVFUtil::cast<GepStmt>(statement);
        const auto* type = gep->getAccessPath().gepSrcPointeeType();
        const auto& indices = gep->getOffsetVarAndGepTypePairVec();
        const bool member = type && type->isStructTy() && gep->isConstantOffset() &&
                            indices.size() == 2 &&
                            gep->getAccessPath().constantIndex(indices.front().first) == 0;
        for (NodeID id : pta->getPts(gep->getRHSVar()->getId()))
        {
            const BaseObjVar* base = svfir->getBaseObject(id);
            if (!base || !base->isHeap() || !base->getType() ||
                    base->getType()->isStructTy() || base->getType()->isArrayTy())
                continue;
            const bool oneRecord = member && id == base->getId() && !base->isFieldInsensitive() &&
                                   base->isConstantByteSize() && base->getByteSizeOfObj() < Options::MaxFieldLimit() &&
                                   base->getByteSizeOfObj() == type->getByteSize() &&
                                   !type->getTypeInfo()->getByteSpans().empty() &&
                                   type->getTypeInfo()->getNumOfFlattenElements() <= base->getMaxFieldOffsetLimit();
            auto [entry, inserted] = heapRecordLayouts_.emplace(base->getId(), oneRecord ? type : nullptr);
            if (!inserted && (!oneRecord || entry->second != type))
                entry->second = nullptr;
        }
    }

    NodeBS zeroAllocations;
    for (const SVFStmt* statement : svfir->getSVFStmtSet(SVFStmt::Addr))
    {
        const auto* addr = SVFUtil::cast<AddrStmt>(statement);
        if (addr->isZeroInitialized())
            zeroAllocations.set(addr->getRHSVar()->getId());
    }

    const auto collect = [&](const ValVar* pointer, const SVFType* type,
                             u64_t alignment, bool store)
    {
        if (!type || (!type->isPointerTy() && !SVFUtil::isa<SVFIntegerType>(type)) ||
                !type->getByteSize() || alignment < type->getByteSize())
            type = nullptr;

        // Use base-wide consensus because different field IDs may denote the
        // same bytes. A conflicting or synthetic store poisons that consensus.
        for (NodeID id : pta->getPts(pointer->getId()))
        {
            const BaseObjVar* base = svfir->getBaseObject(id);
            if (!base || !base->isHeap() || !base->getType() ||
                    base->getType()->isStructTy() || base->getType()->isArrayTy())
                continue;
            if (heapRecordLayouts_.count(base->getId()) && heapRecordLayouts_.at(base->getId()))
                continue;
            if (store)
                zeroAllocations.reset(base->getId());
            else if (!zeroAllocations.test(base->getId()))
                continue;
            auto [entry, inserted] = heapCellTypes_.emplace(base->getId(), type);
            if (!inserted && entry->second != type)
                entry->second = nullptr;
        }
    };

    for (const SVFStmt* statement : svfir->getSVFStmtSet(SVFStmt::Store))
    {
        const auto* store = SVFUtil::cast<StoreStmt>(statement);
        if (isSyntheticByteTransferStore(store))
            continue;
        collect(store->getLHSVar(), store->getRHSVar()->getType(), store->getByteAlignment(), true);
    }
    // When calloc is the only initialization, agreeing aligned reads supply
    // the view of the zero bytes even before there is a typed store.
    for (const SVFStmt* statement : svfir->getSVFStmtSet(SVFStmt::Load))
    {
        const auto* load = SVFUtil::cast<LoadStmt>(statement);
        collect(load->getRHSVar(), load->getLHSVar()->getType(), load->getByteAlignment(), false);
    }
}

AbstractInterpretation::StaticMemoryCell&
AbstractInterpretation::staticMemoryCell(const ObjVar& object) const
{
    auto entry = staticMemoryCells_.find(&object);
    if (entry != staticMemoryCells_.end())
        return entry->second;

    const BaseObjVar* base = svfir->getBaseObject(object.getId());
    const auto heap = heapCellTypes_.find(base->getId());
    const auto layout = heapRecordLayouts_.find(base->getId());
    const SVFType* boxType = nullptr;
    if (layout == heapRecordLayouts_.end() || !layout->second)
        boxType = SVFIRAdapter::memoryCellType(object);
    else
    {
        const auto* field = SVFUtil::dyn_cast<GepObjVar>(&object);
        const auto index = field ? static_cast<size_t>(field->getConstantFieldIdx()) : 0;
        const auto* info = layout->second->getTypeInfo();
        const auto& fields = Options::ModelArrays() ? info->getFlattenElementTypes()
                             : info->getFlattenFieldTypes();
        if (index < fields.size())
            boxType = fields[index];
    }
    return staticMemoryCells_.emplace(&object, StaticMemoryCell{
        base, heap != heapCellTypes_.end() ? heap->second : nullptr, boxType}).first->second;
}

const SVFType* AbstractInterpretation::inferredHeapCellType(const ObjVar& object) const
{
    return staticMemoryCell(object).heapType;
}

const SVFType* AbstractInterpretation::boxMemoryCellType(const ObjVar& object) const
{
    return staticMemoryCell(object).boxType;
}

const SVFType* AbstractInterpretation::accessCellType(const ObjVar& object,
        const SVFType* access, u64_t alignment) const
{
    auto& cell = staticMemoryCell(object);
    if (!cell.hasAccess || cell.access != access || cell.alignment != alignment)
    {
        // An aligned heap slot can use the inferred stored type.
        cell.accessType = !cell.heapType ? cell.boxType :
            (access && alignment >= access->getByteSize() &&
             (!access->isPointerTy() || access == cell.heapType) ? cell.heapType : nullptr);
        cell.access = access;
        cell.alignment = alignment;
        cell.hasAccess = true;
    }
    return cell.accessType;
}

NodeBS AbstractInterpretation::overlappingStoreCells(
    const SVFType* access, const ObjVar& object, const SVFType* cellType) const
{
    const SVFType* cell = cellType ? cellType : SVFIRAdapter::memoryCellType(object);
    if (!access || (access->getByteSize() && cell && !cell->isArrayTy() &&
                    !cell->isStructTy() && access->getByteSize() <= cell->getByteSize()))
        return {};
    // There is no byte-span index for these field IDs. Include the whole base
    // when the starting cell cannot contain the write.
    // storeValue marks the walk (S1 census); the relational pack-SSA setup
    // also calls this, before any walk runs.
    const BaseObjVar* base = staticMemoryCell(object).base;
    NodeBS fields = svfir->getAllFieldsObjVars(base);
    fields.set(base->getId());
    fields.set(object.getId());
    return fields;
}

void AbstractInterpretation::s1Walk(const BaseObjVar* base, const ICFGNode* node, const char* kind) const
{
    if (!base)
        return;
    std::lock_guard<std::mutex> guard(s1Mutex_);
    ++s1Walks_;
    const auto found = s1Marks_.find(base->getId());
    if (found != s1Marks_.end())
    {
        // A mark without a site (interiorAddresses) takes the first walk's.
        if (!found->second.node && node)
        {
            found->second.node = node;
            found->second.kind = kind;
        }
        return;
    }
    S1Mark mark;
    mark.fields = svfir->getAllFieldsObjVars(base);
    mark.fields.set(base->getId());
    mark.node = node;
    mark.kind = kind;
    s1Marks_.emplace(base->getId(), std::move(mark));
}

void AbstractInterpretation::s1WalkAll(const ICFGNode* node, const char* kind) const
{
    std::lock_guard<std::mutex> guard(s1Mutex_);
    ++s1Walks_;
    if (s1AllMark_)
    {
        if (!s1AllMark_->node && node)
        {
            s1AllMark_->node = node;
            s1AllMark_->kind = kind;
        }
        return;
    }
    // The walk iterates the layout's cells. A field the frontend created
    // but the layout does not hold yet is not covered, so it is not marked;
    // fields created later on any base, including bases without fields at
    // the walk, are counted as late.
    S1Mark mark;
    for (const auto& [location, content] : adapter_.memoryLayout().cells())
        if (const auto* object = objectAt(location))
            mark.fields.set(object->getId());
    mark.node = node;
    mark.kind = kind;
    s1AllMark_ = std::move(mark);
}

void AbstractInterpretation::s1Report() const
{
    std::lock_guard<std::mutex> guard(s1Mutex_);
    struct Late
    {
        NodeID field;
        const GepObjVar* object;
        const S1Mark* mark;
        bool all;
    };
    std::vector<Late> late;
    Set<NodeID> lateBases;
    std::map<std::string, std::uint64_t> byKind;
    for (const auto& item : *svfir)
    {
        const auto* field = SVFUtil::dyn_cast<GepObjVar>(item.second);
        // A field the layout never held was never read or written; counting
        // only layout fields still covers every field a read could see.
        if (!field || !adapter_.memoryLayout().contains(adapter_.location(*field)))
            continue;
        const auto found = s1Marks_.find(field->getBaseNode());
        const bool afterBase = found != s1Marks_.end() && !found->second.fields.test(item.first);
        const bool afterAll = s1AllMark_ && !s1AllMark_->fields.test(item.first);
        if (!afterBase && !afterAll)
            continue;
        const S1Mark* mark = afterBase ? &found->second : &*s1AllMark_;
        late.push_back(Late{item.first, field, mark, !afterBase});
        lateBases.insert(field->getBaseNode());
        ++byKind[std::string(afterBase ? "" : "all:") + (mark->kind ? mark->kind : "?")];
    }
    std::sort(late.begin(), late.end(), [](const Late& a, const Late& b) { return a.field < b.field; });
    // Relational arms may run several passes; marks accumulate over the run,
    // so the last line holds the run's count.
    static unsigned passes = 0;
    const bool markers = RelationalOptions::WalkMarkers();
    SVFUtil::outs() << "AE_S1_LATE_FIELDS pass=" << ++passes << " markers=" << (markers ? 1 : 0)
                    << " late_fields=" << late.size() << " late_bases=" << lateBases.size()
                    << " walked_bases=" << s1Marks_.size() << " walks=" << s1Walks_
                    << " all_cells_walk=" << (s1AllMark_ ? 1 : 0);
    for (const auto& [kind, count] : byKind)
        SVFUtil::outs() << " " << kind << "=" << count;
    if (!markers && !late.empty())
        SVFUtil::outs() << " FLAGGED: verdicts withheld (S1 exposure with walk markers disabled)";
    SVFUtil::outs() << '\n';
    // The first instances: AE_S1_LATE_FIELDS_SHOW=<n> (default 10).
    const char* showText = std::getenv("AE_S1_LATE_FIELDS_SHOW");
    const std::size_t show = showText ? std::strtoul(showText, nullptr, 10) : 10;
    for (std::size_t i = 0; i < late.size() && i < show; ++i)
    {
        const Late& entry = late[i];
        const BaseObjVar* base = entry.object->getBaseObj();
        const FunObjVar* fun = base->getFunction();
        const ICFGNode* site = entry.mark->node;
        const ICFGNode* allocation = base->getICFGNode();
        const char* storage = base->isHeap() ? "heap" : base->isStack() ? "stack" : base->isGlobalObj() ? "global" : "other";
        SVFUtil::outs() << "AE_S1_LATE field=" << entry.field << " base=" << base->getId() << " " << storage << " "
                        << (fun ? fun->getName() + ":" : std::string()) << base->getName()
                        << " alloc=" << (allocation ? allocation->getSourceLoc() : std::string("?"))
                        << " offset=" << entry.object->getConstantFieldIdx()
                        << " walk=" << (entry.all ? "all:" : "") << (entry.mark->kind ? entry.mark->kind : "?")
                        << " node=" << (site ? std::to_string(site->getId()) : std::string("?"))
                        << " fun=" << (site && site->getFun() ? site->getFun()->getName() : std::string("?"))
                        << " loc=" << (site ? site->getSourceLoc() : std::string("?")) << '\n';
    }
}

void AbstractInterpretation::weakenMemoryCell(
    const ObjVar& object, const AddressSet& writtenAddresses, const ICFGNode* node)
{
    auto& state = ensureState(node);
    if (!state.memoryLayout().contains(adapter_.location(object)))
        return;
    materializeWalkValue(object, state);
    const Variable content = memoryVariable(object, state);
    const SVFType* type = inferredHeapCellType(object);
    if (!type)
        type = boxMemoryCellType(object);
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
    representWalkValue(object, state);
    recordMemoryDefinition(object, node);
}

void AbstractInterpretation::zeroMemoryObject(const BaseObjVar& base, const ICFGNode* node,
        const Interval* extent)
{
    const bool whole = !extent || (base.isConstantByteSize() && base.getByteSizeOfObj() &&
                       base.getByteSizeOfObj() < Options::MaxFieldLimit() &&
                       Bound::finite(Rational(base.getByteSizeOfObj())) <= extent->lower());
    const auto* typeInfo = base.getType()->getTypeInfo();
    const auto& spans = typeInfo->getByteSpans();
    const auto fieldCount = Options::ModelArrays() ? typeInfo->getNumOfFlattenElements()
                            : typeInfo->getNumOfFlattenFields();
    const bool boundedLayout = !base.isHeap() && !base.isFieldInsensitive() &&
                               fieldCount <= base.getMaxFieldOffsetLimit();
    State& state = ensureState(node);
    s1Walk(&base, node, "zero");
    NodeBS fields = svfir->getAllFieldsObjVars(&base);
    fields.set(base.getId());
    for (NodeID id : fields)
    {
        const ObjVar* object = svfir->getObjVar(id);
        if (!object)
            continue;
        const SVFType* type = inferredHeapCellType(*object);
        if (!type)
            type = boxMemoryCellType(*object);
        materializeWalkValue(*object, state);
        bool covered = whole;
        if (!covered)
        {
            const auto* field = SVFUtil::dyn_cast<GepObjVar>(object);
            const auto index = field ? static_cast<size_t>(field->getConstantFieldIdx()) : 0;
            // The aggregate base summarizes the entire object. Its span
            // cannot be inferred from the span of flattened field zero.
            const bool separateField = field || (!base.getType()->isStructTy() &&
                                                 !base.getType()->isArrayTy());
            if (boundedLayout && separateField && index < spans.size() &&
                    !inferredHeapCellType(*object))
            {
                const std::uint64_t begin = spans[index].begin;
                const std::uint64_t end = spans[index].end;
                if (extent->upper() <= Bound::finite(Rational::fromIntegerBits(&begin, 64, false)))
                    continue;
                covered = Bound::finite(Rational::fromIntegerBits(&end, 64, false)) <= extent->lower();
            }
        }
        const Variable content = memoryVariable(*object, state);
        const bool pointer = type && type->isPointerTy();
        if (!covered || !type || type->isStructTy() || type->isArrayTy() ||
                (pointer && !svfir->hasZeroNullPointerLayout()) ||
                (!pointer && !SVFUtil::isa<SVFIntegerType>(type) &&
                 content.type().kind != NumericKind::IEEEFloat))
        {
            weakenMemoryCell(*object, AddressSet::bottom(), node);
            continue;
        }
        const Interval interval = pointer ? Interval::bottom() : Interval::singleton(Rational(0));
        const AddressSet addresses = pointer ? AddressSet::singleton(Location::null()) : AddressSet::bottom();
        if (canStrongStore(AddressSet::singleton(adapter_.location(base)), *object, state))
            assignMemoryValue(state, content, interval, addresses);
        else
        {
            State zero = topState();
            assignMemoryValue(zero, content, interval, addresses);
            state.joinValueFrom(content, zero, content);
        }
        representWalkValue(*object, state);
        recordMemoryDefinition(*object, node);
    }
    // v2.4.2: a global zero-filled whole at its initialization node holds
    // exactly zero in every cell, including an array whose base cell
    // canStrongStore refuses (it summarizes the elements). Later fields of
    // it then take the zero walk value (Reviewer #3752 cond. 1).
    const bool globalWhole = !extent && base.isGlobalObj() && !base.isHeap() &&
                             !base.isFieldInsensitive() &&
                             !preAnalysis->getPointerAnalysis()->isLocalVarInRecursiveFun(base.getId());
    const bool strongZero = whole &&
                            (globalWhole ||
                             canStrongStore(AddressSet::singleton(adapter_.location(base)), base, state));
    recordWalk(state, base, strongZero ? State::ZeroWalk : State::WeakWalk, fields, strongZero);
}

void AbstractInterpretation::weakenByteCopyDestination(const ValVar* pointer, const ICFGNode* node)
{
    const AddressSet targets = getAddressSet(pointer, node);
    NodeBS destinations;
    bool unknown = targets.hasUnknownObject();
    // With -ext-unmodelled-writes, a BlackHole Box target is an unknown
    // destination too (Room #2285/#2294); before, the copy skipped it.
    if (!unknown && Options::ExtUnmodelledWrites() && targets.isFinite())
        for (Location location : targets)
            if (const auto* object = location.isNull() ? nullptr : objectAt(location))
                if (svfir->isBlkObj(object->getId()))
                {
                    unknown = true;
                    ++byteCopyUnknownTarget_;
                }
    if (unknown)
    {
        // Points-to analysis can still name candidate bases when Box lost an
        // address facet. If it also has an unknown target, weaken all cells.
        const auto& points = preAnalysis->getPointerAnalysis()->getPts(pointer->getId());
        if (points.empty() || preAnalysis->getPointerAnalysis()->containBlackHoleNode(points))
        {
            if (std::getenv("AE_BOX_WIDTH_CENSUS"))
                SVFUtil::errs() << "AE_BOX_WIDTH_UNRESOLVED copy " << node->getId() << '\n';
            s1WalkAll(node, "bytecopy-unknown");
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
        s1Walk(base, node, "bytecopy");
        cells |= svfir->getAllFieldsObjVars(base);
        cells.set(base->getId());
        cells.set(id);
    }
    for (NodeID id : cells)
        if (const auto* object = svfir->getObjVar(id))
            weakenMemoryCell(*object, AddressSet::bottom(), node);
    recordWeakWalks(destinations, node);
}

void AbstractInterpretation::weakenMemoryRange(const ValVar* pointer, const Interval& bytes,
        const ICFGNode* node)
{
    const AddressSet targets = getAddressSet(pointer, node);
    std::int64_t length = 0;
    bool unknown = targets.hasUnknownObject() || !targets.isFinite();
    if (!unknown)
        for (Location location : targets)
            if (const auto* object = location.isNull() ? nullptr : objectAt(location))
                unknown |= svfir->isBlkObj(object->getId());
    if (unknown || bytes.isBottom() ||
            !bytes.lower().isFinite() || bytes.lower().value() < Rational(0) ||
            !bytes.upper().isFinite() || !bytes.upper().value().tryToInt64(length))
    {
        weakenExternalPointees(pointer, node);
        return;
    }
    if (length <= 0)
        return;
    NodeBS weakened;
    NodeBS walkedBases;
    const auto weaken = [&](NodeID id)
    {
        if (weakened.test_and_set(id))
            if (const auto* object = svfir->getObjVar(id))
                weakenMemoryCell(*object, AddressSet::bottom(), node);
    };
    for (Location location : targets)
    {
        const ObjVar* target = location.isNull() ? nullptr : objectAt(location);
        if (!target || svfir->isNullOrBlkObj(target->getId()))
            continue;
        const BaseObjVar* base = svfir->getBaseObject(target->getId());
        if (RelationalOptions::WalkMarkers())
            walkedBases.set(base->getId());
        s1Walk(base, node, "ext-range");
        NodeBS fields = svfir->getAllFieldsObjVars(base);
        fields.set(base->getId());
        fields.set(target->getId());
        const auto* typeInfo = base->getType()->getTypeInfo();
        const auto& spans = typeInfo->getByteSpans();
        const auto fieldCount = Options::ModelArrays() ? typeInfo->getNumOfFlattenElements()
                                : typeInfo->getNumOfFlattenFields();
        const bool boundedLayout = !base->isHeap() && !base->isFieldInsensitive() &&
                                   fieldCount <= base->getMaxFieldOffsetLimit();
        const auto* targetField = SVFUtil::dyn_cast<GepObjVar>(target);
        const size_t start = targetField ? static_cast<size_t>(targetField->getConstantFieldIdx()) : 0;
        if (!boundedLayout || start >= spans.size())
        {
            for (NodeID id : fields)
                weaken(id);
            continue;
        }
        const std::uint64_t begin = spans[start].begin;
        const std::uint64_t end = begin + static_cast<std::uint64_t>(length);
        for (NodeID id : fields)
        {
            const auto* object = svfir->getObjVar(id);
            const auto* field = object ? SVFUtil::dyn_cast<GepObjVar>(object) : nullptr;
            // The aggregate base summarizes the whole object.
            const bool separateField = field || (!base->getType()->isStructTy() &&
                                                 !base->getType()->isArrayTy());
            const size_t index = field ? static_cast<size_t>(field->getConstantFieldIdx()) : 0;
            if (!separateField || index >= spans.size() ||
                    (spans[index].end > begin && spans[index].begin < end))
                weaken(id);
        }
    }
    recordWeakWalks(walkedBases, node);
}

void AbstractInterpretation::weakenExternalPointees(const ValVar* pointer, const ICFGNode* node)
{
    // Like weakenByteCopyDestination, except for an unknown Box target whose
    // Andersen set is empty: the external then writes no program object, the
    // same assumption the points-to analysis and the memory SSA mod set make.
    // BlackHole in the Andersen set writes every cell; MRGenerator adds every
    // object to the call's mod set in that case (Room #2280 R1).
    const AddressSet targets = getAddressSet(pointer, node);
    NodeBS destinations;
    // A BlackHole Box target is an unknown object too, not "no object".
    bool unknown = targets.hasUnknownObject() || !targets.isFinite();
    if (!unknown)
        for (Location location : targets)
            if (const auto* object = location.isNull() ? nullptr : objectAt(location))
                unknown |= svfir->isBlkObj(object->getId());
    if (unknown)
    {
        ++externalWritesUnknownTarget_;
        auto* pta = preAnalysis->getPointerAnalysis();
        const auto& points = pta->getPts(pointer->getId());
        if (pta->containBlackHoleNode(points))
        {
            ++externalWritesToAllCells_;
            s1WalkAll(node, "ext-all-cells");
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
        s1Walk(base, node, "ext-write");
        cells |= svfir->getAllFieldsObjVars(base);
        cells.set(base->getId());
        cells.set(id);
    }
    for (NodeID id : cells)
        if (const auto* object = svfir->getObjVar(id))
            weakenMemoryCell(*object, AddressSet::bottom(), node);
    recordWeakWalks(destinations, node);
}

void AbstractInterpretation::weakenReachableMemory(const ValVar* pointer, const ICFGNode* node)
{
    auto* pta = preAnalysis->getPointerAnalysis();
    const auto& points = pta->getPts(pointer->getId());
    if (points.empty() || pta->containBlackHoleNode(points))
    {
        weakenExternalPointees(pointer, node);
        return;
    }
    NodeBS bases;
    std::vector<NodeID> worklist;
    const auto reach = [&](NodeID id)
    {
        if (svfir->isNullOrBlkObj(id) || !svfir->getObjVar(id))
            return;
        const BaseObjVar* base = svfir->getBaseObject(id);
        if (bases.test_and_set(base->getId()))
            worklist.push_back(base->getId());
    };
    for (NodeID id : points)
        reach(id);
    while (!worklist.empty())
    {
        const BaseObjVar* base = svfir->getBaseObject(worklist.back());
        worklist.pop_back();
        NodeBS fields = svfir->getAllFieldsObjVars(base);
        fields.set(base->getId());
        for (NodeID field : fields)
            for (NodeID id : pta->getPts(field))
                reach(id);
    }
    for (NodeID baseId : bases)
    {
        const BaseObjVar* base = svfir->getBaseObject(baseId);
        s1Walk(base, node, "ext-reachable");
        NodeBS fields = svfir->getAllFieldsObjVars(base);
        fields.set(base->getId());
        for (NodeID id : fields)
            if (const auto* object = svfir->getObjVar(id))
                weakenMemoryCell(*object, AddressSet::bottom(), node);
    }
    recordWeakWalks(bases, node);
}

void AbstractInterpretation::weakenGlobalObject(const std::string& name, const ICFGNode* node)
{
    static Map<std::string, NodeID> globals;
    static bool indexed = false;
    if (!indexed)
    {
        indexed = true;
        for (auto it = svfir->begin(); it != svfir->end(); ++it)
            if (const auto* base = SVFUtil::dyn_cast<BaseObjVar>(it->second))
                if (base->isGlobalObj())
                    globals.emplace(base->getName(), base->getId());
    }
    const auto found = globals.find(name);
    if (found == globals.end())
        return;
    const BaseObjVar* base = svfir->getBaseObject(found->second);
    s1Walk(base, node, "ext-global");
    NodeBS fields = svfir->getAllFieldsObjVars(base);
    fields.set(base->getId());
    for (NodeID id : fields)
        if (const auto* object = svfir->getObjVar(id))
            weakenMemoryCell(*object, AddressSet::bottom(), node);
    recordWalk(ensureState(node), *base, State::WeakWalk, fields);
}

void AbstractInterpretation::weakenSlotPointees(const ValVar* pointer, const ICFGNode* node)
{
    auto* pta = preAnalysis->getPointerAnalysis();
    const auto& slots = pta->getPts(pointer->getId());
    if (pta->containBlackHoleNode(slots))
    {
        weakenExternalPointees(pointer, node);
        return;
    }
    NodeBS destinations;
    bool all = false;
    for (NodeID id : slots)
    {
        if (svfir->isNullOrBlkObj(id) || !svfir->getObjVar(id))
            continue;
        const BaseObjVar* base = svfir->getBaseObject(id);
        NodeBS fields = svfir->getAllFieldsObjVars(base);
        fields.set(base->getId());
        for (NodeID field : fields)
        {
            const auto& points = pta->getPts(field);
            all |= pta->containBlackHoleNode(points);
            for (NodeID target : points)
                if (!svfir->isNullOrBlkObj(target))
                    destinations.set(target);
        }
    }
    if (all)
    {
        ++externalWritesToAllCells_;
        s1WalkAll(node, "ext-all-cells");
        for (const auto& [location, content] : ensureState(node).memoryLayout().cells())
            if (const auto* object = objectAt(location))
                if (!svfir->isNullOrBlkObj(object->getId()))
                    destinations.set(object->getId());
    }
    NodeBS cells;
    for (NodeID id : destinations)
    {
        const BaseObjVar* base = svfir->getBaseObject(id);
        s1Walk(base, node, "ext-write");
        cells |= svfir->getAllFieldsObjVars(base);
        cells.set(base->getId());
        cells.set(id);
    }
    for (NodeID id : cells)
        if (const auto* object = svfir->getObjVar(id))
            weakenMemoryCell(*object, AddressSet::bottom(), node);
    recordWeakWalks(destinations, node);
}

SVF::AddressSet AbstractInterpretation::interiorAddresses(const SVF::AddressSet& pointees)
{
    if (pointees.hasUnknownObject() || !pointees.isFinite())
        return AddressSet::top();
    AddressSet result = AddressSet::bottom();
    for (Location location : pointees)
    {
        if (location.isNull())
        {
            result.insert(location);
            continue;
        }
        const ObjVar* object = objectAt(location);
        if (!object || svfir->isBlkObj(object->getId()))
            return AddressSet::top();
        const BaseObjVar* base = svfir->getBaseObject(object->getId());
        // The result points at the fields the base has now (S1 census).
        s1Walk(base, nullptr, "interior");
        NodeBS fields = svfir->getAllFieldsObjVars(base);
        fields.set(base->getId());
        fields.set(object->getId());
        for (NodeID id : fields)
            if (const auto* field = svfir->getObjVar(id))
                result.insert(adapter_.location(*field));
    }
    return result;
}

void AbstractInterpretation::storeExternalAlias(const CallICFGNode* call, u32_t arg, s32_t source,
        s32_t flags, const ICFGNode* node)
{
    const ValVar* slot = call->getArgument(arg);
    AddressSet value = AddressSet::bottom();
    if (source >= 0)
        value.joinWith(interiorAddresses(getAddressSet(call->getArgument(source), node)));
    if (flags & ExternalArgWrite::Self)
    {
        // The new slot value lies inside the string the slot held before.
        const AddressSet slots = getAddressSet(slot, node);
        AddressSet current = AddressSet::bottom();
        if (slots.hasUnknownObject() || !slots.isFinite())
            current = AddressSet::top();
        else
        {
            State& state = ensureState(node);
            for (Location location : slots)
            {
                const ObjVar* object = location.isNull() ? nullptr : objectAt(location);
                if (!object)
                    continue;
                if (svfir->isBlkObj(object->getId()) ||
                        !state.memoryLayout().contains(adapter_.location(*object)))
                {
                    current = AddressSet::top();
                    break;
                }
                current.joinWith(state.addressSet(memoryVariable(*object, state)));
            }
        }
        value.joinWith(interiorAddresses(current));
    }
    // Keep the slot's addresses at the call as well. Re-running the call's
    // component installs the call state at this return node (resumeCall), so
    // the return state must cover it: a strong store of the interior alone
    // made memo-check replays grow the state (Room #2278 V1, consolcalculator).
    {
        const AddressSet slots = getAddressSet(slot, call);
        if (slots.isFinite() && !slots.hasUnknownObject() && hasAbsState(call))
        {
            State& before = ensureState(call);
            for (Location location : slots)
                if (const ObjVar* object = location.isNull() ? nullptr : objectAt(location))
                    if (before.memoryLayout().contains(adapter_.location(*object)))
                        value.joinWith(before.addressSet(memoryVariable(*object, before)));
        }
    }
    if (flags & ExternalArgWrite::MayBeNew)
        value.joinWith(blackHoleAddressSet());
    if (flags & ExternalArgWrite::MayBeNull)
        value.insert(Location::null());
    ++externalAliasStores_;
    if (std::getenv("AE_EXT_WRITE_DEBUG"))
    {
        const AddressSet slots = getAddressSet(slot, node);
        SVFUtil::errs() << "AE_EXT_ALIAS node=" << node->getId() << " slots_finite=" << slots.isFinite()
                        << " slots=" << (slots.isFinite() ? slots.size() : 0) << " value_finite=" << value.isFinite()
                        << " value=" << (value.isFinite() ? value.size() : 0) << " null=" << value.hasIntersection(AddressSet::singleton(Location::null())) << '\n';
    }
    storeValue(slot, getInterval(slot, node), value, node, slot->getType());
}

void AbstractInterpretation::storeValue(const ValVar* pointer,
                                        const SVF::Interval& interval,
                                        const SVF::AddressSet& addresses,
                                        const ICFGNode* node, const SVFType* accessType, u64_t alignment)
{
    State& denseState = ensureState(node);
    const SVF::AddressSet pointees = getAddressSet(pointer, node);
    NodeBS weakened;
    NodeBS writtenHeapCells;
    NodeBS walkedBases;
    // Normalize the same input at most once per coordinate type.
    std::vector<std::pair<Variable, State>> storedValues;
    const auto weakStore = [&](const ObjVar& object)
    {
        materializeWalkValue(object, denseState);
        const auto content = memoryVariable(object, denseState);
        auto source = std::find_if(storedValues.begin(), storedValues.end(), [&](const auto& value)
        {
            return value.first.type() == content.type();
        });
        if (source == storedValues.end())
        {
            source = storedValues.emplace(storedValues.end(), content, topState());
            assignMemoryValue(source->second, content, interval, addresses);
        }
        denseState.joinValueFrom(content, source->second, source->first);
        representWalkValue(object, denseState);
    };
    auto write = [&](SVF::Location location)
    {
        if (!denseState.memoryLayout().contains(location))
            return;
        const ObjVar* object = objectAt(location);
        if (!object || svfir->isNullOrBlkObj(object->getId()))
            return;
        const SVF::Variable content = memoryVariable(*object, denseState);
        const auto& cellInfo = staticMemoryCell(*object);
        const SVFType* cellType = accessCellType(*object, accessType, alignment);
        if (cellInfo.heapType)
        {
            // The scalar allocation has no byte partition for its modeled
            // slots. Update each representative that may alias the write.
            const bool exact = SVFIRAdapter::isCompatibleMemoryAccess(accessType, cellType);
            const auto* base = cellInfo.base;
            if (RelationalOptions::WalkMarkers())
                walkedBases.set(base->getId());
            s1Walk(base, node, "heap-alias");
            NodeBS aliases = svfir->getAllFieldsObjVars(base);
            aliases.set(base->getId());
            for (NodeID id : aliases)
                if (writtenHeapCells.test_and_set(id))
                    if (const auto* alias = svfir->getObjVar(id))
                    {
                        if (exact)
                        {
                            weakStore(*alias);
                            recordMemoryDefinition(*alias, node);
                        }
                        else
                            weakenMemoryCell(*alias, addresses, node);
                    }
            return;
        }
        const NodeBS overlapping = overlappingStoreCells(accessType, *object, cellType);
        if (!overlapping.empty())
        {
            if (RelationalOptions::WalkMarkers())
                walkedBases.set(cellInfo.base->getId());
            s1Walk(cellInfo.base, node, "store-range");
            for (NodeID id : overlapping)
                if (weakened.test_and_set(id))
                    if (const auto* affected = svfir->getObjVar(id))
                        weakenMemoryCell(*affected, addresses, node);
            return;
        }
        const auto cell = heapRecordLayouts_.find(cellInfo.base->getId());
        const auto* field = SVFUtil::dyn_cast<GepObjVar>(object);
        const bool aliasesFirstField = cell != heapRecordLayouts_.end() && cell->second &&
                                       (!field || field->getConstantFieldIdx() == 0);
        if (aliasesFirstField)
        {
            // Both modeled IDs denote the first member of this allocation.
            const BaseObjVar* base = cellInfo.base;
            s1Walk(base, node, "first-field");
            NodeBS aliases = svfir->getAllFieldsObjVars(base);
            aliases.set(base->getId());
            for (NodeID id : aliases)
                if (const auto* alias = svfir->getObjVar(id))
                {
                    const auto* member = SVFUtil::dyn_cast<GepObjVar>(alias);
                    if (member && member->getConstantFieldIdx() != 0)
                        continue;
                    if (accessType && !SVFIRAdapter::isCompatibleMemoryAccess(accessType, cellType))
                        weakenMemoryCell(*alias, addresses, node);
                    else
                    {
                        weakStore(*alias);
                        recordMemoryDefinition(*alias, node);
                    }
                }
            return;
        }
        if (accessType && !SVFIRAdapter::isCompatibleMemoryAccess(accessType, cellType))
        {
            weakenMemoryCell(*object, addresses, node);
            return;
        }
        if (canStrongStore(pointees, *object, denseState))
        {
            assignMemoryValue(denseState, content, interval, addresses);
            representWalkValue(*object, denseState);
            return;
        }
        // This cell may not be written (or may summarize several concrete
        // cells). Retain the unchanged alternative, including initialization
        // and address facets. Sequential weak writes overapproximate the
        // choice of one target; they do not assert that all targets changed.
        weakStore(*object);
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
        s1WalkAll(node, "store-unknown");
        for (const auto& [location, content] :
                denseState.memoryLayout().cells())
        {

            (void)content;
            if (RelationalOptions::WalkMarkers())
                if (const auto* object = objectAt(location); object && !svfir->isNullOrBlkObj(object->getId()))
                    walkedBases.set(staticMemoryCell(*object).base->getId());
            write(location);
        }
    }
    else
    {
        for (SVF::Location location : pointees.locations())
            write(location);
    }
    recordWeakWalks(walkedBases, node);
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
    const auto* cmp = SVFUtil::dyn_cast<CmpStmt>(*condition->getInEdges().begin());
    if (!cmp)
        return isSwitchBranchEdgeFeasible(edge, getInterval(condition, predecessor));
    if (const ValVar* operand = nullComparisonOperand(*cmp))
    {
        const AddressSet addresses = getAddressSet(operand, predecessor);
        const bool equal =
            (cmp->getPredicate() == CmpStmt::ICMP_EQ) ==
            (edge->getSuccessorCondValue() == 1);
        if (!addresses.isBottom() && !hasUnknownPointerAddress(addresses) &&
                refineNullComparison(addresses, equal).isBottom())
            return false;
    }
    SVF::Interval result = getInterval(condition, predecessor);
    result.meetWith(SVF::Interval::singleton(
                        SVF::Rational(edge->getSuccessorCondValue())));
    return !result.isBottom();
}

} // namespace SVF
