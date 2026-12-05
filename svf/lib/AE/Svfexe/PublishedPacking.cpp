//===- PublishedPacking.cpp -- Native entry to source packing policies ---===//
// SPDX-License-Identifier: AGPL-3.0-or-later
#include "AE/Svfexe/PublishedPacking.h"
#include "AE/Svfexe/RelationalOptions.h"
#include "AE/Svfexe/AbsExtAPI.h"
#include "AE/Svfexe/AEDetector.h"
#include "SVFValues/SVFVariables.h"
#include "AE/Svfexe/AbstractInterpretation.h"
#include "Util/SVFUtil.h"
#include "Util/Options.h"
#include <algorithm>
#include <cstdlib>
#include <tuple>

using namespace SVF;

namespace
{
// Use the independent native interval/Address state for reachability and
// memory locations. It shares the native PAG and the input entry policy.
class ImpactIntervals : public AbstractInterpretation
{
public:
    const std::vector<const CallICFGNode*>& context() const
    {
        return context_;
    }

protected:
    void handleFunCall(const CallICFGNode* site) override
    {
        context_.push_back(site);
        AbstractInterpretation::handleFunCall(site);
        context_.pop_back();
    }


    void handleExtCall(const CallICFGNode* call) override
    {
        const auto* function = call->getCalledFunction();
        if (function && (function->getName() == "svf_assert" ||
                         function->getName() == "svf_assert_eq"))
        {
            utils->checkpoints.erase(call);
            return;
        }
        AbstractInterpretation::handleExtCall(call);
    }

private:
    std::vector<const CallICFGNode*> context_;
};

using AccessKey = std::tuple<const ICFGNode*, const GepStmt*, const SVFVar*, const SVFVar*,
      const BaseObjVar*, const ObjVar*, std::vector<const CallICFGNode*>>;
using Accesses = std::map<AccessKey, BufOverflowDetector::RangeObservation>;

std::optional<LinearExpression> singleton(const Interval& interval)
{
    if (interval.isSingleton() && interval.lower().isFinite())
        return LinearExpression(interval.lower().value());
    return std::nullopt;
}

void addAccessQueries(PackingSource& source, const Accesses& accesses)
{
    const LinearExpression one(Rational(1));
    using Obligation = std::tuple<const ICFGNode*, const GepStmt*, const SVFVar*, const SVFVar*,
          const BaseObjVar*, std::vector<const CallICFGNode*>, std::string>;
    std::set<Obligation> emitted;
    for (const auto& [key, access] : accesses)
    {
        auto relative = singleton(access.relativeLastByte);
        if (access.gep)
        {
            const auto offset = source.byteOffsets.find(access.gep);
            if (offset != source.byteOffsets.end())
                relative = offset->second;
        }
        if (access.count)
        {
            const auto call = source.callCounts.find(access.node);
            if (call != source.callCounts.end())
            {
                const auto count = call->second.find(access.count);
                if (count != call->second.end())
                    relative = count->second - one;
            }
        }

        std::optional<LinearExpression> size;
        if (!access.allocation)
        {
            ++source.omissions["access_without_resolved_site"];
            if (RelationalOptions::DumpPacks())
                SVFUtil::outs() << "AE_IMPACT_ACCESS_MISSING " << access.node->getId() << " site=unknown"
                                << " reason=" << (access.gep ? "other" : "library_pointer") << '\n';
            continue;
        }
        if (access.allocation->isConstantByteSize())
            size = LinearExpression(Rational(access.allocation->getByteSizeOfObj()));
        else
        {
            const auto extent = source.extents.find(access.address);
            if (extent != source.extents.end())
                size = LinearExpression(extent->second);
        }

        std::vector<LinearExpression> bases;
        const auto offsets = source.baseOffsets.find(access.node);
        if (offsets != source.baseOffsets.end())
        {
            const auto found = offsets->second.find(access.pointer);
            if (found != offsets->second.end())
                for (const auto& alternative : found->second)
                    if (alternative.allocation == access.allocation->getId())
                        bases.push_back(alternative.offset);
        }
        if (bases.empty())
            if (const auto base = singleton(access.baseOffset))
                bases.push_back(*base);
        if (bases.empty())
            ++source.omissions["access_without_fixed_base_offset"];
        if (!relative)
            ++source.omissions["access_without_byte_expression"];
        if (!size)
            ++source.omissions["access_without_extent"];
        if (!relative || bases.empty() || !size)
        {
            if (RelationalOptions::DumpPacks())
                SVFUtil::outs() << "AE_IMPACT_ACCESS_MISSING " << access.node->getId()
                                << " site=" << access.allocation->getId()
                                << " reason=" << (!size ? "no_extent" : "no_offset_expression") << '\n';
            continue;
        }
        const auto& context = std::get<6>(key);
        for (const auto& base : bases)
        {
            auto expression = base + *relative - *size + one;
            if (emitted.emplace(access.node, access.gep, access.pointer, access.count, access.allocation,
                                context, expression.toString()).second)
            {
                if (RelationalOptions::DumpPacks())
                    SVFUtil::outs() << "AE_IMPACT_ACCESS " << access.node->getId()
                                    << " site=" << access.allocation->getId()
                                    << " kind=" << (access.gep ? "gep" : access.count ? "count" : "string") << '\n';
                source.queries.push_back({access.node, std::move(expression), context, access.pointer,
                                          access.gep, access.allocation->getId()});
            }
        }
    }
}

}

RelationPacking SVF::makePublishedPacks(const PackingSource* source, ICFG& cfg)
{
    if (!source)
    {
        SVFUtil::errs() << "ae: the selected packing requires source events from the frontend\n";
        std::exit(2);
    }
    RelationPacking packs;
    PackingSource expanded;
    const bool impact = RelationalOptions::Packing() == RelationalPackingPolicy::Impact;
    if (impact)
    {
        ImpactIntervals intervals;
        Accesses accesses;
        if (RelationalOptions::AllocSize() && Options::BufferOverflowCheck())
            intervals.addDetector(std::make_unique<BufOverflowDetector>(intervals,
                    [&](const BufOverflowDetector::RangeObservation& access)
        {
            const auto [item, fresh] = accesses.emplace(std::make_tuple(
                    access.node, access.gep, access.pointer, access.count, access.allocation, access.target,
                    intervals.context()), access);
            if (!fresh)
            {
                item->second.baseOffset.joinWith(access.baseOffset);
                item->second.relativeLastByte.joinWith(access.relativeLastByte);
            }
        }));
        intervals.runOnModule();
        if (RelationalOptions::AllocSize())
        {
            expanded = *source;
            addAccessQueries(expanded, accesses);
            source = &expanded;
        }
        packs = publishedImpactPacking(*source, cfg, intervals);
    }
    else
        packs = publishedDuetPacking(*source);

    SVFUtil::outs() << "AE_PACKING_SOURCE policy=" << (impact ? "impact" : "duet")
                    << " symbols=" << source->symbols.size() << " assignments=" << source->assignments.size()
                    << " assumes=" << source->assumes.size() << " queries=" << source->queries.size()
                    << " bound_call_edges=" << source->callBindings.size() << " extent_sites=" << source->extents.size()
                    << " recovered_fragments=" << source->recoveredFragments << '\n';
    for (const auto& [reason, count] : source->omissions)
        SVFUtil::outs() << "AE_PACKING_SOURCE_OMISSION " << reason << '=' << count << '\n';

    RelationPacking native;
    std::size_t coordinates = 0, largest = 0;
    for (std::size_t index = 0; index < packs.size(); ++index)
    {
        if (RelationalOptions::DumpPacks())
        {
            SVFUtil::outs() << "AE_RELATIONAL_SOURCE_PACK " << index << ':';
            for (Variable variable : packs[index])
                SVFUtil::outs() << " " << source->symbols.at(variable).name << "#" << variable.id();
            SVFUtil::outs() << '\n';
        }
        if (packs[index].size() < 2)
            continue;
        std::set<Variable> runtime;
        for (Variable variable : packs[index])
            if (source->symbols.at(variable).integer)
            {
                const auto promoted = source->promotedCoordinates.find(variable);
                if (promoted == source->promotedCoordinates.end())
                    runtime.insert(variable);
                else
                    runtime.insert(promoted->second.begin(), promoted->second.end());
            }
        std::vector<Variable> numeric(runtime.begin(), runtime.end());
        if (numeric.size() < 2)
            continue;
        if (RelationalOptions::DumpPacks())
        {
            SVFUtil::outs() << "AE_RELATIONAL_PACK " << native.size() << ':';
            for (Variable variable : numeric)
                SVFUtil::outs() << " v" << variable.id();
            SVFUtil::outs() << '\n';
        }
        largest = std::max(largest, numeric.size());
        coordinates += numeric.size();
        native.push_back(std::move(numeric));
    }
    SVFUtil::outs() << "AE_RELATIONAL_PACKS packs=" << native.size() << " coordinates=" << coordinates
                    << " largest=" << largest << " policy=" << (impact ? "impact" : "duet")
                    << " source_packs=" << packs.size() << '\n';
    return native;
}
