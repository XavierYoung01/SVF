//===- PublishedPacking.cpp -- Native entry to source packing policies ---===//
// SPDX-License-Identifier: AGPL-3.0-or-later
#include "AE/Svfexe/PublishedPacking.h"
#include "AE/Svfexe/RelationalOptions.h"
#include "AE/Svfexe/AbsExtAPI.h"
#include "AE/Svfexe/AbstractInterpretation.h"
#include "Util/SVFUtil.h"
#include <algorithm>
#include <cstdlib>

using namespace SVF;

namespace
{
// Use the independent native interval/Address state for reachability and
// memory locations. It shares the native PAG and the input entry policy.
class ImpactIntervals : public AbstractInterpretation
{
protected:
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
};
}

RelationPacking SVF::makePublishedPacks(const PackingSource* source, ICFG& cfg)
{
    if (!source)
    {
        SVFUtil::errs() << "ae: the selected packing requires source events from the frontend\n";
        std::exit(2);
    }
    RelationPacking packs;
    const bool impact = RelationalOptions::Packing() == RelationalPackingPolicy::Impact;
    if (impact)
    {
        ImpactIntervals intervals;
        intervals.runOnModule();
        packs = publishedImpactPacking(*source, cfg, intervals);
    }
    else
        packs = publishedDuetPacking(*source);

    SVFUtil::outs() << "AE_PACKING_SOURCE policy=" << (impact ? "impact" : "duet")
                    << " symbols=" << source->symbols.size() << " assignments=" << source->assignments.size()
                    << " assumes=" << source->assumes.size() << " queries=" << source->queries.size() << '\n';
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
        std::vector<Variable> numeric;
        for (Variable variable : packs[index])
            if (source->symbols.at(variable).integer)
                numeric.push_back(variable);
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
