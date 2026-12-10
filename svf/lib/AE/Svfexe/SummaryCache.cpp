//===- SummaryCache.cpp -- Exact summaries of function activations ------===//
// SPDX-License-Identifier: AGPL-3.0-or-later
#include "AE/Svfexe/SummaryCache.h"

#include "Graphs/ICFG.h"
#include "SVFValues/SVFVariables.h"
#include "Util/CommandLine.h"
#include "Util/SVFUtil.h"

#include <cstdlib>
#include <iomanip>
#include <sstream>

namespace SVF
{
namespace summary
{

static const Option<bool> SummaryCacheOption(
    "ae-summary-cache",
    "Removed (Room #4724): the activation summary cache; accepted only as false for old command lines",
    false);

bool summaryCacheRequested()
{
    return SummaryCacheOption();
}

std::unique_ptr<Entry> Journal::pop(bool capture)
{
    Frame& frame = frames_.back();
    const std::size_t top = frames_.size() - 1;
    std::unique_ptr<Entry> entry;
    if (capture && !frame.poisoned)
    {
        entry = std::make_unique<Entry>();
        for (const TableBase* table : frame.touched)
            entry->parts.push_back(table->capture(top));
        // Cheap and selective tables first; a mismatch usually shows early.
        std::stable_sort(entry->parts.begin(), entry->parts.end(),
                         [](const auto& left, const auto& right)
        {
            return left->table()->priority() < right->table()->priority();
        });
        entry->effects = frame.effects;
        entry->activations.assign(frame.activations.begin(), frame.activations.end());
    }
    for (const TableBase* table : frame.touched)
        table->mergeDown(top);
    if (top > 0)
    {
        Frame& outer = frames_[top - 1];
        outer.poisoned |= frame.poisoned;
        outer.newOutcome |= frame.newOutcome;
        for (auto& effect : frame.effects)
            outer.effects.push_back(std::move(effect));
        for (const auto& [fun, count] : frame.activations)
            outer.activations[fun] += count;
    }
    checks_ -= frame.checking;
    frames_.pop_back();
    recording_ = !frames_.empty();
    return entry;
}

std::vector<CellChanges> Journal::changedCells() const
{
    std::vector<CellChanges> changes;
    for (const auto* table : frames_.back().touched)
    {
        const auto change = table->changedCells(level());
        if (change.changed)
            changes.push_back(change);
    }
    return changes;
}

} // namespace summary
} // namespace SVF
