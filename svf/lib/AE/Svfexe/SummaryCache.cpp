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
    "Answer a function activation from an earlier one in the same calling context "
    "when every analysis cell it reads is unchanged (exact; replays its queries)",
    false);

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

std::vector<std::pair<const char*, std::size_t>> Journal::changedCells() const
{
    std::vector<std::pair<const char*, std::size_t>> changes;
    for (const auto* table : frames_.back().touched)
    {
        const auto count = table->changedCells(level());
        if (count)
            changes.emplace_back(table->name(), count);
    }
    return changes;
}

std::size_t Cache::KeyHash::operator()(const Key& key) const
{
    std::size_t hash = std::hash<const void*>{}(key.first);
    for (const CallICFGNode* call : key.second)
        hash = hash * 1000003u ^ std::hash<const void*>{}(call);
    return hash;
}

void Cache::beginPass(bool enabled)
{
    buckets_.clear();
    requests_.clear();
    retainedBytes_ = budgetDrops_ = 0;
    clock_ = 0;
    functions_.clear();
    blockers_.clear();
    lookups_ = hits_ = stored_ = evicted_ = poisoned_ = generationChanged_ = 0;
    compared_ = verified_ = mismatches_ = 0;
    enabled_ = enabled && SummaryCacheOption();
    const char* verify = std::getenv("AE_SUMMARY_VERIFY");
    verify_ = enabled_ && verify && *verify && std::string(verify) != "0";
    Journal::get().setSignatures(verify_);
    if (const char* ways = std::getenv("AE_SUMMARY_WAYS"))
        ways_ = std::max<std::size_t>(1, std::strtoul(ways, nullptr, 10));
}

std::size_t Cache::request(const Key& key)
{
    ++functions_[key.first->getFun()].requests;
    return ++requests_[key];
}

std::shared_ptr<Entry> Cache::lookup(const Key& key, std::uint64_t generation)
{
    const auto bucket = buckets_.find(key);
    if (bucket == buckets_.end())
        return nullptr;
    ++lookups_;
    auto& entries = bucket->second;
    for (std::size_t index = 0; index < entries.size(); ++index)
    {
        Entry& entry = *entries[index];
        if (entry.generation != generation)
            continue;
        ++compared_;
        bool matches = true;
        for (const auto& part : entry.parts)
            if (!part->matches())
            {
                matches = false;
                ++blockers_[part->table()->name()];
                break;
            }
        if (!matches)
            continue;
        // Most recently used first.
        std::rotate(entries.begin(), entries.begin() + index, entries.begin() + index + 1);
        entries.front()->age = ++clock_;
        return entries.front();
    }
    return nullptr;
}

void Cache::replay(Entry& entry, const FunObjVar* fun)
{
    for (const auto& part : entry.parts)
        part->noteInputs();
    for (const auto& part : entry.parts)
        part->apply();
    Journal& journal = Journal::get();
    for (const auto& effect : entry.effects)
        journal.replayEffect(effect);
    journal.noteActivation(fun);
    FunctionCounters& counters = functions_[fun];
    ++counters.hits;
    for (const auto& [nested, count] : entry.activations)
    {
        functions_[nested].covered += count;
        journal.noteActivation(nested, count);
    }
    ++entry.hits;
    ++hits_;
}

void Cache::store(const Key& key, std::unique_ptr<Entry> entry)
{
    // Estimate retained payload, charging shared payload to each summary.
    // The limit is an admission policy, independent of the exact match test.
    entry->estimatedBytes = sizeof(Entry) + entry->effects.size() * 128;
    for (const auto& part : entry->parts)
        entry->estimatedBytes += part->estimatedBytes();
    if (entry->estimatedBytes > retentionBudget_)
    {
        ++budgetDrops_;
        return;
    }
    auto& entries = buckets_[key];
    // Drop entries of an older generation; they can no longer match.
    entries.erase(std::remove_if(entries.begin(), entries.end(),
                                 [&](const auto& old)
    {
        if (old->generation == entry->generation)
            return false;
        retainedBytes_ -= old->estimatedBytes;
        return true;
    }), entries.end());
    retainedBytes_ += entry->estimatedBytes;
    entry->age = ++clock_;
    entries.insert(entries.begin(), std::move(entry));
    if (entries.size() > ways_)
    {
        retainedBytes_ -= entries.back()->estimatedBytes;
        entries.pop_back();
        ++evicted_;
    }
    while (retainedBytes_ > retentionBudget_)
    {
        auto oldest = buckets_.end();
        for (auto bucket = buckets_.begin(); bucket != buckets_.end(); ++bucket)
            if (!bucket->second.empty() && (oldest == buckets_.end() ||
                    bucket->second.back()->age < oldest->second.back()->age))
                oldest = bucket;
        retainedBytes_ -= oldest->second.back()->estimatedBytes;
        oldest->second.pop_back();
        if (oldest->second.empty())
            buckets_.erase(oldest);
        ++evicted_;
    }
    ++functions_[key.first->getFun()].recorded;
    ++stored_;
}

void Cache::verify(const FunObjVar* fun, const Entry& stored, const Entry& fresh)
{
    ++verified_;
    ++functions_[fun].verified;
    std::string why;
    bool same = stored.parts.size() == fresh.parts.size();
    if (!same)
        why = "tables " + std::to_string(stored.parts.size()) + " vs " + std::to_string(fresh.parts.size());
    for (std::size_t index = 0; same && index < stored.parts.size(); ++index)
    {
        const PartBase& mine = *stored.parts[index];
        const PartBase* theirs = nullptr;
        for (const auto& part : fresh.parts)
            if (part->table() == mine.table())
                theirs = part.get();
        if (!theirs)
        {
            same = false;
            why = std::string("table ") + mine.table()->name() + " missing";
        }
        else
            same = mine.sameAs(*theirs, why);
    }
    if (same && stored.effects.size() != fresh.effects.size())
    {
        same = false;
        why = "effects " + std::to_string(stored.effects.size()) + " vs " +
              std::to_string(fresh.effects.size());
    }
    for (std::size_t index = 0; same && index < stored.effects.size(); ++index)
        if (stored.effects[index]->signature != fresh.effects[index]->signature)
        {
            same = false;
            why = "effect " + std::to_string(index);
        }
    if (!same && mismatches_++ < 20)
        SVFUtil::outs() << "AE_SUMMARY_MISMATCH fun=" << fun->getName() << " " << why << '\n';
}

void Cache::endPass(const char* label)
{
    if (!enabled_)
        return;
    std::uint64_t requests = 0, covered = 0, inputs = 0, outputs = 0, effects = 0, entries = 0;
    for (const auto& [fun, counters] : functions_)
    {
        requests += counters.requests;
        covered += counters.covered;
    }
    for (const auto& [key, bucket] : buckets_)
        for (const auto& entry : bucket)
        {
            ++entries;
            effects += entry->effects.size();
            for (const auto& part : entry->parts)
            {
                inputs += part->inputs();
                outputs += part->outputs();
            }
        }
    // A covered activation ran inside a stored activation that was answered,
    // so the uncached engine would have run it too.
    const std::uint64_t uncached = requests + covered;
    const auto percent = [](std::uint64_t part, std::uint64_t whole)
    {
        std::ostringstream text;
        text << std::fixed << std::setprecision(1) << (whole ? 100.0 * part / whole : 0.0);
        return text.str();
    };
    SVFUtil::outs() << "AE_SUMMARY_CACHE pass=" << label << " uncached_activations=" << uncached
                    << " requests=" << requests << " hits=" << hits_ << " covered=" << covered
                    << " answered_pct=" << percent(hits_ + covered, uncached)
                    << " lookups=" << lookups_ << " compared=" << compared_ << " stored=" << stored_
                    << " evicted=" << evicted_ << " poisoned=" << poisoned_
                    << " generation_changed=" << generationChanged_ << " entries=" << entries
                    << " inputs=" << inputs << " outputs=" << outputs << " effects=" << effects
                    << " estimated_bytes=" << retainedBytes_ << " budget_drops=" << budgetDrops_
                    << " verified=" << verified_ << " mismatches=" << mismatches_ << '\n';
    SVFUtil::outs() << "AE_SUMMARY_BLOCKERS pass=" << label;
    for (const auto& [table, count] : blockers_)
        SVFUtil::outs() << ' ' << table << '=' << count;
    SVFUtil::outs() << '\n';
    std::vector<std::pair<std::uint64_t, const FunObjVar*>> order;
    for (const auto& [fun, counters] : functions_)
        order.emplace_back(counters.requests + counters.covered, fun);
    std::sort(order.begin(), order.end(), [](const auto& left, const auto& right)
    {
        return left.first != right.first ? left.first > right.first
               : left.second->getName() < right.second->getName();
    });
    std::size_t shown = 0;
    for (const auto& [total, fun] : order)
    {
        if (shown++ == 25)
            break;
        const FunctionCounters& counters = functions_.at(fun);
        SVFUtil::outs() << "AE_SUMMARY_FUNCTION pass=" << label << " fun=" << fun->getName()
                        << " uncached_activations=" << total << " requests=" << counters.requests
                        << " hits=" << counters.hits << " covered=" << counters.covered
                        << " answered_pct=" << percent(counters.hits + counters.covered, total)
                        << " recorded=" << counters.recorded << " verified=" << counters.verified << '\n';
    }
    buckets_.clear();
}

} // namespace summary
} // namespace SVF
