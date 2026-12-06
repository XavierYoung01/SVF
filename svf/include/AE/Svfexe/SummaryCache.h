//===- SummaryCache.h -- Exact summaries of function activations --------===//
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
// An activation (one handleFunction call) is a deterministic function of the
// analysis cells it reads. The interpreter warm-starts every activation from
// the states its earlier activations left behind, so the entry state alone
// does not determine the result. Instead, every mutable analysis table is a
// journaled table: while an activation is recorded, each cell it reads before
// writing is an input, and each cell it writes is an output. A later
// activation of the same function in the same calling context whose inputs
// are all equal to the current cell values is answered by writing the stored
// outputs and replaying the recorded effects (query-ledger rows, detector
// reports and range observations) in their original order.
//
//===----------------------------------------------------------------------===//

#ifndef SVF_AE_SUMMARY_CACHE_H
#define SVF_AE_SUMMARY_CACHE_H

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <functional>
#include <map>
#include <memory>
#include <mutex>
#include <optional>
#include <string>
#include <type_traits>
#include <unordered_map>
#include <utility>
#include <vector>

#include "AE/Svfexe/ParallelRuntime.h"

namespace SVF
{
class CallICFGNode;
class ICFGNode;
class FunObjVar;

namespace summary
{

class TableBase;
class PartBase;
struct Entry;

/// One replayable side effect outside the journaled tables.
struct Effect
{
    std::function<void()> run;
    std::uint64_t signature = 0; ///< Set only when verifying.
};
using SharedEffect = std::shared_ptr<const Effect>;

/// Recording frames of the activations being summarised (innermost last).
class Journal
{
public:
    struct Frame
    {
        std::uint64_t id = 0;
        std::vector<TableBase*> touched;
        std::vector<SharedEffect> effects;
        /// Activations run or covered in this frame, by function.
        std::map<const FunObjVar*, std::uint64_t> activations;
        bool poisoned = false;
    };

    static Journal& get()
    {
        static Journal journal;
        return journal;
    }

    static bool recording()
    {
        return recording_;
    }
    std::size_t level() const
    {
        return frames_.size() - 1;
    }
    std::uint64_t frameId(std::size_t level) const
    {
        return frames_[level].id;
    }
    Frame& frame(std::size_t level)
    {
        return frames_[level];
    }
    std::uint64_t nextSequence()
    {
        return ++sequence_;
    }

    void push()
    {
        frames_.emplace_back();
        frames_.back().id = ++nextId_;
        recording_ = true;
    }
    /// Pop the top frame. With capture, return its inputs, outputs and effects.
    std::unique_ptr<Entry> pop(bool capture);

    /// A whole-table read or write: the activation cannot be summarised.
    static void poison()
    {
        if (recording())
            get().frames_.back().poisoned = true;
    }

    bool signatures() const
    {
        return signatures_;
    }
    void setSignatures(bool on)
    {
        signatures_ = on;
    }

    /// Record an effect in the top frame (suppressed inside another effect).
    template <typename Run, typename Signature>
    static void effect(Run&& run, Signature&& signature)
    {
        if (!recording())
            return;
        auto& journal = get();
        if (journal.suppress_ > 0)
            return;
        journal.frames_.back().effects.push_back(
            std::make_shared<const Effect>(Effect{
                std::forward<Run>(run), journal.signatures_ ? signature() : 0}));
    }

    void replayEffect(const SharedEffect& effect)
    {
        if (recording())
            frames_.back().effects.push_back(effect);
        Quiet quiet;
        effect->run();
    }

    void noteActivation(const FunObjVar* fun, std::uint64_t count = 1)
    {
        if (recording())
            frames_.back().activations[fun] += count;
    }

    /// While alive, effects nested in an effect are not recorded separately.
    class Quiet
    {
    public:
        Quiet() : journal_(recording() ? &Journal::get() : nullptr)
        {
            if (journal_)
                ++journal_->suppress_;
        }
        ~Quiet()
        {
            if (journal_)
                --journal_->suppress_;
        }
        Quiet(const Quiet&) = delete;
        Quiet& operator=(const Quiet&) = delete;

    private:
        Journal* journal_;
    };

private:
    // The analysis and its journal are single-threaded.
    static inline bool recording_ = false;
    std::vector<Frame> frames_;
    std::uint64_t nextId_ = 0;
    std::uint64_t sequence_ = 0;
    int suppress_ = 0;
    bool signatures_ = false;
};

/// The summary part of one journaled table.
class PartBase
{
public:
    virtual ~PartBase() = default;
    virtual const TableBase* table() const = 0;
    /// Every stored input equals the current cell value.
    virtual bool matches() const = 0;
    /// Register the inputs as reads of the enclosing recorded activation.
    virtual void noteInputs() const = 0;
    /// Write the stored outputs (through the journal).
    virtual void apply() const = 0;
    /// Verify mode: same inputs and outputs as a fresh recording.
    virtual bool sameAs(const PartBase& other, std::string& why) const = 0;
    virtual std::size_t inputs() const = 0;
    virtual std::size_t outputs() const = 0;
    virtual std::size_t estimatedBytes() const = 0;
};

class TableBase
{
public:
    explicit TableBase(const char* name, int priority) : name_(name), priority_(priority) {}
    virtual ~TableBase() = default;
    TableBase(const TableBase&) = delete;
    TableBase& operator=(const TableBase&) = delete;
    const char* name() const
    {
        return name_;
    }
    int priority() const
    {
        return priority_;
    }
    virtual std::unique_ptr<PartBase> capture(std::size_t level) const = 0;
    /// Move the log at level into level - 1 (or drop it at level 0).
    virtual void mergeDown(std::size_t level) const = 0;

private:
    const char* name_;
    int priority_;
};

/// A cached summary: inputs and outputs per table, then the effects.
struct Entry
{
    std::uint64_t generation = 0;
    std::vector<std::unique_ptr<PartBase>> parts;
    std::vector<SharedEffect> effects;
    std::vector<std::pair<const FunObjVar*, std::uint64_t>> activations;
    std::uint64_t hits = 0;
    std::uint64_t age = 0;
    std::size_t estimatedBytes = 0;
};

struct DefaultEqual
{
    template <typename T>
    bool operator()(const T& left, const T& right) const
    {
        return left == right;
    }
};

template <typename Policy, typename Value, typename = void>
struct RetentionCost
{
    static std::size_t of(const Value&)
    {
        return sizeof(Value) + 128;
    }
};

template <typename Policy, typename Value>
struct RetentionCost<Policy, Value, std::void_t<decltype(Policy::retentionCost(
    std::declval<const Value&>()))>>
{
    static std::size_t of(const Value& value)
    {
        return Policy::retentionCost(value);
    }
};

template <typename Map, typename = void>
struct LogHash
{
    using type = std::hash<typename Map::key_type>;
};
template <typename Map>
struct LogHash<Map, std::void_t<typename Map::hasher>>
{
    using type = typename Map::hasher;
};

/// Journal bookkeeping for one table, keyed like the table. Derived supplies
/// current(key) -> optional value and store(key, optional value).
/// An equality that may hide a difference in representation (Reviewer's
/// condition (a)): during a parallel phase such a table accepts a read only if
/// it still resolves to the same version.
template <typename Equal, typename = void>
struct ParSameVersion : std::false_type
{
};
template <typename Equal>
struct ParSameVersion<Equal, std::void_t<decltype(Equal::parSameVersion)>>
    : std::integral_constant<bool, Equal::parSameVersion>
{
};

template <typename Derived, typename Key, typename Value, typename Hash, typename Equal>
class JournalCore : public TableBase, public par::TableHandle
{
public:
    JournalCore(const char* name, int priority) : TableBase(name, priority)
    {
        par::registerTable(this);
    }
    ~JournalCore() override
    {
        par::unregisterTable(this);
    }

protected:
    struct Record
    {
        bool readFirst = false;
        bool written = false;
        std::uint64_t sequence = 0;
        std::shared_ptr<const std::optional<Value>> before;
    };
    using Log = std::unordered_map<Key, Record, Hash>;
    struct Level
    {
        std::uint64_t frame = 0;
        Log log;
    };

    const Derived& self() const
    {
        return static_cast<const Derived&>(*this);
    }

    /// The log of the frame at level; created (and registered) on first use.
    Log& logAt(std::size_t level) const
    {
        Journal& journal = Journal::get();
        if (levels_.size() <= level)
            levels_.resize(level + 1);
        Level& entry = levels_[level];
        if (entry.frame != journal.frameId(level))
        {
            entry.log.clear();
            entry.frame = journal.frameId(level);
            journal.frame(level).touched.push_back(const_cast<JournalCore*>(this));
        }
        return entry.log;
    }

    Log* existingLog(std::size_t level) const
    {
        if (levels_.size() <= level || levels_[level].frame != Journal::get().frameId(level))
            return nullptr;
        return &levels_[level].log;
    }

    std::shared_ptr<const std::optional<Value>> snapshot(const Key& key) const
    {
        return std::make_shared<const std::optional<Value>>(self().current(key));
    }

    /// A read of a cell: an input unless the frame wrote it first.
    void noteRead(const Key& key) const
    {
        if (!Journal::recording())
            return;
        Journal& journal = Journal::get();
        Log& log = logAt(journal.level());
        if (log.find(key) == log.end())
            log.emplace(key, Record{true, false, journal.nextSequence(), nullptr});
    }

    /// A write of a cell. A frame that read the cell first keeps its value
    /// before this write as its input.
    void noteWrite(const Key& key) const
    {
        if (!Journal::recording())
            return;
        Journal& journal = Journal::get();
        const std::size_t top = journal.level();
        Log& log = logAt(top);
        auto found = log.find(key);
        std::shared_ptr<const std::optional<Value>> before;
        if (found == log.end())
            log.emplace(key, Record{false, true, journal.nextSequence(), nullptr});
        else if (!found->second.written)
        {
            if (found->second.readFirst)
                found->second.before = before = snapshot(key);
            found->second.written = true;
        }
        else
            return;
        // Enclosing frames that read the cell but have not written it.
        for (std::size_t level = top; level-- > 0;)
        {
            Log* outer = existingLog(level);
            if (!outer)
                continue;
            auto record = outer->find(key);
            if (record == outer->end())
                continue;
            if (record->second.written)
                break;
            if (record->second.readFirst)
            {
                if (!before)
                    before = snapshot(key);
                record->second.before = before;
            }
            record->second.written = true;
        }
    }

    void noteTouch(const Key& key) const
    {
        if (!Journal::recording())
            return;
        noteRead(key);
        noteWrite(key);
    }

public:
    class Part final : public PartBase
    {
    public:
        explicit Part(const Derived& table) : table_(table) {}
        const TableBase* table() const override
        {
            return &table_;
        }
        bool matches() const override
        {
            for (const auto& [key, value] : inputs_)
                if (!table_.matchesCurrent(key, value))
                    return false;
            return true;
        }
        void noteInputs() const override
        {
            for (const auto& input : inputs_)
                table_.noteRead(input.first);
        }
        void apply() const override
        {
            for (const auto& [key, value] : outputs_)
            {
                table_.noteWrite(key);
                const_cast<Derived&>(table_).store(key, value);
            }
        }
        bool sameAs(const PartBase& other, std::string& why) const override
        {
            const auto& fresh = static_cast<const Part&>(other);
            const auto same = [&](const auto& mine, const auto& theirs, const char* what)
            {
                if (mine.size() != theirs.size())
                {
                    why = std::string(table_.name()) + " " + what + " count " +
                          std::to_string(mine.size()) + " vs " + std::to_string(theirs.size());
                    return false;
                }
                std::unordered_map<Key, const std::optional<Value>*, Hash> index;
                for (const auto& [key, value] : theirs)
                    index.emplace(key, &value);
                for (const auto& [key, value] : mine)
                {
                    const auto it = index.find(key);
                    if (it == index.end() || !equal(value, *it->second))
                    {
                        why = std::string(table_.name()) + " " + what +
                              (it == index.end() ? " key" : " value");
                        return false;
                    }
                }
                return true;
            };
            return same(inputs_, fresh.inputs_, "inputs") && same(outputs_, fresh.outputs_, "outputs");
        }
        std::size_t inputs() const override
        {
            return inputs_.size();
        }
        std::size_t outputs() const override
        {
            return outputs_.size();
        }
        std::size_t estimatedBytes() const override
        {
            const auto cost = [](const auto& cells)
            {
                std::size_t total = 0;
                for (const auto& [key, value] : cells)
                    total += sizeof(key) + (value ? RetentionCost<Equal, Value>::of(*value)
                                                 : sizeof(Value));
                return total;
            };
            return cost(inputs_) + cost(outputs_);
        }

    private:
        friend class JournalCore;
        static bool equal(const std::optional<Value>& left, const std::optional<Value>& right)
        {
            if (left.has_value() != right.has_value())
                return false;
            return !left || Equal{}(*left, *right);
        }
        const Derived& table_;
        std::vector<std::pair<Key, std::optional<Value>>> inputs_;
        std::vector<std::pair<Key, std::optional<Value>>> outputs_;
    };

    std::unique_ptr<PartBase> capture(std::size_t level) const override
    {
        auto part = std::make_unique<Part>(self());
        Log* log = existingLog(level);
        if (!log)
            return part;
        std::vector<std::pair<std::uint64_t, const Key*>> order;
        order.reserve(log->size());
        for (const auto& [key, record] : *log)
            if (record.readFirst)
                order.emplace_back(record.sequence, &key);
        std::sort(order.begin(), order.end(),
                  [](const auto& left, const auto& right)
        {
            return left.first < right.first;
        });
        part->inputs_.reserve(order.size());
        for (const auto& [sequence, key] : order)
        {
            const Record& record = log->at(*key);
            part->inputs_.emplace_back(*key, record.written ? *record.before : self().current(*key));
        }
        for (const auto& [key, record] : *log)
            if (record.written)
                part->outputs_.emplace_back(key, self().current(key));
        return part;
    }

    void mergeDown(std::size_t level) const override
    {
        Log* log = existingLog(level);
        if (!log)
            return;
        if (level > 0)
        {
            Log& outer = logAt(level - 1);
            for (auto& [key, record] : *log)
                outer.emplace(key, std::move(record));
        }
        log->clear();
        levels_[level].frame = 0;
    }

private:
    mutable std::vector<Level> levels_;

    // ---- Parallel phase (ParallelRuntime.h, DESIGN.md §6b) ----------------
    // During a phase the table itself (the derived class's container) is
    // frozen. Writes become versions at positions; an event reads through its
    // own view, and every read of a key it has not written is logged with the
    // version it resolved to. At the end of the phase the latest version of
    // every key is written back.
protected:
    using ValuePtr = std::shared_ptr<const std::optional<Value>>;
    struct ParVersion
    {
        par::PosPtr pos;
        ValuePtr value;
        const par::Event* writer;
        std::uint32_t attempt;
    };
    struct ParCell
    {
        std::vector<ParVersion> versions;
        std::uint64_t stamp = 0;
    };
    struct ParStripe
    {
        std::mutex mutex;
        std::unordered_map<Key, ParCell, Hash> cells;
    };
    static constexpr std::size_t parStripes = 64;
    mutable std::unique_ptr<ParStripe[]> stripes_;

    struct ParKnown
    {
        bool loaded = false;
        bool written = false;
        bool touched = false;
        bool readBase = false;
        ValuePtr read;
    };
    struct ParRead
    {
        Key key;
        par::PosPtr at;
        ValuePtr value;      ///< null: read the frozen table
        par::PosPtr version; ///< position of the version read (null: frozen table)
        std::uint64_t stamp;
    };
    struct ParPublished
    {
        Key key;
        par::PosPtr pos;
        const par::Event* writer;
        std::uint32_t attempt;
    };

public:
    class ParState;

protected:
    ParStripe& parStripe(const Key& key) const
    {
        std::size_t hash = Hash{}(key);
        hash ^= hash >> 17;
        hash *= 0x9e3779b97f4a7c15ULL;
        return stripes_[(hash >> 32) % parStripes];
    }

    /// The running event's state for this table, or null outside events.
    ParState* parState() const
    {
        if (!par::active())
            return nullptr;
        par::Event* event = par::current();
        if (!event)
        {
            par::noteBypass();
            return nullptr;
        }
        return static_cast<ParState*>(&par::state(*event, *this));
    }

    static bool sameValue(const std::optional<Value>& left, const std::optional<Value>& right)
    {
        if (left.has_value() != right.has_value())
            return false;
        return !left || Equal{}(*left, *right);
    }

    /// Load key into the view and log the read (once per segment).
    void parLoad(ParState& state, const Key& key) const
    {
        ParKnown& known = state.known[key];
        if (known.loaded || known.written)
            return;
        const par::PosPtr& at = par::current()->segment;
        ValuePtr value;
        par::PosPtr version;
        std::uint64_t stamp = 0;
        {
            ParStripe& stripe = parStripe(key);
            std::lock_guard<std::mutex> lock(stripe.mutex);
            auto cell = stripe.cells.find(key);
            if (cell != stripe.cells.end())
            {
                stamp = cell->second.stamp;
                const auto& versions = cell->second.versions;
                for (auto it = versions.rbegin(); it != versions.rend(); ++it)
                    if (par::compare(*it->pos, *at) < 0)
                    {
                        value = it->value;
                        version = it->pos;
                        break;
                    }
            }
        }
        if (value)
            Derived::viewPut(state.view, key, *value);
        else
            self().copyBase(state.view, key);
        known.loaded = true;
        known.readBase = !value;
        known.read = value;
        // A version inside the reading event was committed into it before
        // this segment opened; only reads that resolve outside are checked.
        if (!version || !par::within(*version, *par::current()->pos))
            parLog(state, ParRead{key, at, std::move(value), std::move(version), stamp});
    }
    /// Every outside read of a key inside one event must resolve to the same
    /// version, so a second read of the same version is not logged again.
    static void parLog(ParState& state, ParRead&& read)
    {
        auto [entry, fresh] = state.logIndex.try_emplace(read.key, state.log.size());
        if (!fresh)
        {
            const ParRead& first = state.log[entry->second];
            if (first.version == read.version && first.value == read.value)
                return;
        }
        state.log.push_back(std::move(read));
    }
    void parWrite(ParState& state, const Key& key) const
    {
        state.known[key].written = true;
    }
    void parTouch(ParState& state, const Key& key) const
    {
        parLoad(state, key);
        state.known[key].touched = true;
    }

    void parPublish(ParState& state, const par::Event& event, const par::PosPtr& pos) const
    {
        for (auto& [key, known] : state.known)
        {
            if (!known.written && !known.touched)
                continue;
            std::optional<Value> now = Derived::viewTake(state.view, key);
            if (!known.written && !ParSameVersion<Equal>::value)
            {
                const bool same = known.readBase ? self().matchesCurrent(key, now)
                                  : sameValue(*known.read, now);
                if (same)
                    continue;
            }
            auto value = std::make_shared<const std::optional<Value>>(std::move(now));
            ParStripe& stripe = parStripe(key);
            {
                std::lock_guard<std::mutex> lock(stripe.mutex);
                ParCell& cell = stripe.cells[key];
                auto at = std::upper_bound(cell.versions.begin(), cell.versions.end(), *pos,
                                           [](const par::Pos& p, const ParVersion& v)
                {
                    return par::compare(p, *v.pos) < 0;
                });
                cell.versions.insert(at, ParVersion{pos, std::move(value), &event, event.attempt});
                ++cell.stamp;
                // The event's older version of key is dead: every reader
                // before pos inside the event has finished, and a reader
                // outside it that used the older one fails its check.
                auto [entry, fresh] = state.publishedIndex.try_emplace(key, state.published.size());
                if (!fresh)
                {
                    const ParPublished& old = state.published[entry->second];
                    for (auto it = cell.versions.begin(); it != cell.versions.end(); ++it)
                        if (it->pos == old.pos)
                        {
                            cell.versions.erase(it);
                            break;
                        }
                    state.published[entry->second] = ParPublished{key, pos, &event, event.attempt};
                    continue;
                }
            }
            state.published.push_back(ParPublished{key, pos, &event, event.attempt});
        }
        state.known.clear();
        Derived::viewClear(state.view);
    }

    bool parValidate(const ParState& state, const char*& why) const
    {
        for (const ParRead& read : state.log)
        {
            ParStripe& stripe = parStripe(read.key);
            std::lock_guard<std::mutex> lock(stripe.mutex);
            auto cell = stripe.cells.find(read.key);
            const ParVersion* now = nullptr;
            if (cell != stripe.cells.end())
            {
                if (cell->second.stamp == read.stamp)
                    continue;
                const auto& versions = cell->second.versions;
                for (auto it = versions.rbegin(); it != versions.rend(); ++it)
                    if (par::compare(*it->pos, *read.at) < 0)
                    {
                        now = &*it;
                        break;
                    }
            }
            else if (read.stamp == 0)
                continue;
            bool same;
            if (ParSameVersion<Equal>::value)
                same = now ? read.value == now->value : !read.value;
            else if (!now)
                same = !read.value || self().matchesCurrent(read.key, *read.value);
            else if (read.value && read.value == now->value)
                same = true;
            else if (!read.value)
                same = self().matchesCurrent(read.key, *now->value);
            else
                same = sameValue(*read.value, *now->value);
            if (!same)
            {
                why = this->name();
                if (par::debug())
                {
                    std::string text = std::string("AE_PAR_FAIL ") + this->name() + " at=" + par::str(*read.at) +
                                       " read=" + (read.version ? par::str(*read.version) : std::string("base")) +
                                       " now=" + (now ? par::str(*now->pos) : std::string("base")) +
                                       " stamp=" + std::to_string(read.stamp);
                    par::debugLine(text);
                }
                return false;
            }
        }
        return true;
    }

    void parWithdraw(std::vector<ParPublished>& published) const
    {
        for (const ParPublished& entry : published)
        {
            ParStripe& stripe = parStripe(entry.key);
            std::lock_guard<std::mutex> lock(stripe.mutex);
            auto cell = stripe.cells.find(entry.key);
            if (cell == stripe.cells.end())
                continue;
            auto& versions = cell->second.versions;
            for (auto it = versions.begin(); it != versions.end(); ++it)
                if (it->writer == entry.writer && it->attempt == entry.attempt && it->pos == entry.pos)
                {
                    versions.erase(it);
                    ++cell->second.stamp;
                    break;
                }
        }
        published.clear();
    }

    /// Versions inside scope older than the latest one published here are
    /// dead once this state's event committed: every reader before it has.
    void parTrim(const std::vector<ParPublished>& published, const par::Pos& scope) const
    {
        for (const ParPublished& entry : published)
        {
            ParStripe& stripe = parStripe(entry.key);
            std::lock_guard<std::mutex> lock(stripe.mutex);
            auto cell = stripe.cells.find(entry.key);
            if (cell == stripe.cells.end())
                continue;
            auto& versions = cell->second.versions;
            const par::Pos* latest = nullptr;
            for (const auto& version : versions)
                if ((scope.path.empty() || par::within(*version.pos, scope)) &&
                        par::compare(*version.pos, *entry.pos) <= 0)
                    latest = version.pos.get();
            if (!latest)
                continue;
            versions.erase(std::remove_if(versions.begin(), versions.end(),
                                          [&](const ParVersion& version)
            {
                return (scope.path.empty() || par::within(*version.pos, scope)) &&
                       par::compare(*version.pos, *latest) < 0;
            }), versions.end());
        }
    }

public:
    class ParState final : public par::TableState
    {
    public:
        explicit ParState(const JournalCore& table) : table_(table) {}
        void closeSegment(const par::Event& event, const par::PosPtr& pos) override
        {
            table_.parPublish(*this, event, pos);
        }
        bool validate(const char*& why) const override
        {
            return table_.parValidate(*this, why);
        }
        void moveInto(par::TableState& parentState, const par::Pos& scope, bool root) override
        {
            if (!root)
            {
                auto& parent = static_cast<ParState&>(parentState);
                for (ParRead& read : log)
                    if (!read.version || !par::within(*read.version, scope))
                        parLog(parent, std::move(read));
                // trim() already removed the parent's older version of each key.
                for (const ParPublished& entry : published)
                {
                    auto [index, fresh] = parent.publishedIndex.try_emplace(entry.key, parent.published.size());
                    if (fresh)
                        parent.published.push_back(entry);
                    else
                        parent.published[index->second] = entry;
                }
            }
            log.clear();
            logIndex.clear();
            published.clear();
            publishedIndex.clear();
        }
        void withdraw() override
        {
            table_.parWithdraw(published);
            publishedIndex.clear();
        }
        void trim(const par::Pos& scope) override
        {
            table_.parTrim(published, scope);
        }
        std::size_t logSize() const override
        {
            return log.size();
        }

        typename Derived::View view;
        std::unordered_map<Key, ParKnown, Hash> known;
        std::vector<ParRead> log;
        std::unordered_map<Key, std::size_t, Hash> logIndex;
        std::vector<ParPublished> published; ///< one entry per key: its latest version
        std::unordered_map<Key, std::size_t, Hash> publishedIndex;

    private:
        const JournalCore& table_;
    };

    std::unique_ptr<par::TableState> makeState() const override
    {
        return std::make_unique<ParState>(*this);
    }
    void beginPhase() override
    {
        stripes_ = std::make_unique<ParStripe[]>(parStripes);
    }
    void endPhase() override
    {
        if (!stripes_)
            return;
        for (std::size_t i = 0; i < parStripes; ++i)
            for (auto& [key, cell] : stripes_[i].cells)
                if (!cell.versions.empty())
                    const_cast<Derived&>(self()).store(key, *cell.versions.back().value);
        stripes_.reset();
    }
    const char* tableName() const override
    {
        return this->name();
    }
};

/// A journaled associative table with the std::map / Map interface used by
/// the interpreter. Whole-table operations inside a recorded activation
/// poison it (it is then not summarised).
template <typename Base, typename Equal = DefaultEqual>
class JournaledMap final
    : public JournalCore<JournaledMap<Base, Equal>, typename Base::key_type,
      typename Base::mapped_type, typename LogHash<Base>::type, Equal>
{
    using Core = JournalCore<JournaledMap<Base, Equal>, typename Base::key_type,
          typename Base::mapped_type, typename LogHash<Base>::type, Equal>;
    friend Core;
    friend typename Core::Part;

public:
    using key_type = typename Base::key_type;
    using mapped_type = typename Base::mapped_type;
    using value_type = typename Base::value_type;
    using iterator = typename Base::iterator;
    using const_iterator = typename Base::const_iterator;

    explicit JournaledMap(const char* name, int priority = 50) : Core(name, priority) {}

    const_iterator find(const key_type& key) const
    {
        if (auto* state = this->parState())
        {
            this->parLoad(*state, key);
            return std::as_const(state->view).find(key);
        }
        this->noteRead(key);
        return map_.find(key);
    }
    iterator find(const key_type& key)
    {
        if (auto* state = this->parState())
        {
            this->parTouch(*state, key);
            return state->view.find(key);
        }
        this->noteTouch(key);
        return map_.find(key);
    }
    std::size_t count(const key_type& key) const
    {
        if (auto* state = this->parState())
        {
            this->parLoad(*state, key);
            return state->view.count(key);
        }
        this->noteRead(key);
        return map_.count(key);
    }
    const mapped_type& at(const key_type& key) const
    {
        if (auto* state = this->parState())
        {
            this->parLoad(*state, key);
            return std::as_const(state->view).at(key);
        }
        this->noteRead(key);
        return map_.at(key);
    }
    mapped_type& at(const key_type& key)
    {
        if (auto* state = this->parState())
        {
            this->parTouch(*state, key);
            return state->view.at(key);
        }
        this->noteTouch(key);
        return map_.at(key);
    }
    mapped_type& operator[](const key_type& key)
    {
        if (auto* state = this->parState())
        {
            this->parTouch(*state, key);
            return state->view[key];
        }
        this->noteTouch(key);
        return map_[key];
    }
    template <typename M>
    std::pair<iterator, bool> insert_or_assign(const key_type& key, M&& value)
    {
        if (auto* state = this->parState())
        {
            this->parWrite(*state, key);
            return state->view.insert_or_assign(key, std::forward<M>(value));
        }
        this->noteWrite(key);
        return map_.insert_or_assign(key, std::forward<M>(value));
    }
    template <typename... Args>
    std::pair<iterator, bool> try_emplace(const key_type& key, Args&&... args)
    {
        if (auto* state = this->parState())
        {
            this->parTouch(*state, key);
            return state->view.try_emplace(key, std::forward<Args>(args)...);
        }
        this->noteTouch(key);
        return map_.try_emplace(key, std::forward<Args>(args)...);
    }
    template <typename... Args>
    std::pair<iterator, bool> emplace(const key_type& key, Args&&... args)
    {
        if (auto* state = this->parState())
        {
            this->parTouch(*state, key);
            return state->view.emplace(key, std::forward<Args>(args)...);
        }
        this->noteTouch(key);
        return map_.emplace(key, std::forward<Args>(args)...);
    }
    std::size_t erase(const key_type& key)
    {
        if (auto* state = this->parState())
        {
            this->parTouch(*state, key);
            this->parWrite(*state, key);
            return state->view.erase(key);
        }
        this->noteTouch(key);
        return map_.erase(key);
    }
    iterator erase(iterator position)
    {
        if (auto* state = this->parState())
        {
            this->parTouch(*state, position->first);
            this->parWrite(*state, position->first);
            return state->view.erase(position);
        }
        this->noteTouch(position->first);
        return map_.erase(position);
    }
    iterator end()
    {
        if (auto* state = this->parState())
            return state->view.end();
        return map_.end();
    }
    const_iterator end() const
    {
        if (auto* state = this->parState())
            return std::as_const(state->view).end();
        return map_.end();
    }
    iterator begin()
    {
        par::wholeTable(this->name());
        Journal::poison();
        return map_.begin();
    }
    const_iterator begin() const
    {
        par::wholeTable(this->name());
        Journal::poison();
        return map_.begin();
    }
    std::size_t size() const
    {
        par::wholeTable(this->name());
        Journal::poison();
        return map_.size();
    }
    bool empty() const
    {
        par::wholeTable(this->name());
        Journal::poison();
        return map_.empty();
    }
    void clear()
    {
        par::wholeTable(this->name());
        Journal::poison();
        map_.clear();
    }
    const Base& raw() const
    {
        par::wholeTable(this->name());
        Journal::poison();
        return map_;
    }
    operator const Base&() const
    {
        return raw();
    }

    using View = Base;

private:
    bool matchesCurrent(const key_type& key, const std::optional<mapped_type>& value) const
    {
        const auto it = map_.find(key);
        return it == map_.end() ? !value : value && Equal{}(it->second, *value);
    }
    static void viewPut(View& view, const key_type& key, const std::optional<mapped_type>& value)
    {
        if (value)
            view.insert_or_assign(key, *value);
        else
            view.erase(key);
    }
    static std::optional<mapped_type> viewTake(View& view, const key_type& key)
    {
        auto it = view.find(key);
        if (it == view.end())
            return std::nullopt;
        std::optional<mapped_type> value(std::move(it->second));
        view.erase(it);
        return value;
    }
    static void viewClear(View& view)
    {
        view.clear();
    }
    void copyBase(View& view, const key_type& key) const
    {
        const auto it = map_.find(key);
        if (it == map_.end())
            view.erase(key);
        else
            view.insert_or_assign(key, it->second);
    }

    std::optional<mapped_type> current(const key_type& key) const
    {
        const auto it = map_.find(key);
        if (it == map_.end())
            return std::nullopt;
        return it->second;
    }
    void store(const key_type& key, const std::optional<mapped_type>& value)
    {
        if (value)
            map_.insert_or_assign(key, *value);
        else
            map_.erase(key);
    }

    Base map_;
};

/// A journaled set; each element's membership is a cell.
template <typename Base>
class JournaledSet final
    : public JournalCore<JournaledSet<Base>, typename Base::key_type, bool,
      typename LogHash<Base>::type, DefaultEqual>
{
    using Core = JournalCore<JournaledSet<Base>, typename Base::key_type, bool,
          typename LogHash<Base>::type, DefaultEqual>;
    friend Core;
    friend typename Core::Part;

public:
    using key_type = typename Base::key_type;
    using value_type = typename Base::value_type;
    using iterator = typename Base::iterator;
    using const_iterator = typename Base::const_iterator;

    explicit JournaledSet(const char* name, int priority = 50) : Core(name, priority) {}

    std::size_t count(const key_type& key) const
    {
        if (auto* state = this->parState())
        {
            this->parLoad(*state, key);
            return state->view.count(key);
        }
        this->noteRead(key);
        return set_.count(key);
    }
    const_iterator find(const key_type& key) const
    {
        if (auto* state = this->parState())
        {
            this->parLoad(*state, key);
            return std::as_const(state->view).find(key);
        }
        this->noteRead(key);
        return set_.find(key);
    }
    std::pair<iterator, bool> insert(const key_type& key)
    {
        if (auto* state = this->parState())
        {
            this->parTouch(*state, key);
            return state->view.insert(key);
        }
        this->noteTouch(key);
        return set_.insert(key);
    }
    std::size_t erase(const key_type& key)
    {
        if (auto* state = this->parState())
        {
            this->parTouch(*state, key);
            return state->view.erase(key);
        }
        this->noteTouch(key);
        return set_.erase(key);
    }
    const_iterator end() const
    {
        if (auto* state = this->parState())
            return std::as_const(state->view).end();
        return set_.end();
    }
    const_iterator begin() const
    {
        par::wholeTable(this->name());
        Journal::poison();
        return set_.begin();
    }
    std::size_t size() const
    {
        par::wholeTable(this->name());
        Journal::poison();
        return set_.size();
    }
    bool empty() const
    {
        par::wholeTable(this->name());
        Journal::poison();
        return set_.empty();
    }
    void clear()
    {
        par::wholeTable(this->name());
        Journal::poison();
        set_.clear();
    }
    const Base& raw() const
    {
        par::wholeTable(this->name());
        Journal::poison();
        return set_;
    }
    operator const Base&() const
    {
        return raw();
    }

    using View = Base;

private:
    bool matchesCurrent(const key_type& key, const std::optional<bool>& value) const
    {
        return value == current(key);
    }
    static void viewPut(View& view, const key_type& key, const std::optional<bool>& value)
    {
        if (value)
            view.insert(key);
        else
            view.erase(key);
    }
    static std::optional<bool> viewTake(View& view, const key_type& key)
    {
        if (view.erase(key))
            return true;
        return std::nullopt;
    }
    static void viewClear(View& view)
    {
        view.clear();
    }
    void copyBase(View& view, const key_type& key) const
    {
        if (set_.count(key))
            view.insert(key);
        else
            view.erase(key);
    }

    std::optional<bool> current(const key_type& key) const
    {
        if (set_.count(key))
            return true;
        return std::nullopt;
    }
    void store(const key_type& key, const std::optional<bool>& value)
    {
        if (value)
            set_.insert(key);
        else
            set_.erase(key);
    }

    Base set_;
};

/// A journaled scalar (one cell).
template <typename T>
class JournaledValue final
    : public JournalCore<JournaledValue<T>, char, T, std::hash<char>, DefaultEqual>
{
    using Core = JournalCore<JournaledValue<T>, char, T, std::hash<char>, DefaultEqual>;
    friend Core;
    friend typename Core::Part;

public:
    JournaledValue(const char* name, T value, int priority = 50)
        : Core(name, priority), value_(std::move(value)) {}

    operator T() const
    {
        if (auto* state = this->parState())
        {
            this->parLoad(*state, 0);
            return *state->view;
        }
        this->noteRead(0);
        return value_;
    }
    JournaledValue& operator=(T value)
    {
        if (auto* state = this->parState())
        {
            this->parWrite(*state, 0);
            state->view = std::move(value);
            return *this;
        }
        this->noteWrite(0);
        value_ = std::move(value);
        return *this;
    }

    using View = std::optional<T>;

private:
    bool matchesCurrent(char, const std::optional<T>& value) const
    {
        return value && value_ == *value;
    }
    static void viewPut(View& view, char, const std::optional<T>& value)
    {
        view = value;
    }
    static std::optional<T> viewTake(View& view, char)
    {
        std::optional<T> value = std::move(view);
        view.reset();
        return value;
    }
    static void viewClear(View& view)
    {
        view.reset();
    }
    void copyBase(View& view, char) const
    {
        view = value_;
    }

    std::optional<T> current(char) const
    {
        return value_;
    }
    void store(char, const std::optional<T>& value)
    {
        value_ = *value;
    }

    T value_;
};

/// Function activations indexed by (function, calling context).
class Cache
{
public:
    using Context = std::vector<const CallICFGNode*>;

    using Key = std::pair<const ICFGNode*, Context>;

    bool enabled() const
    {
        return enabled_;
    }
    bool verifying() const
    {
        return verify_;
    }
    /// Start an analysis pass: drop every entry and counter.
    void beginPass(bool enabled);
    /// Print this pass's counters.
    void endPass(const char* label);

    /// Count a request; returns this function and calling context's request count.
    std::size_t request(const Key& key);
    /// A stored activation whose inputs equal the current cells, or null.
    std::shared_ptr<Entry> lookup(const Key& key, std::uint64_t generation);
    /// Answer an activation: register inputs, write outputs, replay effects.
    void replay(Entry& entry, const FunObjVar* fun);
    /// Keep a recorded activation.
    void store(const Key& key, std::unique_ptr<Entry> entry);
    /// Verify mode: compare a fresh recording with the entry that matched.
    void verify(const FunObjVar* fun, const Entry& stored, const Entry& fresh);
    void dropped(bool poisoned)
    {
        ++(poisoned ? poisoned_ : generationChanged_);
    }

private:
    struct KeyHash
    {
        std::size_t operator()(const Key& key) const;
    };
    struct FunctionCounters
    {
        std::uint64_t requests = 0, hits = 0, covered = 0, recorded = 0, verified = 0;
    };
    /// The table whose input first differed, per failed comparison.
    std::map<std::string, std::uint64_t> blockers_;

    std::unordered_map<Key, std::vector<std::shared_ptr<Entry>>, KeyHash> buckets_;
    std::unordered_map<Key, std::size_t, KeyHash> requests_;
    std::map<const FunObjVar*, FunctionCounters> functions_;
    std::uint64_t lookups_ = 0, hits_ = 0, stored_ = 0, evicted_ = 0, poisoned_ = 0,
                  generationChanged_ = 0, compared_ = 0, verified_ = 0, mismatches_ = 0;
    std::size_t ways_ = 2;
    std::size_t retentionBudget_ = 640u * 1024 * 1024;
    std::size_t retainedBytes_ = 0;
    std::size_t budgetDrops_ = 0;
    std::uint64_t clock_ = 0;
    bool enabled_ = false;
    bool verify_ = false;
};

} // namespace summary
} // namespace SVF

#endif // SVF_AE_SUMMARY_CACHE_H
