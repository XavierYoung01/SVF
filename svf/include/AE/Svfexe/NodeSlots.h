//===- NodeSlots.h -- Node-indexed tables for the pre-scheduled runtime ---===//
//
// A map keyed by ICFG node with one slot per node id. Lookups, insertions
// and erasures touch only the key's slot, so tasks of the pre-scheduled
// runtime that own disjoint nodes need no lock. The slot vector is sized
// before the parallel phase (reserveNodes); outside the phase it grows on
// demand. Iteration visits slots in node-id order.
//
//===----------------------------------------------------------------------===//

#ifndef SVF_AE_NODE_SLOTS_H
#define SVF_AE_NODE_SLOTS_H

#include "AE/Svfexe/PreRuntime.h"

#include <atomic>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <memory>
#include <stdexcept>
#include <utility>
#include <vector>

namespace SVF
{

/// Per-activation overlays (parallel C, Room #2090). A table that enables an
/// overlay keeps the slots of an overlay function's nodes in the activation's
/// frame instead of the shared slot vector. resolve() finds the frame for a
/// node id on the running task's chain (nullptr: the shared slot).
namespace ovl
{
struct Frame;
extern bool on;
extern std::vector<std::int32_t> funOf;    // node id -> overlay function index, or -1
extern std::vector<std::uint32_t> localOf; // node id -> index among its function's nodes
extern std::vector<std::uint32_t> funSize; // overlay function index -> node count
Frame* resolve(std::size_t node);
/// Item 6 (in-place frames, -ae-dep-order): a frame is reused by every activation from its call string, so each node
/// carries the run (activation id) that wrote it. The table `table` of frame at local node `local`: nullptr for a
/// read of a slot not written in the frame's current run (reads as absent); a write first moves the node's stale
/// slots in every table to the previous generation. Under PrevGen the previous generation is read instead.
void* slotTable(Frame* frame, std::uint32_t table, std::size_t local, bool write);
/// The activation that produced node's table in frame (0: none).
std::uint64_t producerAt(const Frame* frame, std::size_t node);
/// The frame's table `table`, created by make(size) on first use. drop frees
/// a table; keep(table, i) clears every slot but i (a frame trimmed to its exit).
void* table(Frame* frame, std::uint32_t table, void* (*make)(std::size_t), void (*drop)(void*),
            void (*keep)(void*, std::size_t));
/// Register a table kind before the analysis; every frame creates its tables
/// when it starts (step 4: no lazy creation while tasks share a frame).
std::uint32_t registerTable(void* (*make)(std::size_t), void (*drop)(void*), void (*keep)(void*, std::size_t),
                            void (*shift)(void*, void*, std::size_t));
/// Exact-match activation memo (Boss #7315): per table, a heap copy of slot i (nullptr: empty), putting such a copy
/// back into slot i (nullptr: clear it), and freeing a copy.
void registerSlotCopies(std::uint32_t table, void* (*copy)(const void*, std::size_t),
                        void (*put)(void*, std::size_t, const void*), void (*free)(void*),
                        bool (*same)(const void*, const void*));
/// Slot equality for the memo's check mode: State by isIdenticalTo, otherwise ==, otherwise not compared (true).
template <typename V, typename = void> struct HasIdentical : std::false_type {};
template <typename V>
struct HasIdentical<V, std::void_t<decltype(std::declval<const V&>().isIdenticalTo(std::declval<const V&>()))>>
    : std::true_type {};
template <typename V, typename = void> struct HasEqual : std::false_type {};
template <typename V>
struct HasEqual<V, std::void_t<decltype(std::declval<const V&>() == std::declval<const V&>())>> : std::true_type {};
template <typename V> bool slotSame(const V& a, const V& b)
{
    if constexpr (HasIdentical<V>::value)
        return a.isIdenticalTo(b);
    else if constexpr (HasEqual<V>::value)
        return static_cast<bool>(a == b);
    else
        return true;
}
} // namespace ovl

template <typename Node, typename V>
class NodeSlotMap
{
public:
    using key_type = const Node*;
    using mapped_type = V;
    using value_type = std::pair<const key_type, V>;

private:
    using Slots = std::vector<std::unique_ptr<value_type>>;

public:
    class const_iterator;
    class iterator
    {
    public:
        iterator() = default;
        iterator(Slots* slots, std::size_t index) : slots_(slots), index_(index) {}
        value_type& operator*() const
        {
            return *(*slots_)[index_];
        }
        value_type* operator->() const
        {
            return (*slots_)[index_].get();
        }
        iterator& operator++()
        {
            index_ = next(*slots_, index_ + 1);
            return *this;
        }
        bool operator==(const iterator& other) const
        {
            return index_ == other.index_;
        }
        bool operator!=(const iterator& other) const
        {
            return index_ != other.index_;
        }

    private:
        friend class const_iterator;
        friend class NodeSlotMap;
        Slots* slots_ = nullptr;
        std::size_t index_ = npos;
    };
    class const_iterator
    {
    public:
        const_iterator() = default;
        const_iterator(const Slots* slots, std::size_t index) : slots_(slots), index_(index) {}
        const_iterator(const iterator& other) : slots_(other.slots_), index_(other.index_) {}
        const value_type& operator*() const
        {
            return *(*slots_)[index_];
        }
        const value_type* operator->() const
        {
            return (*slots_)[index_].get();
        }
        const_iterator& operator++()
        {
            index_ = next(*slots_, index_ + 1);
            return *this;
        }
        friend bool operator==(const const_iterator& left, const const_iterator& right)
        {
            return left.index_ == right.index_;
        }
        friend bool operator!=(const const_iterator& left, const const_iterator& right)
        {
            return left.index_ != right.index_;
        }

    private:
        const Slots* slots_ = nullptr;
        std::size_t index_ = npos;
    };

    NodeSlotMap() = default;
    NodeSlotMap(const NodeSlotMap& other)
    {
        *this = other;
    }
    NodeSlotMap& operator=(const NodeSlotMap& other)
    {
        if (this == &other)
            return *this;
        slots_.clear();
        slots_.resize(other.slots_.size());
        for (std::size_t i = 0; i < other.slots_.size(); ++i)
            if (other.slots_[i])
                slots_[i] = std::make_unique<value_type>(*other.slots_[i]);
        size_.store(other.size_.load());
        overlay_ = other.overlay_;
        return *this;
    }

    /// Size the slot vector for node ids below count (before the phase).
    void reserveNodes(std::size_t count)
    {
        if (slots_.size() < count)
            slots_.resize(count);
    }
    /// Keep overlay functions' nodes in activation frames (ovl::on).
    void enableOverlay()
    {
        if (overlay_ < 0)
        {
            overlay_ = static_cast<std::int32_t>(ovl::registerTable(&makeSlots, &dropSlots, &keepSlot, &shiftSlot));
            ovl::registerSlotCopies(static_cast<std::uint32_t>(overlay_), &copySlot, &putSlot, &freeCopy,
                                    &sameCopy);
        }
    }

    iterator find(key_type key)
    {
        std::size_t index = key->getId();
        Slots* slots = locate(index);
        return slots && index < slots->size() && (*slots)[index] ? iterator(slots, index) : end();
    }
    const_iterator find(key_type key) const
    {
        std::size_t index = key->getId();
        const Slots* slots = const_cast<NodeSlotMap*>(this)->locate(index);
        return slots && index < slots->size() && (*slots)[index] ? const_iterator(slots, index) : end();
    }
    std::size_t count(key_type key) const
    {
        std::size_t index = key->getId();
        const Slots* slots = const_cast<NodeSlotMap*>(this)->locate(index);
        return slots && index < slots->size() && (*slots)[index] ? 1 : 0;
    }
    V& at(key_type key)
    {
        const auto found = find(key);
        if (found == end())
            throw std::out_of_range("NodeSlotMap::at");
        return found->second;
    }
    const V& at(key_type key) const
    {
        const auto found = find(key);
        if (found == end())
            throw std::out_of_range("NodeSlotMap::at");
        return found->second;
    }
    V& operator[](key_type key)
    {
        return try_emplace(key).first->second;
    }
    template <typename M>
    std::pair<iterator, bool> insert_or_assign(key_type key, M&& value)
    {
        std::size_t index = key->getId();
        Slots* slots = nullptr;
        std::unique_ptr<value_type>& slot = slotFor(key, slots, index);
        if (slot)
        {
            slot->second = std::forward<M>(value);
            return {iterator(slots, index), false};
        }
        slot = std::make_unique<value_type>(key, std::forward<M>(value));
        if (slots == &slots_)
            size_.fetch_add(1, std::memory_order_relaxed);
        return {iterator(slots, index), true};
    }
    template <typename... Args>
    std::pair<iterator, bool> try_emplace(key_type key, Args&&... args)
    {
        std::size_t index = key->getId();
        Slots* slots = nullptr;
        std::unique_ptr<value_type>& slot = slotFor(key, slots, index);
        if (slot)
            return {iterator(slots, index), false};
        slot = std::make_unique<value_type>(std::piecewise_construct, std::forward_as_tuple(key),
                                            std::forward_as_tuple(std::forward<Args>(args)...));
        if (slots == &slots_)
            size_.fetch_add(1, std::memory_order_relaxed);
        return {iterator(slots, index), true};
    }
    template <typename... Args>
    std::pair<iterator, bool> emplace(key_type key, Args&&... args)
    {
        return try_emplace(key, std::forward<Args>(args)...);
    }
    std::size_t erase(key_type key)
    {
        std::size_t index = key->getId();
        Slots* slots = locate(index, true);
        if (!slots || index >= slots->size() || !(*slots)[index])
            return 0;
        (*slots)[index].reset();
        if (slots == &slots_)
            size_.fetch_sub(1, std::memory_order_relaxed);
        return 1;
    }
    iterator erase(iterator position)
    {
        const std::size_t index = position.index_;
        Slots* slots = position.slots_;
        (*slots)[index].reset();
        if (slots == &slots_)
            size_.fetch_sub(1, std::memory_order_relaxed);
        return iterator(slots, next(*slots, index + 1));
    }
    iterator begin()
    {
        return iterator(&slots_, next(slots_, 0));
    }
    iterator end()
    {
        return iterator(&slots_, npos);
    }
    const_iterator begin() const
    {
        return const_iterator(&slots_, next(slots_, 0));
    }
    const_iterator end() const
    {
        return const_iterator(&slots_, npos);
    }
    std::size_t size() const
    {
        return size_.load(std::memory_order_relaxed);
    }
    bool empty() const
    {
        return size() == 0;
    }
    void clear()
    {
        for (auto& slot : slots_)
            slot.reset();
        size_.store(0);
    }

private:
    static constexpr std::size_t npos = static_cast<std::size_t>(-1);
    static std::size_t next(const Slots& slots, std::size_t index)
    {
        while (index < slots.size() && !slots[index])
            ++index;
        return index < slots.size() ? index : npos;
    }
    static void* makeSlots(std::size_t size)
    {
        return new Slots(size);
    }
    static void dropSlots(void* slots)
    {
        delete static_cast<Slots*>(slots);
    }
    /// Move slot i of `from` to `to` (in-place frames: the current generation becomes the previous one).
    static void shiftSlot(void* from, void* to, std::size_t i)
    {
        (*static_cast<Slots*>(to))[i] = std::move((*static_cast<Slots*>(from))[i]);
    }
    static void* copySlot(const void* slots, std::size_t i)
    {
        const Slots& all = *static_cast<const Slots*>(slots);
        return i < all.size() && all[i] ? new value_type(*all[i]) : nullptr;
    }
    static void putSlot(void* slots, std::size_t i, const void* copy)
    {
        Slots& all = *static_cast<Slots*>(slots);
        if (copy)
            all[i] = std::make_unique<value_type>(*static_cast<const value_type*>(copy));
        else
            all[i].reset();
    }
    static bool sameCopy(const void* a, const void* b)
    {
        if (!a || !b)
            return a == b;
        return ovl::slotSame(static_cast<const value_type*>(a)->second, static_cast<const value_type*>(b)->second);
    }
    static void freeCopy(void* copy)
    {
        delete static_cast<value_type*>(copy);
    }
    static void keepSlot(void* slots, std::size_t keep)
    {
        Slots& all = *static_cast<Slots*>(slots);
        for (std::size_t i = 0; i < all.size(); ++i)
            if (i != keep)
                all[i].reset();
    }
    /// The slot vector holding node `index`, with index rewritten to the
    /// node's position in it: an activation frame's table or the shared one.
    Slots* locate(std::size_t& index, bool write = false)
    {
        if (overlay_ >= 0 && ovl::on)
            if (ovl::Frame* frame = ovl::resolve(index))
            {
                pre::access(index, write, true);
                index = ovl::localOf[index];
                return static_cast<Slots*>(ovl::slotTable(frame, static_cast<std::uint32_t>(overlay_), index, write));
            }
        pre::access(index, write, false);
        return &slots_;
    }
    std::unique_ptr<value_type>& slotFor(key_type key, Slots*& slots, std::size_t& index)
    {
        index = key->getId();
        slots = locate(index, true);
        if (slots != &slots_)
            return (*slots)[index];
        if (index >= slots_.size())
        {
            if (pre::inPhase())
            {
                std::fprintf(stderr, "NodeSlotMap: node %zu beyond the reserved slots\n", index);
                std::abort();
            }
            slots_.resize(index + 1);
        }
        return slots_[index];
    }

    Slots slots_;
    std::atomic<std::size_t> size_{0};
    std::int32_t overlay_ = -1;
};

/// A node set with one flag per node id (same rules as NodeSlotMap).
template <typename Node>
class NodeSlotSet
{
public:
    using key_type = const Node*;
    using value_type = const Node*;

private:
    using Slots = std::vector<const Node*>;

public:
    class const_iterator
    {
    public:
        const_iterator() = default;
        const_iterator(const Slots* slots, std::size_t index) : slots_(slots), index_(index) {}
        const value_type& operator*() const
        {
            return (*slots_)[index_];
        }
        const value_type* operator->() const
        {
            return &(*slots_)[index_];
        }
        const_iterator& operator++()
        {
            index_ = next(*slots_, index_ + 1);
            return *this;
        }
        friend bool operator==(const const_iterator& left, const const_iterator& right)
        {
            return left.index_ == right.index_;
        }
        friend bool operator!=(const const_iterator& left, const const_iterator& right)
        {
            return left.index_ != right.index_;
        }

    private:
        const Slots* slots_ = nullptr;
        std::size_t index_ = npos;
    };
    using iterator = const_iterator;

    void reserveNodes(std::size_t count)
    {
        if (slots_.size() < count)
            slots_.resize(count, nullptr);
    }
    // Slots are read and written atomically: activations of one function on
    // different threads (parallel C step 4) insert the same node.
    std::size_t count(key_type key) const
    {
        const std::size_t index = key->getId();
        pre::access(index, false, false);
        return index < slots_.size() && __atomic_load_n(&slots_[index], __ATOMIC_RELAXED) ? 1 : 0;
    }
    const_iterator find(key_type key) const
    {
        return count(key) ? const_iterator(&slots_, key->getId()) : end();
    }
    std::pair<iterator, bool> insert(key_type key)
    {
        const std::size_t index = key->getId();
        pre::access(index, true, false);
        if (index >= slots_.size())
        {
            if (pre::inPhase())
            {
                std::fprintf(stderr, "NodeSlotSet: node %zu beyond the reserved slots\n", index);
                std::abort();
            }
            slots_.resize(index + 1, nullptr);
        }
        key_type expected = nullptr;
        if (!__atomic_compare_exchange_n(&slots_[index], &expected, key, false, __ATOMIC_RELAXED,
                                         __ATOMIC_RELAXED))
            return {const_iterator(&slots_, index), false};
        size_.fetch_add(1, std::memory_order_relaxed);
        return {const_iterator(&slots_, index), true};
    }
    std::size_t erase(key_type key)
    {
        const std::size_t index = key->getId();
        pre::access(index, true, false);
        if (index >= slots_.size() || !__atomic_exchange_n(&slots_[index], nullptr, __ATOMIC_RELAXED))
            return 0;
        size_.fetch_sub(1, std::memory_order_relaxed);
        return 1;
    }
    const_iterator begin() const
    {
        return const_iterator(&slots_, next(slots_, 0));
    }
    const_iterator end() const
    {
        return const_iterator(&slots_, npos);
    }
    std::size_t size() const
    {
        return size_.load(std::memory_order_relaxed);
    }
    bool empty() const
    {
        return size() == 0;
    }
    void clear()
    {
        std::fill(slots_.begin(), slots_.end(), nullptr);
        size_.store(0);
    }

private:
    static constexpr std::size_t npos = static_cast<std::size_t>(-1);
    static std::size_t next(const Slots& slots, std::size_t index)
    {
        while (index < slots.size() && !slots[index])
            ++index;
        return index < slots.size() ? index : npos;
    }
    Slots slots_;
    std::atomic<std::size_t> size_{0};
};

} // namespace SVF

#endif
