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
#include <cstdio>
#include <cstdlib>
#include <memory>
#include <stdexcept>
#include <utility>
#include <vector>

namespace SVF
{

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
        return *this;
    }

    /// Size the slot vector for node ids below count (before the phase).
    void reserveNodes(std::size_t count)
    {
        if (slots_.size() < count)
            slots_.resize(count);
    }

    iterator find(key_type key)
    {
        const std::size_t index = key->getId();
        return index < slots_.size() && slots_[index] ? iterator(&slots_, index) : end();
    }
    const_iterator find(key_type key) const
    {
        const std::size_t index = key->getId();
        return index < slots_.size() && slots_[index] ? const_iterator(&slots_, index) : end();
    }
    std::size_t count(key_type key) const
    {
        const std::size_t index = key->getId();
        return index < slots_.size() && slots_[index] ? 1 : 0;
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
        std::unique_ptr<value_type>& slot = slotFor(key);
        if (slot)
        {
            slot->second = std::forward<M>(value);
            return {iterator(&slots_, key->getId()), false};
        }
        slot = std::make_unique<value_type>(key, std::forward<M>(value));
        size_.fetch_add(1, std::memory_order_relaxed);
        return {iterator(&slots_, key->getId()), true};
    }
    template <typename... Args>
    std::pair<iterator, bool> try_emplace(key_type key, Args&&... args)
    {
        std::unique_ptr<value_type>& slot = slotFor(key);
        if (slot)
            return {iterator(&slots_, key->getId()), false};
        slot = std::make_unique<value_type>(std::piecewise_construct, std::forward_as_tuple(key),
                                            std::forward_as_tuple(std::forward<Args>(args)...));
        size_.fetch_add(1, std::memory_order_relaxed);
        return {iterator(&slots_, key->getId()), true};
    }
    template <typename... Args>
    std::pair<iterator, bool> emplace(key_type key, Args&&... args)
    {
        return try_emplace(key, std::forward<Args>(args)...);
    }
    std::size_t erase(key_type key)
    {
        const std::size_t index = key->getId();
        if (index >= slots_.size() || !slots_[index])
            return 0;
        slots_[index].reset();
        size_.fetch_sub(1, std::memory_order_relaxed);
        return 1;
    }
    iterator erase(iterator position)
    {
        const std::size_t index = position.index_;
        slots_[index].reset();
        size_.fetch_sub(1, std::memory_order_relaxed);
        return iterator(&slots_, next(slots_, index + 1));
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
    std::unique_ptr<value_type>& slotFor(key_type key)
    {
        const std::size_t index = key->getId();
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
    std::size_t count(key_type key) const
    {
        const std::size_t index = key->getId();
        return index < slots_.size() && slots_[index] ? 1 : 0;
    }
    const_iterator find(key_type key) const
    {
        return count(key) ? const_iterator(&slots_, key->getId()) : end();
    }
    std::pair<iterator, bool> insert(key_type key)
    {
        const std::size_t index = key->getId();
        if (index >= slots_.size())
        {
            if (pre::inPhase())
            {
                std::fprintf(stderr, "NodeSlotSet: node %zu beyond the reserved slots\n", index);
                std::abort();
            }
            slots_.resize(index + 1, nullptr);
        }
        if (slots_[index])
            return {const_iterator(&slots_, index), false};
        slots_[index] = key;
        size_.fetch_add(1, std::memory_order_relaxed);
        return {const_iterator(&slots_, index), true};
    }
    std::size_t erase(key_type key)
    {
        const std::size_t index = key->getId();
        if (index >= slots_.size() || !slots_[index])
            return 0;
        slots_[index] = nullptr;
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
