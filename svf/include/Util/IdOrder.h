//===- IdOrder.h -- iterate a pointer-keyed map in id order ----------------//
//
// Determinism (DET.md §3–§4): a Map or OrderedMap keyed by a node pointer
// iterates in hash or address order. byKeyId(m) returns m's entries sorted by
// the key's getId(), for loops whose order is observable (node numbering,
// first-match choices). Keys must have distinct ids (not SVFBasicBlock, whose
// ids are per function).
//
//===----------------------------------------------------------------------===//

#ifndef INCLUDE_UTIL_IDORDER_H_
#define INCLUDE_UTIL_IDORDER_H_

#include <algorithm>
#include <vector>

namespace SVF
{

/// Comparator for ordered containers of node pointers: by getId(), so that
/// iteration follows ids, not addresses. Ids must be distinct.
struct IdLess
{
    template<class T>
    bool operator()(const T* a, const T* b) const
    {
        return a->getId() < b->getId();
    }
};

template<class MapT>
std::vector<typename MapT::const_iterator> byKeyId(const MapT& m)
{
    std::vector<typename MapT::const_iterator> entries;
    entries.reserve(m.size());
    for (auto it = m.cbegin(); it != m.cend(); ++it)
        entries.push_back(it);
    std::sort(entries.begin(), entries.end(),
              [](const auto& a, const auto& b)
    {
        return a->first->getId() < b->first->getId();
    });
    return entries;
}

} // namespace SVF

#endif
