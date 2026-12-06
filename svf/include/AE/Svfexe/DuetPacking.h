//===- DuetPacking.h -- DUET dependency packing on the native IR ----------===//
// SPDX-License-Identifier: AGPL-3.0-or-later
//
// Dependency packs in the style of DUET (Farzan and Kincaid): variables that
// interact in one assignment, comparison, call/return binding, phi copy, load
// or store are merged, as long as they share a scope (function-local, global)
// and the merged pack stays within the width cap. Pointers are excluded;
// memory contents enter through Andersen points-to sets.
#ifndef SVF_AE_DUET_PACKING_H
#define SVF_AE_DUET_PACKING_H

#include "AE/Core/RelationPacking.h"
#include <cstddef>
#include <string_view>
#include <vector>

namespace SVF
{
class PAG;
class SVFIRAdapter;
class PointerAnalysis;
class SVFStmt;

// translateCil.ml:427–439 recognizes these source-level predicate calls.
inline bool isDuetPredicateFunction(std::string_view name)
{
    return name == "assert" || name == "__VERIFIER_assert" || name == "assume" ||
           name == "__VERIFIER_assume" || name == "assume_abort_if_not";
}

class DuetPacking
{
public:
    DuetPacking(const PAG& ir, const SVFIRAdapter& adapter, PointerAnalysis& pointsTo)
        : ir_(ir), adapter_(adapter), pointsTo_(pointsTo) {}
    /// Packs with at least two coordinates; every other coordinate stays in Box.
    /// closure: Closure packing (D-036) instead of DUET: connected components
    /// of every octagonal-form dependency, with no width cap and no scope rule.
    RelationPacking pack(std::size_t width, bool closure = false) const;
    struct Statistics
    {
        std::size_t events = 0, eligible = 0, merges = 0, refusedByWidth = 0;
        std::size_t predicateTemporaryEvents = 0, predicateTemporaryMerges = 0;
    };
    /// Pack attribution (AE_PACK_ATTRIB): one record per event with at least two
    /// variables; reason is empty when the event is eligible.
    struct TraceEvent
    {
        const SVFStmt* statement = nullptr;
        std::vector<Variable> variables;
        const char* reason = "";
    };
    void setTrace(std::vector<TraceEvent>* trace) const
    {
        trace_ = trace;
    }
    const Statistics& statistics() const
    {
        return statistics_;
    }

private:
    const PAG& ir_;
    const SVFIRAdapter& adapter_;
    PointerAnalysis& pointsTo_;
    mutable Statistics statistics_;
    mutable std::vector<TraceEvent>* trace_ = nullptr;
};
}
#endif
