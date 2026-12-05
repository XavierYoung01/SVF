//===- PublishedPacking.h -- Source events and published pack policies ---===//
// SPDX-License-Identifier: AGPL-3.0-or-later
#ifndef SVF_AE_PUBLISHED_PACKING_H
#define SVF_AE_PUBLISHED_PACKING_H

#include "AE/Core/NumericalDomain.h"
#include "AE/Core/RelationPacking.h"
#include <map>
#include <optional>
#include <set>
#include <string>
#include <vector>

namespace SVF
{
class AbstractInterpretation;
class ICFG;
class ICFGNode;
class ICFGEdge;

/// The frontend supplies source events at the native node or edge which performs them.
struct PackingSource
{
    struct Symbol
    {
        std::string name;
        bool global;
        bool integer;
    };
    struct Assignment
    {
        std::set<Variable> modified;
        std::set<Variable> referenced;
        std::optional<LinearExpression> expression;
        bool weak = false;
    };
    struct Guard
    {
        std::set<Variable> referenced;
        std::vector<LinearExpression> bounds; // Each expression is known <= 0.
    };
    struct Query
    {
        const ICFGNode* node;
        LinearExpression expression;
    };

    std::map<Variable, Symbol> symbols;
    std::vector<Assignment> assignments;
    std::vector<Guard> assumes;
    std::map<const ICFGNode*, std::vector<Assignment>> writes;
    std::set<const ICFGNode*> unknownWrites;
    std::map<const ICFGNode*, Guard> nodeGuards;
    std::map<const ICFGEdge*, Guard> edgeGuards;
    std::vector<Query> queries;
    std::map<std::string, std::size_t> omissions;
};

/// Build and report the selected source policy. Singleton numerical values
/// are represented by the native Box component.
RelationPacking makePublishedPacks(const PackingSource* source, ICFG& cfg);

/// Algorithm 2, including singleton program variables.
RelationPacking publishedDuetPacking(const PackingSource& source);

/// Section 6, Eq. (12), applied independently to each selected query. The
/// result shares identical packs across queries and preserves overlapping packs.
RelationPacking publishedImpactPacking(const PackingSource& source, ICFG& cfg,
                                       AbstractInterpretation& intervals);
}
#endif
