//===- PublishedPacking.h -- Source events and published pack policies ---===//
// SPDX-License-Identifier: AGPL-3.0-or-later
#ifndef SVF_AE_PUBLISHED_PACKING_H
#define SVF_AE_PUBLISHED_PACKING_H

#include "AE/Core/NumericalDomain.h"
#include "AE/Core/RelationPacking.h"
#include "AE/Svfexe/AEDetector.h"
#include <map>
#include <optional>
#include <set>
#include <string>
#include <tuple>
#include <vector>

namespace SVF
{
class AbstractInterpretation;
class ICFG;
class ICFGNode;
class ICFGEdge;
class CallICFGNode;
class AddrStmt;
class GepStmt;
class SVFVar;

/// The frontend supplies source events at the native node or edge which performs them.
struct PackingSource
{
    struct Symbol
    {
        std::string name;
        bool global;
        bool integer;
        bool unsignedInteger = false;
    };
    struct Assignment
    {
        std::set<Variable> modified;
        std::set<Variable> referenced;
        std::optional<LinearExpression> expression;
        bool weak = false;
        std::vector<std::optional<LinearExpression>> alternatives = {};
    };
    struct Guard
    {
        std::set<Variable> referenced;
        std::vector<LinearExpression> bounds; // Each expression is known <= 0.
        std::vector<LinearExpression> unsignedBounds = {}; // Source integer interpretation only.
    };
    struct Query
    {
        const ICFGNode* node;
        LinearExpression expression;
        std::optional<std::vector<const CallICFGNode*>> context = std::nullopt;
        const SVFVar* accessPointer = nullptr;
        const GepStmt* accessGep = nullptr;
        std::optional<std::uint32_t> allocation = std::nullopt;
    };
    struct ExternalWrite
    {
        std::vector<const SVFVar*> pointers;
        bool unknown = false;
        bool followPointees = false;
    };
    struct OffsetAlternative
    {
        std::uint32_t allocation;
        LinearExpression offset;
    };

    std::map<Variable, Symbol> symbols;
    std::set<Variable> callValues;
    std::map<Variable, std::set<Variable>> promotedCoordinates;
    std::vector<Assignment> assignments;
    std::vector<Guard> assumes;
    std::map<const ICFGNode*, std::vector<Assignment>> writes;
    std::map<const ICFGNode*, std::vector<Assignment>> beforeWrites;
    std::map<const ICFGEdge*, std::vector<Assignment>> edgeWrites;
    std::set<const ICFGNode*> unknownWrites;
    std::map<const ICFGNode*, ExternalWrite> externalWrites;
    std::map<const ICFGEdge*, std::vector<Assignment>> callBindings;
    std::map<const ICFGNode*, Guard> nodeGuards;
    std::map<const ICFGEdge*, Guard> edgeGuards;
    std::vector<Query> queries;
    std::map<const GepStmt*, LinearExpression> byteOffsets;
    std::map<const ICFGNode*, std::map<const SVFVar*, LinearExpression>> callCounts;
    std::map<const ICFGNode*, std::map<const SVFVar*, std::vector<OffsetAlternative>>> baseOffsets;
    std::map<const AddrStmt*, Variable> extents;
    std::size_t recoveredFragments = 0;
    std::map<std::string, std::size_t> omissions;
};

/// Per-target access bounds collected during the sparse Box solve.
struct ImpactAccesses
{
    using Context = std::vector<const CallICFGNode*>;
    using Key = std::tuple<const ICFGNode*, const GepStmt*, const SVFVar*, const SVFVar*,
          const BaseObjVar*, const ObjVar*, Context>;
    using Observation = BufOverflowDetector::RangeObservation;
    std::map<Key, Observation> records;
    void observe(const Observation& access, const Context& context);
};

/// Build and report the source policy. The runtime Box holds singleton values.
RelationPacking makePublishedDuetPacks(const PackingSource* source);
RelationPacking makePublishedImpactPacks(const PackingSource* source, ICFG& cfg,
        AbstractInterpretation& box, const ImpactAccesses& accesses);

/// Algorithm 2, including singleton program variables.
RelationPacking publishedDuetPacking(const PackingSource& source);

/// Section 6, Eq. (12), applied independently to each selected query. The
/// result shares identical packs across queries and preserves overlapping packs.
RelationPacking publishedImpactPacking(const PackingSource& source, ICFG& cfg,
                                       AbstractInterpretation& intervals);
}
#endif
