//===- RelationalOptions.h -- Options of the relational overlay ----------===//
// SPDX-License-Identifier: AGPL-3.0-or-later
//
// Options for the packed relational overlay and opt-in runtime models.
#ifndef SVF_AE_RELATIONAL_OPTIONS_H
#define SVF_AE_RELATIONAL_OPTIONS_H

#include "Util/CommandLine.h"

namespace SVF
{
enum class RelationalPackingPolicy { Duet, Impact, LegacyDuetCapped };
struct RelationalOptions
{
    /// Run the packed Octagon overlay on top of the native interpreter.
    static const Option<bool> Enabled;
    static const OptionMap<RelationalPackingPolicy> Packing;
    static bool usesPublishedPacking();
    /// Maximum number of coordinates in one legacy DUET pack.
    static const Option<u32_t> DuetPackWidth;
    /// Closure packing (D-036): uncapped components of octagonal-form dependencies.
    static const Option<bool> ClosurePacking;
    /// Record calls to reach_error/__VERIFIER_error/__assert_fail as assert queries.
    static const Option<bool> ReachErrorQueries;
    /// Integrated mode: drop from demanded packs the values Box proves constant or unreached.
    static const Option<bool> BoxSplit;
    /// Closure diagnostics: link every binary/unary operation (pre-D-036), and i1 values.
    static const Option<bool> ClosureAllOps;
    static const Option<bool> ClosureBooleans;
    static const Option<bool> AllocSize;
    static const Option<bool> LibcValueModels;
    static const Option<bool> NullableExternalReturns;
    static const Option<bool> SearchInteriorReturns;
    static const Option<bool> JoinGepOffsets;
    static const Option<bool> UnclampedDetectorOffsets;
    static const Option<bool> DynamicExtentCeiling;
    static const Option<bool> WalkMarkers;
    static const Option<bool> UnroutedLoads;
    static const Option<bool> AbsentTop;
    static const Option<bool> DepOrder;
    static const Option<bool> ExternalGlobals;
    static const Option<bool> WidenLoopValues;
    static const Option<u32_t> LoopAddressGrowth;
    static const Option<bool> HostedArgv;
    static const Option<bool> GetoptBounds;
    /// Check every strlen read, then apply the capacity bound on proved reads.
    static const Option<bool> StrlenBound;
    /// Room #5006: "precise" (default) walks string cells; "coarse" follows IKOS: no strlen walk, string copies
    /// havoc their destination, memcpy copies only the exact singleton case (it already does).
    static const OptionMap<u32_t> StringModel;
    static bool coarseStrings();
    /// Integrated mode: reuse pass-1 Box states in forced functions (#430).
    static const Option<bool> IntegratedReuse;
    /// Print the computed packs.
    static const Option<bool> DumpPacks;
    /// After the fixpoint, re-execute every node once and check that each pack
    /// version is a post-fixpoint (recomputed value below the stored one).
    static const Option<bool> PostCheck;
    /// On-demand packing: a Box query ledger (-ae-query-ledger of a Box run on
    /// the same input); only packs holding an operand of a Box-May numeric query
    /// are kept, every other coordinate stays in Box. Empty: eager DUET.
    static const Option<std::string> Demand;
    /// Integrated on-demand packing in one process: a Box pass, then a
    /// relational pass on the demanded packs over the Box fixpoint.
    static const Option<bool> Integrated;
};
class AbstractInterpretation;
/// The relational interpreter for the selected sparsity (defined with the overlay).
AbstractInterpretation* makeRelationalInterpretation();
}
#endif
