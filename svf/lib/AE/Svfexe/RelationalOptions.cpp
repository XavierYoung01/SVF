//===- RelationalOptions.cpp -- Options of the relational overlay --------===//
// SPDX-License-Identifier: AGPL-3.0-or-later
#include "AE/Svfexe/RelationalOptions.h"

namespace SVF
{
const Option<bool> RelationalOptions::Enabled(
    "ae-relational", "Run the packed Octagon analysis on the native interpreter", false);
const OptionMap<RelationalPackingPolicy> RelationalOptions::Packing(
    "ae-relational-packing", "Variable packing policy for the relational interpreter",
    RelationalPackingPolicy::Duet,
    {{RelationalPackingPolicy::Duet, "duet", "POPL 2012 Algorithm 2"},
     {RelationalPackingPolicy::Impact, "impact", "PLDI 2014 finite-bound impact packing"},
     {RelationalPackingPolicy::LegacyDuetCapped, "legacy-duet-capped", "Legacy capped SVF event packing"}});
const Option<u32_t> RelationalOptions::DuetPackWidth(
    "ae-duet-pack-width", "Maximum number of coordinates in one legacy-duet-capped pack", 32);
const Option<bool> RelationalOptions::ClosurePacking(
    "ae-closure-packing", "Closure packing (D-036): uncapped components of octagonal-form dependencies", false);
const Option<bool> RelationalOptions::ReachErrorQueries(
    "ae-reach-error-queries", "Record calls to reach_error, __VERIFIER_error and __assert_fail as assert queries", false);
const Option<bool> RelationalOptions::BoxSplit(
    "ae-closure-box-split", "Integrated mode: drop from demanded packs the values Box proves constant or unreached", false);
const Option<bool> RelationalOptions::ClosureAllOps(
    "ae-closure-all-ops", "Closure: link every binary and unary operation (pre-D-036 rule)", false);
const Option<bool> RelationalOptions::ClosureBooleans(
    "ae-closure-booleans", "Closure: also link i1 values", false);
const Option<bool> RelationalOptions::AllocSize(
    "ae-alloc-size", "Size(o) prototype: heap allocation size operands as pack coordinates, checked at GEPs", false);
const Option<bool> RelationalOptions::LibcValueModels(
    "ae-libc-values", "Use hosted GNU libc startup and value models", false);
const Option<bool> RelationalOptions::NullableExternalReturns(
    "ae-nullable-external-returns",
    "Include NULL in nullable library returns and refine NULL comparisons", true);
const Option<bool> RelationalOptions::SearchInteriorReturns(
    "ae-search-interior-returns",
    "Allow unknown interior addresses in library search and tokenizer returns", true);
const Option<bool> RelationalOptions::JoinGepOffsets(
    "ae-join-gep-offsets", "Join detector offsets for each GEP field object", true);
const Option<bool> RelationalOptions::UnclampedDetectorOffsets(
    "ae-unclamped-detector-offsets", "Use signed, unclamped byte offsets in the overflow detector", true);
const Option<bool> RelationalOptions::DynamicExtentCeiling(
    "ae-dynamic-extent-ceiling", "Keep the field-limit proof ceiling for dynamic allocation extents", false);
const Option<bool> RelationalOptions::WalkMarkers(
    "ae-walk-markers", "Carry whole-object effects to late memory fields", true);
const Option<bool> RelationalOptions::UnroutedLoads(
    "ae-unrouted-loads", "Use an unknown value for reachable reads missing a memory route", true);
const Option<bool> RelationalOptions::AbsentTop(
    "ae-absent-top", "Decision B (Room #4542, #4574, #4671; default on in the v2.5 candidate, #4724): a field a merge pulls from one route source and finds "
    "absent in another source without a walk marker may be uninitialized; reads of such cells join the type's full "
    "value; walk markers are resolved at reads only", true);
const Option<bool> RelationalOptions::DepOrder(
    "ae-dep-order", "Dependence order (DEP-ORDER.md, D-067, D-068): the in-edge facets travel on their own def-use, "
    "so a node that cannot change them reads them at its nearest writers. Full-sparse Box only; needs "
    "-ae-walk-markers=false and -ae-absent-top", false);
const Option<bool> RelationalOptions::ExternalGlobals(
    "ae-external-globals", "Join the full value into every read of a declaration-only global", true);
const Option<bool> RelationalOptions::WidenLoopValues(
    "ae-widen-loop-values", "Join every abstract state facet at widening points", true);
const Option<u32_t> RelationalOptions::LoopAddressGrowth(
    "ae-loop-address-growth", "Address growth steps before widening to all fields (0 keeps joins)", 2);
const Option<bool> RelationalOptions::HostedArgv(
    "ae-hosted-argv", "Model the hosted main argument vector and its extent", false);
const Option<bool> RelationalOptions::GetoptBounds(
    "ae-getopt-bounds", "Model optind for a hosted GNU getopt sequence", false);
const Option<bool> RelationalOptions::StrlenBound(
    "ae-strlen-bound", "Bound strlen results on proved in-object reads", false);
const Option<bool> RelationalOptions::IntegratedReuse(
    "ae-integrated-reuse", "Integrated mode: forced functions reuse pass-1 Box states; only affected components re-run", false);
const Option<bool> RelationalOptions::DumpPacks(
    "ae-dump-packs", "Print the relational packs", false);
const Option<bool> RelationalOptions::PostCheck(
    "ae-relational-post", "Check that every relational pack version is a post-fixpoint", false);
const Option<std::string> RelationalOptions::Demand(
    "ae-relational-demand", "Box query ledger; keep only packs that Box-May numeric queries read", "");
const Option<bool> RelationalOptions::Integrated(
    "ae-relational-integrated", "On-demand packing in one process: Box pass, then relational pass on demanded packs", false);

const OptionMap<u32_t> RelationalOptions::StringModel(
    "ae-string-model", "String and byte-copy models (Room #5006)", 0,
    {{0, "precise", "walk string cells for strlen and copy strings cell by cell (default)"},
     {1, "coarse", "IKOS-style: strlen returns [0, max allocation size - 1] (offset taken as 0) or [0, +inf) without a walk, and checks see "
                   "[0, +inf); strcpy/strcat/strncat havoc every destination base"}});

bool RelationalOptions::coarseStrings()
{
    return StringModel() == 1;
}

bool RelationalOptions::usesPublishedPacking()
{
    return !ClosurePacking() && Packing() != RelationalPackingPolicy::LegacyDuetCapped;
}
}
