//===- RelationalOptions.cpp -- Options of the relational overlay --------===//
// SPDX-License-Identifier: AGPL-3.0-or-later
#include "AE/Svfexe/RelationalOptions.h"

namespace SVF
{
const Option<bool> RelationalOptions::Enabled(
    "ae-relational", "Run the packed Octagon analysis on the native interpreter", false);
const Option<u32_t> RelationalOptions::DuetPackWidth(
    "ae-duet-pack-width", "Maximum number of coordinates in one DUET pack", 32);
const Option<bool> RelationalOptions::DumpPacks(
    "ae-dump-packs", "Print the relational packs", false);
const Option<bool> RelationalOptions::PostCheck(
    "ae-relational-post", "Check that every relational pack version is a post-fixpoint", false);
const Option<std::string> RelationalOptions::Demand(
    "ae-relational-demand", "Box query ledger; keep only packs that Box-May numeric queries read", "");
const Option<bool> RelationalOptions::Integrated(
    "ae-relational-integrated", "On-demand packing in one process: Box pass, then relational pass on demanded packs", false);
}
