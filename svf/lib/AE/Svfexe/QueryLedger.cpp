//===- QueryLedger.cpp -- Per-query outcomes of the AE detectors ---------===//
// SPDX-License-Identifier: AGPL-3.0-or-later
#include "AE/Svfexe/QueryLedger.h"
#include "Graphs/ICFG.h"
#include "SVFValues/SVFStatements.h"
#include <fstream>

using namespace SVF;

const Option<std::string> QueryLedger::Path(
    "ae-query-ledger", "Write every detector query and its outcome (Safe, May) as TSV", "");

bool QueryLedger::enabled()
{
    return !Path().empty();
}

QueryLedger& QueryLedger::instance()
{
    static QueryLedger ledger;
    return ledger;
}

void QueryLedger::visit(const ICFGNode* node, const SVFStmt* stmt, const char* kind)
{
    if (!enabled() || !node)
        return;
    const Key key{node->getId(), stmt ? stmt->getEdgeID() : 0, kind};
    queries_.emplace(key, false);
    if (!sites_.count(key))
        sites_[key] = node->getSourceLoc();
}

void QueryLedger::alarm(const ICFGNode* node, const SVFStmt* stmt, const char* kind)
{
    if (!enabled() || !node)
        return;
    const Key key{node->getId(), stmt ? stmt->getEdgeID() : 0, kind};
    queries_[key] = true;
    if (!sites_.count(key))
        sites_[key] = node->getSourceLoc();
}

void QueryLedger::write() const
{
    if (!enabled())
        return;
    std::ofstream out(Path());
    out << "node\tstatement\tkind\toutcome\tsite\n";
    for (const auto& [key, alarmed] : queries_)
        out << std::get<0>(key) << '\t' << std::get<1>(key) << '\t' << std::get<2>(key) << '\t'
            << (alarmed ? "May" : "Safe") << '\t' << sites_.at(key) << '\n';
}
