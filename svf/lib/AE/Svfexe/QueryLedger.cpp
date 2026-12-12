//===- QueryLedger.cpp -- Per-query outcomes of the AE detectors ---------===//
// SPDX-License-Identifier: AGPL-3.0-or-later
#include <mutex>
#include "AE/Core/HotCounters.h"
#include "AE/Svfexe/QueryLedger.h"
#include "AE/Svfexe/SummaryCache.h"
#include "Graphs/ICFG.h"
#include "SVFValues/SVFStatements.h"
#include "SVFValues/SVFVariables.h"
#include "Util/SVFUtil.h"
#include <algorithm>
#include <fstream>

using namespace SVF;

namespace
{
/// Identity that does not depend on SVFIR node numbering: function, block
/// index, node index in the block and statement index in the node.
std::string stableIdentity(const ICFGNode* node, const SVFStmt* stmt)
{
    std::string id = node->getFun() ? node->getFun()->getName() : std::string("<global>");
    if (const SVFBasicBlock* bb = node->getBB())
    {
        if (const FunObjVar* fun = bb->getFunction())
        {
            const auto& bbs = fun->getReachableBBs();
            id += "|b" + std::to_string(std::find(bbs.begin(), bbs.end(), bb) - bbs.begin());
        }
        const auto& nodes = bb->getICFGNodeList();
        id += "|n" + std::to_string(std::find(nodes.begin(), nodes.end(), node) - nodes.begin());
    }
    else
        id += "|" + std::string(SVFUtil::isa<GlobalICFGNode>(node) ? "global" : "nobb");
    std::size_t index = 0;
    if (stmt)
        for (const SVFStmt* s : node->getSVFStmts())
        {
            if (s == stmt)
                break;
            ++index;
        }
    id += stmt ? "|s" + std::to_string(index) : std::string("|node");
    return id;
}
}

const Option<std::string> QueryLedger::Path(
    "ae-query-ledger", "Write every detector query and its outcome (Safe, Unknown, May) as TSV", "");

bool QueryLedger::enabled()
{
    return inMemory_ || !Path().empty();
}

QueryLedger& QueryLedger::instance()
{
    static QueryLedger ledger;
    return ledger;
}

namespace
{
/// Ledger rows are summary-cache effects: an answered activation replays them.
template <typename Run>
void recordLedgerEffect(Run&& run, char what, const ICFGNode* node, const SVFStmt* stmt,
                        const char* kind)
{
    summary::Journal::effect(std::forward<Run>(run), [&]
    {
        return static_cast<std::uint64_t>(std::hash<std::string>{}(
                                              std::string(1, what) + "|" + std::to_string(node->getId()) + "|" +
                                              std::to_string(stmt ? stmt->getEdgeID() : 0) + "|" + kind));
    });
}
}

namespace
{
std::recursive_mutex& ledgerMutex()
{
    static std::recursive_mutex mutex;
    return mutex;
}
} // namespace

void QueryLedger::visit(const ICFGNode* node, const SVFStmt* stmt, const char* kind)
{
    if (!enabled() || !node)
        return;
    hot::CountedLock<std::recursive_mutex> lock(ledgerMutex(), hot::LockLedger);
    recordLedgerEffect([node, stmt, kind]
    {
        QueryLedger::instance().visit(node, stmt, kind);
    }, 'v', node, stmt, kind);
    const Key key{node->getId(), stmt ? stmt->getEdgeID() : 0, kind};
    if (summary::Journal::recording() && !queries_.count(key))
        summary::Journal::noteOutcomeChange();
    firstPass_.emplace(key, pass_);
    auto& pass = passOf_[key];
    if (pass != pass_ && resettable_.count(key))
        queries_[key] = false;
    else
        queries_.emplace(key, false);
    pass = pass_;
    if (!sites_.count(key))
        sites_[key] = stableIdentity(node, stmt) + "\t" + node->getSourceLoc();
}

void QueryLedger::alarm(const ICFGNode* node, const SVFStmt* stmt, const char* kind)
{
    if (!enabled() || !node)
        return;
    hot::CountedLock<std::recursive_mutex> lock(ledgerMutex(), hot::LockLedger);
    recordLedgerEffect([node, stmt, kind]
    {
        QueryLedger::instance().alarm(node, stmt, kind);
    }, 'a', node, stmt, kind);
    const Key key{node->getId(), stmt ? stmt->getEdgeID() : 0, kind};
    // A later pass (integrated on-demand) only refines the queries it may
    // reset; every other query already visited keeps the outcome of the sound
    // earlier pass, so transient states of the refining pass cannot add alarms.
    const auto first = firstPass_.find(key);
    if (first != firstPass_.end() && first->second < pass_ &&
            !resettable_.count(key))
        return;
    if (summary::Journal::recording())
    {
        const auto previous = queries_.find(key);
        if (previous == queries_.end() || !previous->second)
            summary::Journal::noteOutcomeChange();
    }
    firstPass_.emplace(key, pass_);
    passOf_[key] = pass_;
    queries_[key] = true;
    if (!sites_.count(key))
        sites_[key] = stableIdentity(node, stmt) + "\t" + node->getSourceLoc();
}

void QueryLedger::markUnchecked(const ICFGNode* node, const SVFStmt* stmt, const char* kind)
{
    if (!enabled() || !node)
        return;
    hot::CountedLock<std::recursive_mutex> lock(ledgerMutex(), hot::LockLedger);
    recordLedgerEffect([node, stmt, kind]
    {
        QueryLedger::instance().markUnchecked(node, stmt, kind);
    }, 'u', node, stmt, kind);
    // The mark depends only on the callee, so passes and resets leave it alone.
    unchecked_.insert(Key{node->getId(), stmt ? stmt->getEdgeID() : 0, kind});
}

std::vector<QueryLedger::Key> QueryLedger::alarmed() const
{
    std::vector<Key> keys;
    for (const auto& [key, alarm] : queries_)
        if (alarm)
            keys.push_back(key);
    return keys;
}

void QueryLedger::write() const
{
    if (Path().empty())
        return;
    std::ofstream out(Path());
    out << "node\tstatement\tkind\toutcome\tstable\tsite\n";
    for (const auto& [key, alarmed] : queries_)
        out << std::get<0>(key) << '\t' << std::get<1>(key) << '\t' << std::get<2>(key) << '\t'
            << (alarmed ? "May" : unchecked_.count(key) ? "Unknown" : "Safe") << '\t' << sites_.at(key) << '\n';
}
