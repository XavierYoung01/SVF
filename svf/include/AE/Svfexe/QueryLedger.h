//===- QueryLedger.h -- Per-query outcomes of the AE detectors -----------===//
// SPDX-License-Identifier: AGPL-3.0-or-later
//
// Records every detector check (T-107 N6): a query is May if any visit raised
// an alarm, Unknown if visited without a check (v2.4.3), Safe if visited
// without an alarm, Unreachable if never visited. The
// ledger only records; it never changes detection. It is written only when
// -ae-query-ledger is given.
#ifndef SVF_AE_QUERY_LEDGER_H
#define SVF_AE_QUERY_LEDGER_H

#include "Util/CommandLine.h"
#include <map>
#include <set>
#include <utility>
#include <string>
#include <tuple>
#include <vector>

namespace SVF
{
class ICFGNode;
class SVFStmt;

class QueryLedger
{
public:
    static const Option<std::string> Path;
    static bool enabled();
    /// Keep queries in memory even without -ae-query-ledger (the integrated
    /// on-demand mode selects its packs from them).
    static void enableInMemory() { inMemory_ = true; }
    static QueryLedger& instance();
    void visit(const ICFGNode* node, const SVFStmt* stmt, const char* kind);
    void alarm(const ICFGNode* node, const SVFStmt* stmt, const char* kind);
    /// v2.4.3 (Boss #4106): the query was visited but no check ran (an external
    /// call with a pointer operand and no model). Written Unknown unless alarmed.
    void markUnchecked(const ICFGNode* node, const SVFStmt* stmt, const char* kind);
    /// Write one row per query: node, statement, kind, outcome.
    void write() const;
    /// Start a new analysis pass: a query visited again takes the new pass's
    /// outcome; a query not visited again keeps its earlier outcome.
    using Key = std::tuple<unsigned, unsigned, std::string>;
    /// Only queries in resettable (node, statement, kind) may change outcome;
    /// all others keep their outcome from the earlier passes.
    void beginPass(std::set<Key> resettable)
    {
        ++pass_;
        resettable_ = std::move(resettable);
    }
    /// Queries alarmed so far (node, statement, kind).
    std::vector<Key> alarmed() const;

private:
    std::map<Key, bool> queries_; // value: alarmed
    std::set<Key> unchecked_; // outcome order: May > Unknown > Safe
    std::map<Key, unsigned> passOf_;
    /// Pass in which a query was first visited.
    std::map<Key, unsigned> firstPass_;
    unsigned pass_ = 0;
    std::set<Key> resettable_;
    std::map<Key, std::string> sites_;
    static inline bool inMemory_ = false;
};
}
#endif
