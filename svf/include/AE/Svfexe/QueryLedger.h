//===- QueryLedger.h -- Per-query outcomes of the AE detectors -----------===//
// SPDX-License-Identifier: AGPL-3.0-or-later
//
// Records every detector check (T-107 N6): a query is May if any visit raised
// an alarm, Safe if visited without one, Unreachable if never visited. The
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
    static QueryLedger& instance();
    void visit(const ICFGNode* node, const SVFStmt* stmt, const char* kind);
    void alarm(const ICFGNode* node, const SVFStmt* stmt, const char* kind);
    /// Write one row per query: node, statement, kind, outcome.
    void write() const;
    /// Start a new analysis pass: a query visited again takes the new pass's
    /// outcome; a query not visited again keeps its earlier outcome.
    /// Only queries in resettable (node, statement) may change outcome; all
    /// others keep the union of their outcomes over the passes.
    void beginPass(std::set<std::pair<unsigned, unsigned>> resettable)
    {
        ++pass_;
        resettable_ = std::move(resettable);
    }
    using Key = std::tuple<unsigned, unsigned, std::string>;
    /// Queries alarmed so far (node, statement, kind).
    std::vector<Key> alarmed() const;

private:
    std::map<Key, bool> queries_; // value: alarmed
    std::map<Key, unsigned> passOf_;
    /// Pass in which a query was first visited.
    std::map<Key, unsigned> firstPass_;
    unsigned pass_ = 0;
    std::set<std::pair<unsigned, unsigned>> resettable_;
    std::map<Key, std::string> sites_;
};
}
#endif
