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
#include <string>
#include <tuple>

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

private:
    using Key = std::tuple<unsigned, unsigned, std::string>;
    std::map<Key, bool> queries_; // value: alarmed
    std::map<Key, std::string> sites_;
};
}
#endif
