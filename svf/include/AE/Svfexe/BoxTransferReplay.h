// SPDX-License-Identifier: AGPL-3.0-or-later
#ifndef INCLUDE_AE_SVFEXE_BOXTRANSFERREPLAY_H_
#define INCLUDE_AE_SVFEXE_BOXTRANSFERREPLAY_H_

#include "AE/Core/NumericalDomain.h"
#include <map>
#include <optional>
#include <string>

namespace SVF
{
class BinaryOPStmt;
class CmpStmt;
class ValVar;

/// A Box transfer for an original IR instruction, recorded before the sparse
/// Box executor joins its result into the scalar definition table.
struct BoxTransferReplay
{
    enum Nullness { Unknown, Null, NonNull };
    struct Range
    {
        std::optional<std::int64_t> lower;
        std::optional<std::int64_t> upper;
        static std::optional<Range> fromInterval(const Interval&);
        bool matches(const Interval&) const;
        Interval interval() const;
    };

    unsigned opcode = 0;
    bool nullComparison = false;
    Range lhs, rhs, output;

    using Records = std::map<std::string, BoxTransferReplay, std::less<>>;
    static bool supports(const BinaryOPStmt&);
    static const ValVar* comparedWithNull(const CmpStmt&);
    static void record(Records&, const BinaryOPStmt&, const Interval& lhs,
                       const Interval& rhs, const Interval& output);
    static void recordNullComparison(Records&, const CmpStmt&, Nullness, const Interval&);
    static void write(const Records&);
    static Records read();
};
}

#endif
