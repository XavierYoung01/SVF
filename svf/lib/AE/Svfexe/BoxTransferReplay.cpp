// SPDX-License-Identifier: AGPL-3.0-or-later
#include "AE/Svfexe/BoxTransferReplay.h"
#include "Graphs/ICFGNode.h"
#include "SVFIR/SVFIR.h"
#include "Util/Options.h"
#include <charconv>
#include <fstream>
#include <iomanip>
#include <stdexcept>

namespace SVF
{
namespace
{
std::string path(bool child)
{
    std::string ledger = Options::AEQueryLedgerFile();
    if (child)
        ledger.resize(ledger.size() - 4);
    return ledger + ".box-may-run/transfers.tsv";
}

void writeBound(std::ostream& stream, const std::optional<std::int64_t>& bound)
{
    if (bound)
        stream << *bound;
    else
        stream << '*';
}

bool readBound(std::istream& stream, std::optional<std::int64_t>& bound)
{
    std::string token;
    if (!(stream >> token))
        return false;
    if (token == "*")
    {
        bound.reset();
        return true;
    }
    std::int64_t value = 0;
    const auto parsed = std::from_chars(token.data(), token.data() + token.size(), value);
    if (parsed.ec != std::errc{} || parsed.ptr != token.data() + token.size())
        return false;
    bound = value;
    return true;
}

bool readRange(std::istream& stream, BoxTransferReplay::Range& range)
{
    return readBound(stream, range.lower) && readBound(stream, range.upper) &&
           (!range.lower || !range.upper || *range.lower <= *range.upper);
}

bool stableIntraSite(const SVFStmt& statement)
{
    const auto* node = statement.getICFGNode();
    return SVFUtil::isa<IntraICFGNode>(node) && node->getSVFStmts().size() == 1 &&
           !node->getSemanticSite().empty();
}
}

std::optional<BoxTransferReplay::Range> BoxTransferReplay::Range::fromInterval(
    const Interval& value)
{
    if (value.isBottom())
        return std::nullopt;
    Range range;
    const auto encode = [](const Bound& source, std::optional<std::int64_t>& bound)
    {
        if (!source.isFinite())
            return true;
        std::int64_t result = 0;
        if (source.isStrict() || !source.value().tryToInt64(result))
            return false;
        bound = result;
        return true;
    };
    if (!encode(value.lower(), range.lower) || !encode(value.upper(), range.upper))
        return std::nullopt;
    return range;
}

bool BoxTransferReplay::Range::matches(const Interval& value) const
{
    const auto actual = fromInterval(value);
    return actual && actual->lower == lower && actual->upper == upper;
}

Interval BoxTransferReplay::Range::interval() const
{
    return Interval(lower ? Bound::finite(Rational(*lower)) : Bound::minusInfinity(),
                    upper ? Bound::finite(Rational(*upper)) : Bound::plusInfinity());
}

bool BoxTransferReplay::supports(const BinaryOPStmt& statement)
{
    if (!stableIntraSite(statement) || statement.getOpVar(0) == statement.getOpVar(1))
        return false;
    const auto integer = [](const SVFVar* value)
    {
        const auto* type = SVFUtil::dyn_cast<SVFIntegerType>(value->getType());
        return type && !type->isBoolean() && SVFUtil::isa<ValVar>(value);
    };
    return integer(statement.getRes()) && integer(statement.getOpVar(0)) &&
           integer(statement.getOpVar(1));
}

const ValVar* BoxTransferReplay::comparedWithNull(const CmpStmt& comparison)
{
    const auto predicate = comparison.getPredicate();
    if ((predicate != CmpStmt::ICMP_EQ && predicate != CmpStmt::ICMP_NE) ||
            !stableIntraSite(comparison))
        return nullptr;
    const auto isNull = [](const SVFVar* value)
    {
        return value->getId() == IRGraph::NullPtr || SVFUtil::isa<ConstNullPtrValVar>(value);
    };
    const auto* lhs = comparison.getOpVar(0);
    const auto* rhs = comparison.getOpVar(1);
    if (!lhs->isPointer() || !rhs->isPointer() || isNull(lhs) == isNull(rhs))
        return nullptr;
    return SVFUtil::dyn_cast<ValVar>(isNull(lhs) ? rhs : lhs);
}

void BoxTransferReplay::record(Records& records, const BinaryOPStmt& statement,
        const Interval& lhs, const Interval& rhs, const Interval& output)
{
    if (!supports(statement))
        return;
    const auto left = Range::fromInterval(lhs);
    const auto right = Range::fromInterval(rhs);
    const auto result = Range::fromInterval(output);
    if (left && right && result)
        records.insert_or_assign(statement.getICFGNode()->getSemanticSite(),
                                 BoxTransferReplay{statement.getOpcode(), false, *left, *right, *result});
}

void BoxTransferReplay::recordNullComparison(Records& records, const CmpStmt& comparison,
        Nullness value, const Interval& output)
{
    const auto result = Range::fromInterval(output);
    if (result)
        records.insert_or_assign(comparison.getICFGNode()->getSemanticSite(),
                                 BoxTransferReplay{comparison.getPredicate(), true,
                                                   {value, value}, {}, *result});
}

void BoxTransferReplay::write(const Records& records)
{
    std::ofstream output(path(true), std::ios::out | std::ios::trunc);
    output << "box-transfer-v3 " << std::quoted(Options::AEQueryInputID()) << '\n';
    for (const auto& [site, transfer] : records)
    {
        output << std::quoted(site) << '\t' << transfer.opcode << '\t' << transfer.nullComparison;
        for (const auto* range : {&transfer.lhs, &transfer.rhs, &transfer.output})
        {
            output << '\t';
            writeBound(output, range->lower);
            output << '\t';
            writeBound(output, range->upper);
        }
        output << '\n';
    }
    output.close();
    if (!output)
        throw std::runtime_error("could not write Box transfer table");
}

BoxTransferReplay::Records BoxTransferReplay::read()
{
    const auto invalid = [] { return std::runtime_error("invalid Box transfer table"); };
    std::ifstream input(path(false));
    std::string schema, identity;
    if (!(input >> schema >> std::quoted(identity)) || schema != "box-transfer-v3" ||
            identity != Options::AEQueryInputID())
        throw invalid();
    Records records;
    std::string site;
    while (input >> std::ws && input.peek() != std::char_traits<char>::eof())
    {
        BoxTransferReplay entry;
        if (!(input >> std::quoted(site) >> entry.opcode >> entry.nullComparison) ||
                !readRange(input, entry.lhs) || !readRange(input, entry.rhs) ||
                !readRange(input, entry.output) || site.empty() ||
                !records.emplace(site, entry).second)
            throw invalid();
    }
    if (input.bad())
        throw invalid();
    return records;
}
}
