//===- PublishedDuetPacking.cpp -- Farzan and Kincaid's Algorithm 2 -------===//
// SPDX-License-Identifier: AGPL-3.0-or-later
#include "AE/Svfexe/PublishedPacking.h"
#include <algorithm>

using namespace SVF;

RelationPacking SVF::publishedDuetPacking(const PackingSource& source)
{
    std::vector<Variable> vocabulary;
    for (const auto& [variable, symbol] : source.symbols)
        vocabulary.push_back(variable);

    std::vector<RelationEdge> edges;
    const auto merge = [&](const std::set<Variable>& variables)
    {
        if (variables.size() < 2)
            return;
        const auto first = variables.begin();
        const bool global = source.symbols.at(*first).global;
        if (!std::all_of(variables.begin(), variables.end(), [&](Variable member)
    {
        return source.symbols.at(member).global == global;
        }))
        return;
        for (auto member = std::next(first); member != variables.end(); ++member)
            edges.emplace_back(*first, *member);
    };

    for (const auto& assignment : source.assignments)
    {
        auto variables = assignment.modified;
        variables.insert(assignment.referenced.begin(), assignment.referenced.end());
        if (variables.size() == 2)
            merge(variables);
    }
    for (const auto& assume : source.assumes)
        merge(assume.referenced);

    return connectedComponentPacking(vocabulary, edges);
}
