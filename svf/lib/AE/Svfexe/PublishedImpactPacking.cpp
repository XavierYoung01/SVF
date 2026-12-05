//===- PublishedImpactPacking.cpp -- Finite octagon impact pre-analysis -===//
// SPDX-License-Identifier: AGPL-3.0-or-later
#include "AE/Svfexe/PublishedPacking.h"
#include "AE/Svfexe/AbstractInterpretation.h"
#include "AE/Svfexe/RelationalOptions.h"
#include "Graphs/ICFG.h"
#include "SVFValues/SVFStatements.h"
#include "Util/SVFUtil.h"
#include <deque>
#include <tuple>

using namespace SVF;

namespace
{
using SignedVariable = std::pair<Variable, bool>;
using Arc = std::pair<SignedVariable, SignedVariable>;
using Dependencies = std::set<Variable>;

SignedVariable opposite(SignedVariable variable)
{
    return {variable.first, !variable.second};
}

std::optional<Arc> bound(const LinearExpression& expression)
{
    const auto& terms = expression.terms();
    if (terms.empty() || terms.size() > 2)
        return std::nullopt;
    const auto first = terms.begin();
    const SignedVariable to{first->first, first->second > Rational(0)};
    if (terms.size() == 1)
        return Arc{opposite(to), to};
    const auto second = std::next(first);
    if (first->second != second->second && first->second != -second->second)
        return std::nullopt;
    return Arc{{second->first, second->second < Rational(0)}, to};
}

// Absent off-diagonal entries are Top. The implicit diagonal is F.
class FiniteBounds
{
public:
    std::optional<Dependencies> finite(const Arc& arc) const
    {
        if (arc.first == arc.second)
            return Dependencies{arc.first.first};
        const auto entry = finite_.find(arc);
        return entry == finite_.end() ? std::nullopt : std::optional<Dependencies>(entry->second);
    }

    void assume(const PackingSource::Guard& guard)
    {
        for (const auto& inequality : guard.bounds)
            if (const auto edge = bound(inequality))
            {
                const Dependencies endpoints{edge->first.first, edge->second.first};
                add(*edge, endpoints);
                add({opposite(edge->second), opposite(edge->first)}, endpoints);
            }
    }

    void assign(Variable target, const std::optional<LinearExpression>& expression)
    {
        // Retain the closed input for relational substitutions.
        const bool copy = expression && expression->terms().size() == 1;
        const auto old = copy ? finite_ : decltype(finite_) {};
        for (auto it = finite_.begin(); it != finite_.end();)
        {
            if (it->first.first.first == target || it->first.second.first == target)
                it = finite_.erase(it);
            else
                ++it;
        }
        if (!expression)
            return;
        const auto& terms = expression->terms();
        if (terms.empty())
        {
            const SignedVariable positive{target, true};
            add({opposite(positive), positive}, {target});
            add({positive, opposite(positive)}, {target});
            return;
        }
        if (terms.size() != 1 ||
                (terms.begin()->second != Rational(1) && terms.begin()->second != Rational(-1)))
            return;

        const Variable source = terms.begin()->first;
        const bool preserveSign = terms.begin()->second == Rational(1);
        const auto insertImage = [&](const Arc& arc, const Dependencies& dependencies)
        {
            const auto image = [&](SignedVariable coordinate)
            {
                return SignedVariable{target, coordinate.second == preserveSign};
            };
            if (arc.first.first == source && arc.second.first == source)
                insert({image(arc.first), image(arc.second)}, dependencies, {target, source});
            if (source == target)
                return;
            if (arc.first.first == source && arc.second.first != target)
                insert({image(arc.first), arc.second}, dependencies, {target, source});
            if (arc.second.first == source && arc.first.first != target)
                insert({arc.first, image(arc.second)}, dependencies, {target, source});
        };
        for (const auto& [arc, dependencies] : old)
            insertImage(arc, dependencies);
        for (bool positive :
                {
                    false, true
                })
        {
            const SignedVariable coordinate{source, positive};
            insertImage({coordinate, coordinate}, {source});
        }
    }

    bool join(const FiniteBounds& other)
    {
        bool changed = false;
        for (auto it = finite_.begin(); it != finite_.end();)
        {
            const auto rhs = other.finite_.find(it->first);
            if (rhs == other.finite_.end())
            {
                it = finite_.erase(it);
                changed = true;
            }
            else
            {
                const auto size = it->second.size();
                it->second.insert(rhs->second.begin(), rhs->second.end());
                changed |= size != it->second.size();
                ++it;
            }
        }
        return changed;
    }

private:
    void insert(const Arc& arc, const Dependencies& first, const Dependencies& second)
    {
        if (arc.first != arc.second)
        {
            auto& dependencies = finite_[arc];
            dependencies.insert(first.begin(), first.end());
            dependencies.insert(second.begin(), second.end());
        }
    }

    // Close a closed matrix after adding one finite edge. A new path consists
    // of an old prefix, the edge and an old suffix. Repeated visits to the edge
    // can also use the old path from its destination back to its source.
    void add(const Arc& edge, Dependencies dependencies)
    {
        if (edge.first == edge.second)
            return;
        if (const auto back = finite({edge.second, edge.first}))
            dependencies.insert(back->begin(), back->end());
        std::vector<std::pair<SignedVariable, Dependencies>> predecessors{{edge.first, {}}};
        std::vector<std::pair<SignedVariable, Dependencies>> successors{{edge.second, {}}};
        for (const auto& [arc, members] : finite_)
        {
            if (arc.second == edge.first)
                predecessors.emplace_back(arc.first, members);
            if (arc.first == edge.second)
                successors.emplace_back(arc.second, members);
        }
        for (const auto& [source, left] : predecessors)
        {
            Dependencies prefix = dependencies;
            prefix.insert(left.begin(), left.end());
            for (const auto& [target, right] : successors)
                insert({source, target}, prefix, right);
        }
    }

    std::map<Arc, Dependencies> finite_;
};

template <typename Key, typename Value>
const Value* find(const std::map<Key, Value>& map, Key key)
{
    const auto found = map.find(key);
    return found == map.end() ? nullptr : &found->second;
}
}

RelationPacking SVF::publishedImpactPacking(const PackingSource& source, ICFG& cfg,
        AbstractInterpretation& intervals)
{
    std::map<NodeID, Variable> objectVariables;
    for (const auto& [variable, symbol] : source.symbols)
        if (symbol.integer && variable.role() == Variable::Role::ObjectContent)
            objectVariables.emplace(variable.id(), variable);
    std::map<const ICFGNode*, FiniteBounds> input;
    std::deque<const ICFGNode*> pending;
    std::set<const ICFGNode*> queued;
    const auto propagate = [&](const ICFGNode* node, const FiniteBounds& value)
    {
        const auto [state, first] = input.emplace(node, value);
        if ((first || state->second.join(value)) && queued.insert(node).second)
            pending.push_back(node);
    };
    const auto* global = cfg.getGlobalICFGNode();
    propagate(global, FiniteBounds{});
    auto roots = intervals.collectProgEntryFuns();
    std::vector<const ICFGNode*> entryNodes;
    while (!roots.empty())
        entryNodes.push_back(cfg.getFunEntryICFGNode(roots.pop()));

    while (!pending.empty())
    {
        const ICFGNode* node = pending.front();
        pending.pop_front();
        queued.erase(node);
        FiniteBounds output = input.at(node);
        if (const auto* assignments = find(source.writes, node))
            for (const auto& assignment : *assignments)
            {
                if (!assignment.weak)
                {
                    for (Variable target : assignment.modified)
                        if (source.symbols.at(target).integer)
                            output.assign(target, assignment.expression);
                    continue;
                }
                // The write can affect one of the possible targets. Joining
                // the simultaneous update with identity misses single writes.
                const FiniteBounds previous = output;
                for (Variable target : assignment.modified)
                    if (source.symbols.at(target).integer)
                    {
                        FiniteBounds alternative = previous;
                        alternative.assign(target, assignment.expression);
                        output.join(alternative);
                    }
            }
        if (source.unknownWrites.count(node) && intervals.hasAbsState(node))
            for (const auto* stmt : node->getSVFStmts())
                if (const auto* store = SVFUtil::dyn_cast<StoreStmt>(stmt))
                {
                    const auto targets = intervals.getAddressSet(store->getLHSVar(), node);
                    if (targets.hasUnknownObject() || !targets.isFinite())
                    {
                        for (const auto& [variable, symbol] : source.symbols)
                            if (symbol.integer)
                                output.assign(variable, std::nullopt);
                    }
                    else
                        for (const Location target : targets)
                        {
                            const auto found = objectVariables.find(target.id());
                            if (!target.isNull() && found != objectVariables.end())
                                output.assign(found->second, std::nullopt);
                        }
                }
        if (const auto* guard = find(source.nodeGuards, node))
            output.assume(*guard);
        if (node == global)
            for (const auto* entry : entryNodes)
                propagate(entry, output);

        for (const ICFGEdge* edge : node->getOutEdges())
        {
            const auto* successor = edge->getDstNode();
            if (successor != global && !intervals.getAnalyzedNodes().count(successor))
                continue;
            if (const auto* guard = find(source.edgeGuards, edge))
            {
                FiniteBounds refined = output;
                refined.assume(*guard);
                propagate(successor, refined);
            }
            else
                propagate(successor, output);
        }
    }

    std::set<std::vector<Variable>> packs;
    std::set<Variable> selected;
    for (const auto& query : source.queries)
    {
        const auto* state = find(input, query.node);
        const auto arc = bound(query.expression);
        if (!state || !arc)
            continue;
        const auto dependencies = state->finite(*arc);
        if (RelationalOptions::DumpPacks())
        {
            SVFUtil::outs() << "AE_IMPACT_QUERY " << query.node->getId() << " " << (dependencies ? "F" : "Top");
            if (dependencies)
                for (Variable variable : *dependencies)
                    SVFUtil::outs() << " " << source.symbols.at(variable).name << "#" << variable.id();
            SVFUtil::outs() << '\n';
        }
        if (dependencies)
        {
            packs.emplace(dependencies->begin(), dependencies->end());
            selected.insert(dependencies->begin(), dependencies->end());
        }
    }
    for (const auto& [variable, symbol] : source.symbols)
        if (!selected.count(variable))
            packs.insert({variable});
    return RelationPacking(packs.begin(), packs.end());
}
