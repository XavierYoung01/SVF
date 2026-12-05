//===- PublishedImpactPacking.cpp -- Finite octagon impact pre-analysis -===//
// SPDX-License-Identifier: AGPL-3.0-or-later
#include "AE/Svfexe/PublishedPacking.h"
#include "AE/Svfexe/AbstractInterpretation.h"
#include "AE/Svfexe/RelationalOptions.h"
#include "Graphs/ICFG.h"
#include "Graphs/PAG.h"
#include "SVFValues/SVFStatements.h"
#include "Util/SVFUtil.h"
#include <algorithm>
#include <deque>
#include <tuple>
#include <limits>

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
        const auto transfer = [&](const auto& bounds)
        {
            for (const auto& inequality : bounds)
                if (const auto edge = bound(inequality))
                {
                    const Dependencies endpoints{edge->first.first, edge->second.first};
                    add(*edge, endpoints);
                    add({opposite(edge->second), opposite(edge->first)}, endpoints);
                }
        };
        transfer(guard.bounds);
        transfer(guard.unsignedBounds);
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
    using Callers = std::vector<const CallICFGNode*>;
    using Point = std::pair<const ICFGNode*, Callers>;
    std::map<Point, FiniteBounds> input;
    std::deque<Point> pending;
    std::set<Point> queued;
    const auto propagate = [&](Point point, const FiniteBounds& value)
    {
        const auto [state, first] = input.emplace(point, value);
        if ((first || state->second.join(value)) && queued.insert(point).second)
            pending.push_back(std::move(point));
    };
    const auto* global = cfg.getGlobalICFGNode();
    propagate({global, {}}, FiniteBounds{});
    auto roots = intervals.collectProgEntryFuns();
    std::vector<const ICFGNode*> entryNodes;
    while (!roots.empty())
        entryNodes.push_back(cfg.getFunEntryICFGNode(roots.pop()));

    const auto numeric = [&](Variable v)
    {
        const auto found = source.symbols.find(v);
        return found == source.symbols.end() ? source.callValues.count(v) != 0 : found->second.integer;
    };
    const auto apply = [&](FiniteBounds& state, const std::vector<PackingSource::Assignment>& assignments)
    {
        for (const auto& assignment : assignments)
        {
            if (!assignment.alternatives.empty())
            {
                const auto previous = state;
                std::optional<FiniteBounds> joined;
                for (const auto& expression : assignment.alternatives)
                {
                    auto alternative = previous;
                    for (const auto target : assignment.modified)
                        if (numeric(target))
                            alternative.assign(target, expression);
                    if (joined)
                        joined->join(alternative);
                    else
                        joined = std::move(alternative);
                }
                if (assignment.weak)
                    joined->join(previous);
                state = std::move(*joined);
                continue;
            }
            if (!assignment.weak)
            {
                for (Variable target : assignment.modified)
                    if (numeric(target))
                        state.assign(target, assignment.expression);
                continue;
            }
            // Join each possible single-target store, including identity for
            // targets whose concrete abstract location was not updated.
            const FiniteBounds previous = state;
            for (Variable target : assignment.modified)
                if (numeric(target))
                {
                    FiniteBounds alternative = previous;
                    alternative.assign(target, assignment.expression);
                    state.join(alternative);
                }
        }
    };

    const auto applyPhis = [&](FiniteBounds& state, const std::vector<PackingSource::Assignment>& assignments)
    {
        if (assignments.size() == 1)
        {
            apply(state, assignments);
            return;
        }
        std::uint64_t scratch = 1;
        for (const auto& [variable, symbol] : source.symbols)
            scratch = std::max(scratch, std::uint64_t(variable.id()) + 1);
        for (const Variable variable : source.callValues)
            scratch = std::max(scratch, std::uint64_t(variable.id()) + 1);
        std::vector<std::pair<Variable, Variable>> copies;
        for (const auto& assignment : assignments)
            for (const Variable target : assignment.modified)
                if (numeric(target))
                {
                    assert(scratch <= std::numeric_limits<NodeID>::max() && "phi coordinate overflow");
                    const Variable before(static_cast<NodeID>(scratch++));
                    state.assign(before, assignment.expression);
                    copies.emplace_back(target, before);
                }
        for (const auto& [target, before] : copies)
            state.assign(target, LinearExpression(before));
        for (const auto& [target, before] : copies)
            state.assign(before, std::nullopt);
    };

    const auto havocAll = [&](FiniteBounds& output)
    {
        for (const auto& [variable, symbol] : source.symbols)
            if (symbol.integer)
                output.assign(variable, std::nullopt);
        for (Variable transport : source.callValues)
            output.assign(transport, std::nullopt);
    };
    const auto havocTargets = [&](FiniteBounds& output, AddressSet targets, const ICFGNode* node,
                                   bool followPointees)
    {
        const auto* pag = PAG::getPAG();
        if (!targets.isFinite() || targets.isBottom())
        {
            havocAll(output);
            return;
        }
        std::deque<Location> unresolved(targets.begin(), targets.end());
        std::set<Location> visited;
        while (!unresolved.empty())
        {
            const auto target = unresolved.front();
            unresolved.pop_front();
            if (target.isNull() || !visited.insert(target).second)
                continue;
            if (pag->isNullOrBlkObj(target.id()))
            {
                havocAll(output);
                return;
            }
            const auto found = objectVariables.find(target.id());
            if (found != objectVariables.end())
                output.assign(found->second, std::nullopt);
            if (followPointees)
            {
                const auto pointerFields = PAG::getPAG()->getAllFieldsObjVars(target.id());
                for (NodeID field : pointerFields)
                {
                    const auto contents = intervals.getMemoryAddressSet(Location(field), node);
                    if (!contents.isFinite() && !contents.isBottom())
                    {
                        havocAll(output);
                        return;
                    }
                    if (contents.isFinite())
                        unresolved.insert(unresolved.end(), contents.begin(), contents.end());
                }
            }
        }
    };
    std::set<Point> recursivePoints;

    while (!pending.empty())
    {
        Point point = std::move(pending.front());
        pending.pop_front();
        queued.erase(point);
        const auto& [node, context] = point;
        FiniteBounds output = input.at(point);
        if (const auto* assignments = find(source.beforeWrites, node))
            apply(output, *assignments);
        if (const auto* assignments = find(source.writes, node))
            apply(output, *assignments);
        if (source.unknownWrites.count(node) && intervals.hasAbsState(node))
            for (const auto* stmt : node->getSVFStmts())
                if (const auto* store = SVFUtil::dyn_cast<StoreStmt>(stmt))
                {
                    havocTargets(output, intervals.getAddressSet(store->getLHSVar(), node), node, false);
                }
        if (const auto* effects = find(source.externalWrites, node); effects && intervals.hasAbsState(node))
        {
            if (effects->unknown)
                havocAll(output);
            else
                for (const auto* pointer : effects->pointers)
                    havocTargets(output, intervals.getAddressSet(pointer, node), node, effects->followPointees);
        }
        if (const auto* guard = find(source.nodeGuards, node))
            output.assume(*guard);
        if (node == global)
            for (const auto* entry : entryNodes)
                propagate({entry, {}}, output);

        const auto* call = SVFUtil::dyn_cast<CallICFGNode>(node);
        bool entersCallee = false;
        bool recursiveCall = false;
        if (call)
            for (const ICFGEdge* edge : node->getOutEdges())
                if (edge->isCallCFGEdge() && intervals.getAnalyzedNodes().count(edge->getDstNode()))
                {
                    const auto* callee = edge->getDstNode()->getFun();
                    const auto inContext = std::any_of(context.begin(), context.end(), [&](const auto* caller)
                    {
                        return caller->getFun() == callee;
                    });
                    if (node->getFun() == callee || inContext)
                    {
                        recursiveCall = true;
                        recursivePoints.insert(point);
                        continue;
                    }
                    entersCallee = true;
                    Callers calleeContext = context;
                    calleeContext.push_back(call);
                    FiniteBounds arguments = output;
                    if (const auto* binding = find(source.callBindings, edge))
                        apply(arguments, *binding);
                    propagate({edge->getDstNode(), std::move(calleeContext)}, arguments);
                }
        for (const ICFGEdge* edge : node->getOutEdges())
        {
            const auto* successor = edge->getDstNode();
            if (edge->isCallCFGEdge() || (successor != global && !intervals.getAnalyzedNodes().count(successor)))
                continue;
            Callers successorContext = context;
            FiniteBounds next = output;
            if (const auto* ret = SVFUtil::dyn_cast<RetCFGEdge>(edge))
            {
                if (context.empty() || ret->getCallSite() != context.back())
                    continue;
                successorContext.pop_back();
                if (const auto* binding = find(source.callBindings, edge))
                    apply(next, *binding);
            }
            if (call && successor == call->getRetICFGNode())
            {
                if (recursiveCall)
                {
                    // The paper inlines the relevant acyclic calls. A
                    // recursive call without such an expansion has Top effects.
                    next = FiniteBounds{};
                }
                else if (entersCallee)
                    continue;
            }
            if (const auto* guard = find(source.edgeGuards, edge))
                next.assume(*guard);
            if (const auto* assignments = find(source.edgeWrites, edge))
                applyPhis(next, *assignments);
            propagate({successor, std::move(successorContext)}, next);
        }
    }

    if (RelationalOptions::DumpPacks())
        SVFUtil::outs() << "AE_IMPACT_RECURSIVE_REENTRY " << recursivePoints.size() << '\n';

    std::set<const ICFGNode*> queried;
    for (const auto& query : source.queries)
        queried.insert(query.node);
    std::map<const ICFGNode*, FiniteBounds> queryValues;
    for (const auto& [point, state] : input)
        if (queried.count(point.first))
        {
            const auto [found, fresh] = queryValues.emplace(point.first, state);
            if (!fresh)
                found->second.join(state);
        }
    for (auto& [node, value] : queryValues)
        if (const auto* assignments = find(source.beforeWrites, node))
            apply(value, *assignments);
    std::set<std::vector<Variable>> packs;
    std::set<Variable> selected;
    for (const auto& query : source.queries)
    {
        auto local = query.context ? input.find({query.node, *query.context}) : input.end();
        std::optional<FiniteBounds> contextual;
        if (local != input.end())
        {
            contextual = local->second;
            if (const auto* assignments = find(source.beforeWrites, query.node))
                apply(*contextual, *assignments);
        }
        const auto* state = query.context ? (contextual ? &*contextual : nullptr)
                            : find(queryValues, query.node);
        const auto arc = bound(query.expression);
        if (RelationalOptions::DumpPacks())
        {
            auto& out = SVFUtil::outs();
            out << "AE_IMPACT_QUERY_KEY " << query.node->getId();
            if (query.allocation)
                out << " site=" << *query.allocation << " ptr=" << query.accessPointer->getId()
                    << " gep=" << (query.accessGep ? query.accessGep->getEdgeID() : 0);
            if (query.context)
            {
                out << " context=";
                for (const auto* frame : *query.context)
                    out << frame->getId() << ',';
            }
            out << " expr=" << query.expression.toString()
                << " status=" << (!state ? "unreachable" : !arc ? "non_octagonal" : "emitted") << '\n';
        }
        if (!state || !arc)
            continue;
        auto dependencies = state->finite(*arc);
        if (dependencies)
        {
            for (auto it = dependencies->begin(); it != dependencies->end();)
                if (!source.symbols.count(*it))
                    it = dependencies->erase(it);
                else
                    ++it;
        }
        if (RelationalOptions::DumpPacks())
        {
            SVFUtil::outs() << "AE_IMPACT_QUERY " << query.node->getId() << " " << (dependencies ? "F" : "Top");
            if (dependencies)
                for (Variable variable : *dependencies)
                    SVFUtil::outs() << " " << source.symbols.at(variable).name << "#" << variable.id();
            SVFUtil::outs() << '\n';
        }
        if (dependencies && !dependencies->empty())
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
