#include <map>
#include <array>
#include <cstdio>
#include <unordered_map>
#include <chrono>
//===- SparseAbstractInterpretation.cpp -- Sparse Abstract Execution----//
//
//                     SVF: Static Value-Flow Analysis
//
// Copyright (C) <2013->  <Yulei Sui>
//

// This program is free software: you can redistribute it and/or modify
// it under the terms of the GNU Affero General Public License as published by
// the Free Software Foundation, either version 3 of the License, or
// (at your option) any later version.

// This program is distributed in the hope that it will be useful,
// but WITHOUT ANY WARRANTY; without even the implied warranty of
// MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
// GNU Affero General Public License for more details.

// You should have received a copy of the GNU Affero General Public License
// along with this program.  If not, see <http://www.gnu.org/licenses/>.
//
//===---------------------------------------------------------------------===//

#include "AE/Svfexe/SparseAbstractInterpretation.h"
#include "AE/Svfexe/NodeScalarReads.h"
#include "AE/Svfexe/ReadCheck.h"
#include "AE/Svfexe/RelationalOptions.h"

#include "Graphs/SVFG.h"
#include "Graphs/SparseObjGraph.h"
#include "MSSA/SVFGBuilder.h"
#include "Graphs/PAG.h"
#include "Util/Options.h"

#include <algorithm>
#include <cstdlib>
#include <iostream>
#include <iterator>
#include <optional>
#include <set>
#include <utility>

namespace SVF
{

// AE_READ_CHECK (diagnostic, Room #3045/#3049/#3193; scopes, task rule and line
// format in ReadCheck.h, shared with the pre-scheduled runtime, d494ec15): each
// scalar a node's transfer or merge reads must be defined at the node, written
// earlier in the current memo task, or be on the node's NodeScalarReads list,
// the list the memo key is built from. Reads while probing, collecting or
// installing a memo input are not checked. It sees only reads through the five
// SemiSparse getters (getInterval, getDefinedInterval, getAddressSet,
// hasAbsValue, numericalValueMayBeUninitialized). Prints AE_READ_MISS once per
// (node, variable, refused) and the totals at exit.
namespace readcheck
{
static Tally scalars("AE_READ_CHECK");
static std::map<std::string, std::size_t> kinds;
static const char* statementName(const SVFStmt* statement)
{
    static const char* const names[] = {"addr", "copy", "store", "load", "callpe", "retpe", "gep", "phi",
                                        "select", "cmp", "binary", "unary", "branch", "fork", "join"};
    const auto kind = static_cast<std::size_t>(statement->getEdgeKind());
    return kind < sizeof(names) / sizeof(names[0]) ? names[kind] : "other";
}
static std::string nodeShape(const ICFGNode* node)
{
    std::string shape = SVFUtil::isa<CallICFGNode>(node) ? "call" : SVFUtil::isa<RetICFGNode>(node) ? "ret"
                        : SVFUtil::isa<FunEntryICFGNode>(node) ? "entry" : SVFUtil::isa<FunExitICFGNode>(node) ? "exit"
                        : SVFUtil::isa<GlobalICFGNode>(node) ? "global" : "intra";
    for (const SVFStmt* statement : node->getSVFStmts())
        shape += std::string("+") + statementName(statement);
    return shape;
}
struct Report
{
    ~Report()
    {
        if (!on())
            return;
        scalars.ran();
        scalars.print();
        for (const auto& [kind, count] : kinds)
            std::fprintf(stderr, "AE_READ_CHECK_KIND %s distinct=%zu\n", kind.c_str(), count);
    }
};
static Report report;
} // namespace readcheck

const SVFVar* SemiSparseAbstractInterpretation::hostedArgvArgc() const
{
    if (!RelationalOptions::HostedArgv())
        return nullptr;
    static const SVFVar* const argc = [this]() -> const SVFVar*
    {
        for (const SVFStmt* statement : svfir->getSVFStmtSet(SVFStmt::Addr))
            if (const auto* address = SVFUtil::dyn_cast<AddrStmt>(statement);
                    address && address->isHostedArgv() && !address->getArrSize().empty())
                return address->getArrSize().front();
        return nullptr;
    }();
    return argc;
}

void SemiSparseAbstractInterpretation::readCheck(const ValVar* var, const ICFGNode* reader) const
{
    if (!readcheck::on() || readcheck::muted > 0 || !var)
        return;
    const ICFGNode* merging = readcheck::mergeNode;
    const ICFGNode* node = readcheck::readerNode(transferNode());
    if (!node)
        return;
    readcheck::scalars.read();
    const ICFGNode* stored = getICFGNode(var);
    if (var->getICFGNode() == node || stored == node || !adapter_.contains(*var))
        return;
    // A statement of the node writes it (a RetPE's target is stored at its
    // call node), or a node that already ran in this memo task stored it.
    for (const SVFStmt* definition : var->getInEdges())
        if (definition->getICFGNode() == node)
            return;
    if (readcheck::ranInTask(stored))
        return;
    bool listed = false;
    forEachScalarRead(*icfg, node, readHooks(), [&](const SVFVar* read, ScalarRead kind, const ICFGNode*)
    {
        if (listed || read != var)
            return;
        if (kind == ScalarRead::AllocationSize && !allocationSizeStateEnabled())
            return;
        listed = true;
    });
    if (listed)
        return;
    const bool refused = readcheck::taskRefused();
    if (!readcheck::scalars.miss(node->getId(), var->getId(), refused))
        return;
    const SVFStmt* definition = var->getInEdges().empty() ? nullptr : *var->getInEdges().begin();
    const std::string shape = std::string(merging ? "merge:" : readcheck::headNode ? "head:" : "") +
                              readcheck::nodeShape(node);
    const std::string kind = shape + " <- " + (definition ? readcheck::statementName(definition) : "none") +
                             (reader == node ? "" : " (reader elsewhere)") + (refused ? " refused" : "");
    ++readcheck::kinds[kind];
    const auto* call = SVFUtil::dyn_cast<CallICFGNode>(node);
    const FunObjVar* callee = call ? call->getCalledFunction() : nullptr;
    std::fprintf(stderr, "AE_READ_MISS node=%u fun=%s shape=%s callee=%s var=%u def_node=%u def=%s reader=%u "
                 "task=%u refused=%d\n",
                 node->getId(), node->getFun() ? node->getFun()->getName().c_str() : "-", shape.c_str(),
                 callee ? callee->getName().c_str() : "-", var->getId(), stored->getId(),
                 definition ? readcheck::statementName(definition) : "none", reader ? reader->getId() : 0,
                 readcheck::tasks.empty() ? 0 : readcheck::tasks.back().head->getId(), refused ? 1 : 0);
    readcheck::printPath("AE_READ_MISS");
}

static const Option<bool> PreserveFeasibleBranchMemory(
    "ae-preserve-feasible-branch-memory",
    "Keep unrefined memory when flow enters an arm whose memory refinement fails",
    true);

SemiSparseAbstractInterpretation::SemiSparseAbstractInterpretation()
{
    preAnalysis->initCycleValVars();
    for (const SVFStmt* statement : svfir->getSVFStmtSet(SVFStmt::Cmp))
    {
        const auto& cmp = *SVFUtil::cast<CmpStmt>(statement);
        const ValVar* operand = nullComparisonOperand(cmp);
        if (!operand || cmp.getRes()->getInEdges().size() != 1)
            continue;
        const auto* definition = getICFGNode(operand)->getBB();
        for (const SVFStmt* use : cmp.getRes()->getOutEdges())
        {
            const auto* branch = SVFUtil::dyn_cast<BranchStmt>(use);
            if (!branch || branch->getNumSuccessors() != 2 ||
                    branch->getSuccessorCondValue(0) != 1 ||
                    branch->getSuccessorCondValue(1) != 0)
                continue;
            const auto* source = branch->getICFGNode();
            const auto* function = source->getFun();
            if (!function || operand->getFunction() != function)
                continue;
            for (const auto& [successor, value] : branch->getSuccessors())
            {
                const auto* block = successor->getBB();
                // A single incoming ICFG edge makes block dominance imply
                // edge dominance. Ignore guards whose region can redefine p.
                if (!block || block == source->getBB() ||
                        successor->getInEdges().size() != 1 ||
                        (*successor->getInEdges().begin())->getSrcNode() != source ||
                        (definition && function->dominate(block, definition)))
                    continue;
                nullGuards_[operand].emplace_back(
                    block, (cmp.getPredicate() == CmpStmt::ICMP_EQ) == (value == 1));
            }
        }
    }
}

const ICFGNode* SemiSparseAbstractInterpretation::getICFGNode(const ValVar* var) const
{
    if (!var->getICFGNode())
        return icfg->getGlobalICFGNode();
    if (SVFUtil::isa<CallICFGNode>(var->getICFGNode()) && SVFUtil::isa<RetValPN>(var))
        return SVFUtil::cast<CallICFGNode>(var->getICFGNode())->getRetICFGNode();
    return var->getICFGNode();
}

SVF::Interval SemiSparseAbstractInterpretation::getInterval(const ValVar* var, const ICFGNode* reader)
{
    readCheck(var, reader);
    return Base::getInterval(var, getICFGNode(var));
}

SVF::Interval SemiSparseAbstractInterpretation::getDefinedInterval(const ValVar* var, const ICFGNode* reader)
{
    readCheck(var, reader);
    return Base::getDefinedInterval(var, getICFGNode(var));
}

SVF::AddressSet SemiSparseAbstractInterpretation::getAddressSet(const ValVar* var,
        const ICFGNode* use)
{
    readCheck(var, use);
    AddressSet value = Base::getAddressSet(var, getICFGNode(var));
    if (!var->isPointer() || !use->getBB() || value.isBottom() ||
            use->getFun() != var->getFunction())
        return value;
    const auto guards = nullGuards_.find(var);
    if (guards != nullGuards_.end())
        for (const auto& [block, equal] : guards->second)
            if (use->getFun()->dominate(block, use->getBB()))
                value = refineNullComparison(std::move(value), equal);
    return value;
}

bool SemiSparseAbstractInterpretation::hasAbsValue(const ValVar* var, const ICFGNode* reader) const
{
    readCheck(var, reader);
    return Base::hasAbsValue(var, getICFGNode(var));
}

bool SemiSparseAbstractInterpretation::numericalValueMayBeUninitialized(const ValVar* var, const ICFGNode* reader) const
{
    readCheck(var, reader);
    return Base::numericalValueMayBeUninitialized(var, getICFGNode(var));
}

void SemiSparseAbstractInterpretation::updateValue(const ValVar* var,
        const SVF::Interval& interval, const SVF::AddressSet& addresses, const ICFGNode* node)
{
    Base::updateValue(var, interval, addresses, var->getICFGNode() ? var->getICFGNode() : node);
}

void SemiSparseAbstractInterpretation::addUninitializedNumericalAlternative(const ValVar* var, const ICFGNode* node)
{
    Base::addUninitializedNumericalAlternative(var, var->getICFGNode() ? var->getICFGNode() : node);
}

std::set<SVF::Variable> SemiSparseAbstractInterpretation::scalarVariables(
    const State& state) const
{
    std::set<SVF::Variable> scalars;
    const auto addScalars = [&](const std::vector<SVF::Variable>& variables)
    {
        for (SVF::Variable variable : variables)
            if (adapter_.isScalar(variable))
                scalars.insert(variable);
    };
    addScalars(state.initializedVariables());
    addScalars(state.numerical().supportVariables());
    addScalars(state.addresses().nonDefaultVariables());
    return scalars;
}

void SemiSparseAbstractInterpretation::forgetScalarValues(State& state) const
{
    for (SVF::Variable variable : scalarVariables(state))
        state.resetValue(variable);
}

SemiSparseAbstractInterpretation::State
SemiSparseAbstractInterpretation::propagatedState(const State& source) const
{
    State result = source;
    forgetScalarValues(result);
    return result;
}

const std::vector<const ValVar*>* SemiSparseAbstractInterpretation::cycleHeadValVars(const ICFGNode* node)
{
    std::call_once(cycleHeadOnce_, [&]
    {
        std::vector<const ICFGWTOComp*> todo;
        for (const auto& [fun, wto] : preAnalysis->getFuncToWTO())
            for (const ICFGWTOComp* comp : wto->getWTOComponents())
                todo.push_back(comp);
        while (!todo.empty())
        {
            const auto* cycle = SVFUtil::dyn_cast<ICFGCycleWTO>(todo.back());
            todo.pop_back();
            if (!cycle)
                continue;
            const auto vars = preAnalysis->getCycleValVars(cycle);
            cycleHeadValVars_[cycle->head()->getICFGNode()].assign(vars.begin(), vars.end());
            for (const ICFGWTOComp* sub : cycle->getWTOComponents())
                todo.push_back(sub);
        }
    });
    const auto found = cycleHeadValVars_.find(node);
    return found == cycleHeadValVars_.end() ? nullptr : &found->second;
}

void SemiSparseAbstractInterpretation::updateFlowState(const ICFGNode* node, State incoming)
{
    // SSA values remain at their definition sites when memory is replaced. Every ValVar write records its
    // definition node in definedValues_, so only those scalars are kept; the old state's memory coordinates are
    // not scanned (Room #4744 item 6, #4752).
    const auto old = std::as_const(abstractTrace_).find(node);
    const auto defined = std::as_const(definedValues_).find(node);
    if (old != abstractTrace_.end())
    {
        static const bool checkScan = std::getenv("AE_SCAN_CHECK") != nullptr;
        std::set<SVF::Variable> kept;
        const auto keep = [&](const ValVar* value)
        {
            if (!value || !adapter_.contains(*value))
                return;
            const SVF::Variable var = adapter_.variable(*value);
            if (!adapter_.isScalar(var))
                return;
            incoming.assignValueFrom(var, old->second, var);
            if (checkScan)
                kept.insert(var);
        };
        if (defined != definedValues_.end())
            for (NodeID id : defined->second)
                keep(SVFUtil::dyn_cast<ValVar>(svfir->getSVFVar(id)));
        if (const auto* cycleVars = cycleHeadValVars(node))
            for (const ValVar* value : *cycleVars)
                keep(value);
        if (checkScan)
            for (SVF::Variable var : scalarVariables(old->second))
                if (!kept.count(var))
                {
                    const ValVar* v = adapter_.value(var);
                    const ICFGNode* def = v ? v->getICFGNode() : nullptr;
                    SVFUtil::errs() << "AE_SCAN_MISS node=" << node->getId() << " kind=" << node->getNodeKind()
                                    << " var=" << (v ? v->getId() : 0) << " defnode=" << (def ? (int)def->getId() : -1)
                                    << " val=" << (v ? v->toString().substr(0, 80) : std::string("?")) << '\n';
                }
    }
    abstractTrace_.insert_or_assign(node, std::move(incoming));
}

void SemiSparseAbstractInterpretation::copyAbstractState(const ICFGNode* source, const ICFGNode* destination)
{
    State incoming = state(source);
    forgetScalarValues(incoming);
    updateFlowState(destination, std::move(incoming));
}

SemiSparseAbstractInterpretation::BranchMemory SemiSparseAbstractInterpretation::refineBranchMemory(
    const IntraCFGEdge* branch, const State& input, std::optional<State>& refined)
{
    // Feasibility belongs to the control edge, even when a memory route
    // carries values from a different snapshot.
    if (!isBranchEdgeFeasibleAt(branch, branch->getSrcNode()))
        return BranchMemory::Infeasible;
    refined.emplace(input);
    return collectBranchRefinement(branch, *refined) ? BranchMemory::Refined : BranchMemory::Unrefined;
}

namespace
{
// Diagnostic (Room #4741): AE_MERGE_SHAPE=1 records, per merged node, the shape of the predecessor states the ICFG
// merge copies and joins: numerical support variables, address entries, layout cells, walk markers, allocation sizes.
struct MergeShape
{
    struct Row { unsigned long long merges = 0, preds = 0, num = 0, addr = 0, cells = 0, markers = 0, sizes = 0;
                 double seconds = 0, refine = 0, join = 0, scan = 0, self = 0, routes = 0, routeRefine = 0, full = 0;
                 double import = 0, value = 0, bounds = 0;
                 unsigned long long edges = 0, bases = 0, fields = 0, absent = 0, held = 0, walked = 0;
                 unsigned long long firsts = 0, joins = 0, equal = 0, gepJoins = 0, gepEqual = 0;
                 std::string fun, loc; };
    std::unordered_map<NodeID, Row> rows;
    // Room #4770: fields iterated, held and equal per (function, routed base), with the base's field count.
    std::map<std::pair<std::string, NodeID>, std::array<unsigned long long, 4>> baseFields;
    std::map<NodeID, std::string> baseNames;
    ~MergeShape()
    {
        {
            std::map<std::string, unsigned long long> funFields;
            for (const auto& [k, a] : baseFields)
                funFields[k.first] += a[0];
            std::vector<std::pair<unsigned long long, std::string>> fo;
            for (const auto& [f, n] : funFields)
                fo.push_back({n, f});
            std::sort(fo.rbegin(), fo.rend());
            for (std::size_t i = 0; i < fo.size() && i < 4; ++i)
            {
                std::vector<std::pair<unsigned long long, NodeID>> bo;
                for (const auto& [k, a] : baseFields)
                    if (k.first == fo[i].second)
                        bo.push_back({a[0], k.second});
                std::sort(bo.rbegin(), bo.rend());
                for (std::size_t j = 0; j < bo.size() && j < 10; ++j)
                {
                    const auto& a = baseFields[{fo[i].second, bo[j].second}];
                    fprintf(stderr, "AE_ROUTE_BASE fun=%s funFields=%llu base=%u nfields=%llu iterated=%llu held=%llu equal=%llu %s\n",
                            fo[i].second.c_str(), fo[i].first, bo[j].second, a[3], a[0], a[1], a[2],
                            baseNames[bo[j].second].c_str());
                }
            }
        }
        std::vector<std::pair<NodeID, const Row*>> all;
        std::map<std::string, std::array<double, 22>> funs;
        for (const auto& [id, row] : rows)
        {
            all.emplace_back(id, &row);
            auto& f = funs[row.fun];
            f[0] += row.full; f[1] += row.seconds; f[2] += row.refine; f[3] += row.join; f[4] += row.scan;
            f[5] += row.self; f[6] += row.routes; f[7] += row.routeRefine;
            f[8] += row.import; f[9] += row.value; f[10] += row.bounds; f[11] += row.edges; f[12] += row.bases;
            f[13] += row.fields; f[14] += row.absent; f[15] += row.held; f[16] += row.walked;
            f[17] += row.firsts; f[18] += row.joins; f[19] += row.equal; f[20] += row.gepJoins; f[21] += row.gepEqual;
        }
        // Room #4767: held fields joined into an already pulled field, and how many of them the merged state
        // already retains (retainsCanonicalBoxCoordinate), which bounds sharing identical cells.
        std::array<double, 22> t{};
        for (const auto& [fun, f] : funs)
        {
            for (std::size_t i = 0; i < t.size(); ++i)
                t[i] += f[i];
            if (f[18] > 0)
                fprintf(stderr, "AE_MERGE_EQUAL_FUN %s held=%.0f firsts=%.0f joins=%.0f equal=%.0f gepJoins=%.0f gepEqual=%.0f\n",
                        fun.c_str(), f[15], f[17], f[18], f[19], f[20], f[21]);
        }
        fprintf(stderr, "AE_MERGE_EQUAL held=%.0f firsts=%.0f joins=%.0f equal=%.0f gepJoins=%.0f gepEqual=%.0f\n",
                t[15], t[17], t[18], t[19], t[20], t[21]);
        for (const auto& [fun, f] : funs)
            fprintf(stderr, "AE_MERGE_SHAPE_FUN %s full=%.4f icfg=%.4f refine=%.4f join=%.4f scan=%.4f self=%.4f routes=%.4f routeRefine=%.4f "
                    "import=%.4f value=%.4f bounds=%.4f edges=%.0f bases=%.0f fields=%.0f absent=%.0f held=%.0f walked=%.0f\n",
                    fun.c_str(), f[0], f[1], f[2], f[3], f[4], f[5], f[6], f[7], f[8], f[9], f[10], f[11], f[12], f[13], f[14],
                    f[15], f[16]);
        std::sort(all.begin(), all.end(), [](const auto& a, const auto& b)
        { return a.second->full + a.second->seconds > b.second->full + b.second->seconds; });
        for (std::size_t i = 0; i < all.size() && i < 40; ++i)
        {
            const Row& r = *all[i].second;
            const double p = r.preds ? double(r.preds) : 1.0;
            fprintf(stderr, "AE_MERGE_SHAPE node=%u fun=%s merges=%llu preds/merge=%.1f full=%.4f icfg=%.4f [refine=%.4f join=%.4f scan=%.4f] "
                    "self=%.4f routes=%.4f routeRefine=%.4f per_pred: num=%.0f addr=%.0f cells=%.0f markers=%.0f sizes=%.0f %s\n",
                    all[i].first, r.fun.c_str(), r.merges, r.preds / double(r.merges ? r.merges : 1), r.full, r.seconds, r.refine,
                    r.join, r.scan, r.self, r.routes, r.routeRefine, r.num / p, r.addr / p, r.cells / p, r.markers / p, r.sizes / p,
                    r.loc.c_str());
        }
    }
};
MergeShape& mergeShape()
{
    static MergeShape shape;
    return shape;
}
const bool mergeShapeOn = std::getenv("AE_MERGE_SHAPE") != nullptr;
/// Adds the scope's duration to one MergeShape field of the node (no-op when off).
struct ShapeLap
{
    double* field = nullptr;
    std::chrono::steady_clock::time_point start;
    ShapeLap(const ICFGNode* node, double MergeShape::Row::*member)
    {
        if (!mergeShapeOn)
            return;
        auto& row = mergeShape().rows[node->getId()];
        if (row.fun.empty())
        {
            row.fun = node->getFun() ? node->getFun()->getName() : "<global>";
            row.loc = node->getSourceLoc();
        }
        field = &(row.*member);
        start = std::chrono::steady_clock::now();
    }
    ShapeLap(MergeShape::Row* row, double MergeShape::Row::*member)
    {
        if (!row)
            return;
        field = &(row->*member);
        start = std::chrono::steady_clock::now();
    }
    ~ShapeLap()
    {
        if (field)
            *field += std::chrono::duration<double>(std::chrono::steady_clock::now() - start).count();
    }
};
}

bool SemiSparseAbstractInterpretation::mergeStatesFromPredecessors(const ICFGNode* node)
{
    const auto shapeStart = std::chrono::steady_clock::now();
    MergeShape::Row* shape = nullptr;
    if (mergeShapeOn)
    {
        shape = &mergeShape().rows[node->getId()];
        if (shape->fun.empty())
        {
            shape->fun = node->getFun() ? node->getFun()->getName() : "<global>";
            shape->loc = node->getSourceLoc();
        }
        ++shape->merges;
    }
    const auto measure = [&](const State& source)
    {
        if (!shape)
            return;
        ++shape->preds;
        shape->num += source.numerical().supportVariables().size();
        shape->addr += source.addresses().nonDefaultVariables().size();
        shape->cells += source.memoryLayout().cells().size();
        shape->markers += source.walkMarkerCount();
        shape->sizes += source.allocationSizeCount();
    };
    struct ShapeTimer
    {
        MergeShape::Row*& row; std::chrono::steady_clock::time_point start;
        ~ShapeTimer() { if (row) row->seconds += std::chrono::duration<double>(std::chrono::steady_clock::now() - start).count(); }
    } shapeTimer{shape, shapeStart};
    readcheck::MergeScope merging(node);
    State merged = bottomState();
    bool hasFeasiblePredecessor = false;
    for (const ICFGEdge* edge : node->getInEdges())
    {
        const ICFGNode* predecessor = edge->getSrcNode();
        if (!hasAbsState(predecessor)) continue;
        const auto* branch = SVFUtil::dyn_cast<IntraCFGEdge>(edge);
        if (!branch && !SVFUtil::isa<CallCFGEdge>(edge) && !SVFUtil::isa<RetCFGEdge>(edge)) continue;
        if (SVFUtil::isa<RetCFGEdge>(edge) && Options::HandleRecur() != TOP &&
                !hasAbsState(SVFUtil::cast<RetICFGNode>(node)->getCallICFGNode())) continue;
        if (branch && branch->getCondition())
        {
            const State& input = state(predecessor);
            measure(input);
            std::optional<State> refined;
            BranchMemory decision;
            {
                ShapeLap lap(node, &MergeShape::Row::refine);
                decision = refineBranchMemory(branch, input, refined);
            }
            if (decision == BranchMemory::Infeasible) continue;
            ShapeLap lap(node, &MergeShape::Row::join);
            merged.joinWith(propagatedState(decision == BranchMemory::Unrefined &&
                                            PreserveFeasibleBranchMemory() ? input : *refined));
        }
        else
        {
            measure(state(predecessor));
            ShapeLap lap(node, &MergeShape::Row::join);
            merged.joinWith(propagatedState(state(predecessor)));
        }
        hasFeasiblePredecessor = true;
    }
    if (hasFeasiblePredecessor)
    {
        ShapeLap lap(node, &MergeShape::Row::scan);
        updateFlowState(node, std::move(merged));
    }
    return hasFeasiblePredecessor;
}

static const Option<bool> ComponentMemoTransferOperands(
    "ae-component-memo-transfer-operands",
    "Include store destinations and actual call arguments in the component memo key",
    true);

void SemiSparseAbstractInterpretation::collectComponentScalarInputs(
    const ICFGNode* node, State& input)
{
    readcheck::Mute mute;
    const auto copyValue = [&](const SVFVar* operand)
    {
        const auto* var = SVFUtil::dyn_cast<ValVar>(operand);
        if (var && adapter_.contains(*var) && getICFGNode(var) != node &&
                (!memoScalarInside_ || !memoScalarInside_->count(getICFGNode(var))) &&
                hasAbsValue(var, node))
        {
            const Variable key = adapter_.variable(*var);
            input.assignValueFrom(key, state(getICFGNode(var)), key);
        }
    };
    // The key holds every scalar the node's transfer reads (NodeScalarReads.h,
    // shared with the pre-scheduled runtime's read sets), filtered by kind. A
    // select's condition and a phi's edge guards were missing (Room #3033).
    const bool includeTransferOperands = ComponentMemoTransferOperands();
    forEachScalarRead(*icfg, node, readHooks(),
                      [&](const SVFVar* operand, ScalarRead kind, const ICFGNode*)
    {
        if ((kind == ScalarRead::StoreTarget || kind == ScalarRead::CallArgument) && !includeTransferOperands)
            return;
        if (kind == ScalarRead::AllocationSize && !allocationSizeStateEnabled())
            return;
        copyValue(operand);
    });
}

std::unique_ptr<SVF::AbstractDomain>
SemiSparseAbstractInterpretation::cloneCycleHeadState(const ICFGCycleWTO* cycle)
{
    State snapshot = state(cycle->head()->getICFGNode());
    forgetScalarValues(snapshot);
    for (const ValVar* var : preAnalysis->getCycleValVars(cycle))
    {
        const ICFGNode* defSite = var->getICFGNode();
        if (!defSite || !adapter_.contains(*var))
            continue;
        if (RelationalOptions::WidenLoopValues())
        {
            defSite = getICFGNode(var);
            if (hasAbsState(defSite))
            {
                const auto variable = adapter_.variable(*var);
                snapshot.assignValueFrom(variable, state(defSite), variable);
            }
        }
        else if (hasAbsValue(var, defSite))
            assignValue(snapshot, adapter_.variable(*var), getInterval(var, defSite), getAddressSet(var, defSite));
    }
    return std::make_unique<State>(std::move(snapshot));
}

void SemiSparseAbstractInterpretation::scatterCycleValues(const State& snapshot, const ICFGNode* node)
{
    if (RelationalOptions::WidenLoopValues())
    {
        for (Variable variable : scalarVariables(snapshot))
            if (const ValVar* var = adapter_.value(variable))
            {
                const auto* defSite = getICFGNode(var);
                if (!hasAbsState(defSite))
                    continue;
                ensureState(defSite).assignValueFrom(variable, snapshot, variable);
            }
        return;
    }
    for (SVF::Variable variable : snapshot.initializedVariables())
        if (const ValVar* var = adapter_.value(variable))
            updateValue(var, snapshot.interval(variable), snapshot.addressSet(variable), node);
}

bool SemiSparseAbstractInterpretation::widenCycleState(const SVF::AbstractDomain& previous,
        const SVF::AbstractDomain& current, const ICFGCycleWTO* cycle)
{
    const bool fixpoint = Base::widenCycleState(previous, current, cycle);
    const ICFGNode* head = cycle->head()->getICFGNode();
    const State snapshot = state(head);
    scatterCycleValues(snapshot, head);
    return fixpoint;
}

bool SemiSparseAbstractInterpretation::narrowCycleState(const SVF::AbstractDomain& previous,
        const SVF::AbstractDomain& current, const ICFGCycleWTO* cycle)
{
    const bool fixpoint = Base::narrowCycleState(previous, current, cycle);
    if (!fixpoint)
    {
        const ICFGNode* head = cycle->head()->getICFGNode();
        const State snapshot = state(head);
        scatterCycleValues(snapshot, head);
    }
    return fixpoint;
}

FullSparseAbstractInterpretation::FullSparseAbstractInterpretation()
{
    SVFGBuilder builder(true);
    builder.buildFullSVFG(preAnalysis->getPointerAnalysis());
    objRoutes_ = std::make_unique<SparseObjGraph>(
                     *builder.getSVFG(), *icfg, *preAnalysis->getPointerAnalysis(),
                     *svfir);
}

FullSparseAbstractInterpretation::~FullSparseAbstractInterpretation() = default;

FullSparseAbstractInterpretation::State FullSparseAbstractInterpretation::
propagatedState(const State& source) const
{
    if (source.isBottom())
        return bottomState();
    State result = topState();
    result.lifetimes() = source.lifetimes();
    result.copyAllocationSizesFrom(source);
    result.copyWalkMarkersFrom(source);
    return result;
}

void FullSparseAbstractInterpretation::storeValue(const ValVar* pointer,
        const Interval& interval,
        const AddressSet& addresses,
        const ICFGNode* node, const SVFType* accessType, u64_t alignment)
{
    const AddressSet targets = Base::getAddressSet(pointer, node);
    Base::storeValue(pointer, interval, addresses, node, accessType, alignment);
    auto record = [&](Location location)
    {
        if (const ObjVar* object = objectAt(location))
            recordMemoryDefinition(*object, node);
    };
    if (targets.hasUnknownObject())
        for (const auto& [location, variable] : adapter_.memoryLayout().cells())
        {
            (void)variable;
            record(location);
        }
    else
        for (Location location : targets)
            record(location);
}

void FullSparseAbstractInterpretation::recordMemoryDefinition(
    const ObjVar& object, const ICFGNode* node)
{
    if (memoryVariable(object, state(node)) == adapter_.contentVariable(object))
        memoryDefinitionSupport_[node].set(object.getId());
}

std::optional<FullSparseAbstractInterpretation::ComponentInput>
FullSparseAbstractInterpretation::probeComponentInput(const ICFGNode* node, bool exact)
{
    // The head's merge result is the key itself, so its reads need no listing.
    readcheck::Mute mute;
    const auto oldSupport = std::as_const(memoryDefinitionSupport_).find(node);
    std::optional<NodeBS> support;
    if (oldSupport != memoryDefinitionSupport_.end())
        support = oldSupport->second;
    auto input = Base::probeComponentInput(node, exact);
    const auto current = memoryDefinitionSupport_.find(node);
    if (input && current != memoryDefinitionSupport_.end())
        input->memorySupport = std::move(current->second);
    if (support)
        memoryDefinitionSupport_.insert_or_assign(node, std::move(*support));
    else
        memoryDefinitionSupport_.erase(node);
    return input;
}

bool FullSparseAbstractInterpretation::entryOutputSame(const ICFGNode* entry)
{
    bool same = Base::entryOutputSame(entry);
    const auto current = std::as_const(memoryDefinitionSupport_).find(entry);
    std::optional<NodeBS> now;
    if (current != memoryDefinitionSupport_.end())
        now = current->second;
    auto& snapshot = entrySupport_[entry];
    if (now != snapshot)
    {
        same = false;
        snapshot = std::move(now);
    }
    return same;
}

void FullSparseAbstractInterpretation::installComponentInput(const ICFGNode* node,
                                                            ComponentInput input)
{
    readcheck::Mute mute;
    if (input.memorySupport.empty())
        memoryDefinitionSupport_.erase(node);
    else
        memoryDefinitionSupport_.insert_or_assign(node, std::move(input.memorySupport));
    Base::installComponentInput(node, std::move(input));
}

void FullSparseAbstractInterpretation::routeBranchEdges(const ICFGNode* node,
                                                        std::vector<const IntraCFGEdge*>& edges) const
{
    // The release refines a route only at the branch it starts from
    // (mergeStatesFromPredecessors: refineBranchMemory(sourceNode->branch)).
    for (const auto* edge : objRoutes_->getInputs(node))
        if (edge->getSrcNode()->branch)
            edges.push_back(edge->getSrcNode()->branch);
    std::sort(edges.begin(), edges.end());
    edges.erase(std::unique(edges.begin(), edges.end()), edges.end());
}

void FullSparseAbstractInterpretation::collectComponentRouteInputs(const ICFGNode* node,
        const Set<const ICFGNode*>& inside, ComponentRoutes& inputs)
{
    for (const auto* edge : objRoutes_->getInputs(node))
    {
        const auto* source = edge->getSrcNode()->getICFGNode();
        if (inside.count(source) || inputs.count(source->getId()) || !hasAbsState(source))
            continue;
        auto sourceState = state(source);
        collectComponentScalarInputs(source, sourceState);
        const auto support = std::as_const(memoryDefinitionSupport_).find(source);
        inputs.emplace(source->getId(), ComponentRouteInput{std::move(sourceState),
                       support == memoryDefinitionSupport_.end() ? NodeBS{} : support->second});
    }
}

bool FullSparseAbstractInterpretation::lacksMemoryRoute(
    const ObjVar& object, const ICFGNode* node, const State& box) const
{
    if (box.isBottom() || box.hasValue(memoryVariable(object, box)) ||
            svfir->isNullOrBlkObj(object.getId()))
        return false;
    const auto& supports = std::as_const(memoryDefinitionSupport_);
    const auto accepted = supports.find(node);
    if (accepted != supports.end() && accepted->second.test(object.getId()))
        return false;
    // A missing cell at a sparse read can also be ordinary uninitialized
    // storage. Require an incoming route that could supply its definition.
    const auto* base = staticMemoryCell(object).base;
    if (!base)
        return false;
    for (const auto* edge : objRoutes_->getInputs(node))
    {
        const auto* origin = edge->getSrcNode()->getICFGNode();
        if (origin == node || !edge->getBases().test(base->getId()))
            continue;
        const auto source = supports.find(origin);
        if (source != supports.end() && source->second.test(object.getId()))
            return true;
        // Room #2709 U1: model writes (updateMemoryValue: string and scanf
        // models, hosted argv, loop and recursion Top) leave a value without
        // recording support. An origin holding a value can also supply it.
        if (hasAbsState(origin))
        {
            const State& before = state(origin);
            if (!before.isBottom() && before.hasValue(memoryVariable(object, before)))
                return true;
        }
    }
    return false;
}

bool FullSparseAbstractInterpretation::mergeStatesFromPredecessors(
    const ICFGNode* node)
{
    readcheck::MergeScope merging(node);
    ShapeLap fullLap(node, &MergeShape::Row::full);
    std::optional<State> previous;
    NodeBS previousSupport;
    const auto& edges = objRoutes_->getInputs(node);
    for (const auto* edge : edges)
        if (edge->getSrcNode()->getICFGNode() == node && hasAbsState(node))
        {
            ShapeLap lap(node, &MergeShape::Row::self);
            previous = state(node);
            previousSupport = std::move(memoryDefinitionSupport_[node]);
            break;
        }
    memoryDefinitionSupport_.erase(node);
    if (!Base::mergeStatesFromPredecessors(node))
        return false;
    State& merged = ensureState(node);
    NodeBS pulled;
    // Decision B prototype (Reviewer #4574 part (a)): fields a reached source lacks (no value, no support, no walk
    // marker for the base). A field both pulled and skipped may be uninitialized; applied after the edge loop.
    const bool absentTop = RelationalOptions::AbsentTop();
    NodeBS skipped;
    static const bool traceWalkRoutes = std::getenv("AE_WALK_VALUES") != nullptr;
    const auto& statements = node->getSVFStmts();
    const bool traceLoad = traceWalkRoutes && std::any_of(statements.begin(), statements.end(),
        [](const SVFStmt* statement) { return SVFUtil::isa<LoadStmt>(statement); });
    std::vector<std::uint32_t> boundIds;
    const bool targetAllLive = merged.lifetimes().isBottom();
    const NodeID blackHole = svfir->getBlackHoleNode();
    ShapeLap routesLap(node, &MergeShape::Row::routes);
    MergeShape::Row* routeRow = mergeShapeOn ? &mergeShape().rows[node->getId()] : nullptr;
    if (routeRow && routeRow->fun.empty())
        routeRow->fun = node->getFun() ? node->getFun()->getName() : "<global>";
    for (const auto* edge : edges)
    {
        const auto* sourceNode = edge->getSrcNode();
        const ICFGNode* source = sourceNode->getICFGNode();
        const State* input =
            source == node ? (previous ? &*previous : nullptr)
            : (hasAbsState(source) ? &state(source) : nullptr);
        if (!input)
            continue;
        std::optional<State> refined;
        const State* values = input;
        if (sourceNode->branch)
        {
            BranchMemory decision;
            {
                ShapeLap lap(node, &MergeShape::Row::routeRefine);
                decision = refineBranchMemory(sourceNode->branch, *input, refined);
            }
            if (decision == BranchMemory::Infeasible ||
                    (decision == BranchMemory::Unrefined && !PreserveFeasibleBranchMemory()))
                continue;
            if (decision == BranchMemory::Refined)
                values = &*refined;
        }
        const auto& support =
            source == node ? previousSupport : memoryDefinitionSupport_[source];
        const bool sourceAllLive = values->lifetimes().isBottom();
        bool canImportFresh = merged.canImportFreshBoxFrom(*values);
        const bool reuseGuards = canImportFresh && values == input &&
                                 sourceAllLive && targetAllLive;
        State::ObjectInitialization initialization(*input);
        NodeBS pendingBounds;
        std::optional<State> walkSource;
        if (routeRow)
            ++routeRow->edges;
        const auto importFresh = [&](Variable content,
                                     State::CoordinateInitialization guards, bool batch)
        {
            ShapeLap lap(routeRow, &MergeShape::Row::import);
            if (merged.importFreshBoxCoordinate(content, *values, guards, batch) && batch)
                pendingBounds.set(content.id());
        };
        for (NodeID base : edge->getBases())
        {
            const auto& fields = svfir->getAllFieldsObjVars(svfir->getBaseObject(base));
            if (traceLoad)
                SVFUtil::errs() << "AE_WALK_ROUTE read=" << node->getId()
                                << " source=" << source->getId()
                                << " site=" << source->getSourceLoc()
                                << " base=" << base
                                << " marker=" << (values->walkMarker(base) != nullptr) << '\n';
            const bool batch = canImportFresh && fields.count() >= 16;
            std::array<unsigned long long, 4>* perBase = nullptr;
            if (routeRow)
            {
                ++routeRow->bases;
                const BaseObjVar* root = svfir->getBaseObject(base);
                perBase = &mergeShape().baseFields[{routeRow->fun, root->getId()}];
                (*perBase)[3] = fields.count();
                auto& name = mergeShape().baseNames[root->getId()];
                if (name.empty())
                    name = root->getValueName() + " " + (root->getICFGNode() ? root->getICFGNode()->getSourceLoc() : std::string());
            }
            for (NodeID id : fields)
            {
                if (routeRow)
                    ++routeRow->fields, ++(*perBase)[0];
                if (id >= fieldCoordinates_.size())
                    fieldCoordinates_.resize(std::max<std::size_t>(id + std::size_t{1},
                                                                    fieldCoordinates_.size() * 2));
                auto& field = fieldCoordinates_[id];
                if (!field.first)
                {
                    const auto* object = SVFUtil::dyn_cast<ObjVar>(svfir->getSVFVar(id));
                    if (!object)
                        continue;
                    field = {object, adapter_.contentVariable(*object)};
                }
                const auto [object, content] = field;
                const auto skip = [&]
                {
                    if (routeRow)
                        ++routeRow->absent;
                    if (absentTop && !values->walkMarker(base)) skipped.set(id);
                };
                if (!absentTop && needsWalkValue(*object, *values))
                {
                    // Materialize in a local source so a late field affects
                    // this predecessor even when another already defined it.
                    if (!walkSource)
                        walkSource = *values;
                    materializeWalkValue(*object, *walkSource);
                    const Variable from = memoryVariable(*object, *walkSource);
                    const Variable to = memoryVariable(*object, merged);
                    if (routeRow)
                        ++routeRow->walked;
                    if (pulled.test_and_set(id))
                        merged.assignValueFrom(to, *walkSource, from);
                    else
                        merged.joinValueFrom(to, *walkSource, from);
                    continue;
                }
                if (reuseGuards)
                {
                    const auto guards = initialization.initialization(content);
                    if (!guards.hasInitializedFacet() && !support.test(id))
                    {
                        skip();
                        continue;
                    }
                    if (routeRow)
                        ++routeRow->held, ++(*perBase)[1];
                    if (pulled.test_and_set(id))
                    {
                        if (routeRow)
                            ++routeRow->firsts;
                        importFresh(content, guards, batch);
                    }
                    else
                    {
                        ShapeLap lap(routeRow, &MergeShape::Row::value);
                        if (!pendingBounds.test(id))
                        {
                            const bool equal = merged.retainsCanonicalBoxCoordinate(content, *input, guards);
                            if (routeRow)
                            {
                                const bool gep = SVFUtil::isa<GepObjVar>(object);
                                ++routeRow->joins; routeRow->equal += equal; (*perBase)[2] += equal;
                                routeRow->gepJoins += gep; routeRow->gepEqual += gep && equal;
                            }
                            if (!equal)
                                merged.joinBoxCoordinateFrom(content, *input, content, guards);
                        }
                    }
                    continue;
                }

                if (!input->hasValue(content) && !support.test(id))
                {
                    skip();
                    continue;
                }
                // Live objects use the same typed coordinate as the presence test.
                const auto location = adapter_.location(*object);
                const auto routedContent = [&](const State& state)
                {
                    return state.lifetimes().mayBeFreed(location)
                           ? memoryVariable(*object, state) : content;
                };
                if (routeRow)
                    ++routeRow->held, ++(*perBase)[1];
                const Variable from = sourceAllLive ? content : routedContent(*values);
                const Variable to = targetAllLive ? content : routedContent(merged);
                ShapeLap valueLap(routeRow, &MergeShape::Row::value);
                if (pulled.test_and_set(id))
                {
                    if (routeRow)
                        ++routeRow->firsts;
                    // CFG propagation starts with scalars and lifetimes. A
                    // first write to a canonical object still has default facets.
                    // Released objects may share BlackHole even across routes.
                    if (canImportFresh && id != blackHole && from == content && to == content)
                        importFresh(content, values->coordinateInitialization(content), batch);
                    else
                        merged.assignValueFrom(to, *values, from);
                }
                else if (!pendingBounds.test(id))
                {
                    const bool retained = canImportFresh && id != blackHole &&
                        from == content && to == content && merged.retainsCanonicalBoxCoordinate(
                            content, *values, values->coordinateInitialization(content));
                    if (routeRow)
                    {
                        // Counted only where the retain test applies (canonical, not BlackHole).
                        const bool gep = SVFUtil::isa<GepObjVar>(object);
                        ++routeRow->joins; routeRow->equal += retained; (*perBase)[2] += retained;
                        routeRow->gepJoins += gep; routeRow->gepEqual += gep && retained;
                    }
                    if (!retained)
                        merged.joinValueFrom(to, *values, from);
                }

                // A redirected interval can become empty on assignment to
                // a different type. Later transfers must observe Bottom.
                if (canImportFresh && from.type() != to.type() && merged.isBottom())
                    canImportFresh = false;
            }
        }
        // A repeated ID on this edge joins the same object value with itself.
        // Materialize first-copy bounds before moving to the next source edge.
        if (!pendingBounds.empty() && !merged.isBottom())
        {
            boundIds.clear();
            boundIds.reserve(pendingBounds.count());
            for (NodeID id : pendingBounds)
                boundIds.push_back(id);
            ShapeLap lap(routeRow, &MergeShape::Row::bounds);
            merged.importFreshObjectBounds(*values, boundIds);
        }
    }
    if (absentTop && !merged.isBottom())
        for (NodeID id : pulled & skipped)
        {
            const Variable content = memoryVariable(*fieldCoordinates_[id].first, merged);
            merged.addUninitializedNumericalAlternative(content);
            merged.addUninitializedAddressAlternative(content);
        }
    if (!pulled.empty())
        memoryDefinitionSupport_.insert_or_assign(node, std::move(pulled));
    return true;
}

} // namespace SVF
