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

#include <chrono>
#include <map>
#include "AE/Svfexe/SparseAbstractInterpretation.h"
#include "AE/Svfexe/DetStaticDump.h"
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
#include <thread>
#include <optional>
#include <set>
#include <utility>
#include <atomic>
#include <unordered_map>
#include <cstdio>
#include <map>
#include <mutex>
#include <string>

namespace SVF
{

// AE_READ_CHECK (diagnostic, Room #3045/#3049/#3193; scopes, task rule and line
// format in ReadCheck.h, shared with the release interpreter, d494ec15): each
// scalar a node's transfer or merge reads must be defined at the node, written
// earlier in the current memo task, or be on the node's NodeScalarReads list,
// the list the memo key and preNodeSets are built from; a site actual counts
// only for the site the entry joins. Reads while probing, collecting or
// installing a memo input are not checked. It sees only reads through the five
// SemiSparse getters (getInterval, getDefinedInterval, getAddressSet,
// hasAbsValue, numericalValueMayBeUninitialized). Prints AE_READ_MISS once per
// (node, variable, refused) and the totals at exit, with the misses by kind and
// the reads across functions (AE_READ_CROSS).
namespace readcheck
{
static std::mutex mutex;
static Tally scalars("AE_READ_CHECK");
static std::map<std::string, std::size_t> kinds;
static std::set<std::pair<NodeID, NodeID>> crossSeen;
static std::map<std::string, std::size_t> crossKinds;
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
        std::fprintf(stderr, "AE_READ_CROSS_TOTAL distinct=%zu\n", crossSeen.size());
        for (const auto& [kind, count] : crossKinds)
            std::fprintf(stderr, "AE_READ_CROSS_KIND %s distinct=%zu\n", kind.c_str(), count);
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
    auto* self = const_cast<SemiSparseAbstractInterpretation*>(this);
    bool listed = false;
    ScalarRead listedKind = ScalarRead::Operand;
    forEachScalarRead(*icfg, node, readHooks(),
                      [&](const SVFVar* read, ScalarRead kind, const ICFGNode* site)
    {
        if (listed || read != var)
            return;
        if (kind == ScalarRead::SiteActual && !self->entryJoins(node, site))
            return;
        if (kind == ScalarRead::AllocationSize && !allocationSizeStateEnabled())
            return;
        listed = true;
        listedKind = kind;
    });
    // Reads of a value defined in another function, other than the entry's
    // activating actuals and the return site's callee output (Writer #3139:
    // which reads cross activations).
    const FunObjVar* definedIn = stored->getFun();
    if (listed && definedIn && node->getFun() && definedIn != node->getFun() &&
            listedKind != ScalarRead::SiteActual && listedKind != ScalarRead::CalleeOutput)
    {
        static const char* const kindNames[] = {"operand", "edge", "site", "callee-output", "store-target",
                                                "call-argument", "allocation-size", "exit-return", "route",
                                                "model", "call-target"};
        std::lock_guard<std::mutex> lock(readcheck::mutex);
        if (readcheck::crossSeen.emplace(node->getId(), var->getId()).second)
        {
            ++readcheck::crossKinds[std::string(kindNames[static_cast<int>(listedKind)]) + " " +
                                    readcheck::nodeShape(node) + " <- " + definedIn->getName()];
            std::fprintf(stderr, "AE_READ_CROSS node=%u fun=%s kind=%s var=%u def_node=%u def_fun=%s\n",
                         node->getId(), node->getFun()->getName().c_str(),
                         kindNames[static_cast<int>(listedKind)], var->getId(), stored->getId(),
                         definedIn->getName().c_str());
        }
    }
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
    std::lock_guard<std::mutex> lock(readcheck::mutex);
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

static const Option<bool> SparseRoutesOption(
    "ae-sparse-routes",
    "Let a memory route pass a conditional branch that cannot refine its object; "
    "a definition that passed one counts at its target only through a live arm",
    false);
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
    preCensusValue(var, reader, getICFGNode(var));
    readCheck(var, reader);
    return Base::getInterval(var, getICFGNode(var));
}

SVF::Interval SemiSparseAbstractInterpretation::getDefinedInterval(const ValVar* var, const ICFGNode* reader)
{
    preCensusValue(var, reader, getICFGNode(var));
    readCheck(var, reader);
    return Base::getDefinedInterval(var, getICFGNode(var));
}

SVF::AddressSet SemiSparseAbstractInterpretation::getAddressSet(const ValVar* var,
        const ICFGNode* use)
{
    preCensusValue(var, use, getICFGNode(var));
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
    preCensusValue(var, reader, getICFGNode(var));
    readCheck(var, reader);
    return Base::hasAbsValue(var, getICFGNode(var));
}

bool SemiSparseAbstractInterpretation::numericalValueMayBeUninitialized(const ValVar* var, const ICFGNode* reader) const
{
    preCensusValue(var, reader, getICFGNode(var));
    readCheck(var, reader);
    return Base::numericalValueMayBeUninitialized(var, getICFGNode(var));
}

void SemiSparseAbstractInterpretation::updateValue(const ValVar* var,
        const SVF::Interval& interval, const SVF::AddressSet& addresses, const ICFGNode* node)
{
    preCensusWrite(var, var->getICFGNode() ? var->getICFGNode() : node);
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

void SemiSparseAbstractInterpretation::fillCycleHeadValVars()
{
    cycleHeadValVars_.clear();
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
}

void SemiSparseAbstractInterpretation::d074Refresh()
{
    std::call_once(cycleHeadOnce_, [] {});
    fillCycleHeadValVars();
}

bool SemiSparseAbstractInterpretation::preSelfDependent(const ICFGNode* node) const
{
    for (const SVFStmt* statement : node->getSVFStmts())
        if (const auto* phi = SVFUtil::dyn_cast<PhiStmt>(statement))
            for (u32_t i = 0; i < phi->getOpVarNum(); ++i)
                if (const auto* var = SVFUtil::dyn_cast<ValVar>(phi->getOpVar(i)))
                    if (getICFGNode(var) == node)
                        return true;
    return false;
}

int SemiSparseAbstractInterpretation::preReadKind(const ICFGNode* node, const ICFGNode* source) const
{
    // AE_WPO_CHECK (print-only): a scalar operand defined at `source`, or a control parent's condition operand.
    int kind = 0;
    const auto at = [&](const SVFVar* operand)
    {
        const auto* var = operand ? SVFUtil::dyn_cast<ValVar>(operand) : nullptr;
        return var && (getICFGNode(var) == source || var->getICFGNode() == source);
    };
    // A route's branch conditions (J1) count as the route; an in-edge's condition (merge feasibility) apart.
    forEachScalarRead(*icfg, node, readHooks(), [&](const SVFVar* operand, ScalarRead why, const ICFGNode*)
    {
        if (!kind && at(operand))
            kind = why == ScalarRead::RouteCondition ? 3 : why == ScalarRead::EdgeCondition ? 6 : 2;
    });
    if (!kind && depControlled(node))
        if (const DepControl::Parents* parents = depCtl_->parents(node))
            for (const IntraCFGEdge* edge : parents->edges)
                forEachBranchEdgeRead(edge, readHooks(), ScalarRead::EdgeCondition,
                                      [&](const SVFVar* operand, ScalarRead, const ICFGNode*)
            {
                if (!kind && at(operand))
                    kind = 5;
            });
    return kind;
}

const std::vector<const ValVar*>* SemiSparseAbstractInterpretation::cycleHeadValVars(const ICFGNode* node)
{
    std::call_once(cycleHeadOnce_, [&] { fillCycleHeadValVars(); });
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
        std::vector<NodeID> carried; // C census: the scalars kept here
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
            if (preCensusOn())
                carried.push_back(var.id());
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
        preCensusCarry(node, carried);
    }
    abstractTrace_.insert_or_assign(node, std::move(incoming));
}

void SemiSparseAbstractInterpretation::copyAbstractState(const ICFGNode* source, const ICFGNode* destination)
{
    State incoming = state(source);
    forgetScalarValues(incoming);
    updateFlowState(destination, std::move(incoming));
}

void SemiSparseAbstractInterpretation::preNodeSets(const ICFGNode* node, NodeBS& reads,
                                                   NodeBS& writes)
{
    Base::preNodeSets(node, reads, writes);
    // A value lives at its definition node; updateValue writes at the raw
    // definition node and reads use getICFGNode, so both are named.
    const auto add = [&](const SVFVar* operand, bool write)
    {
        const auto* var = operand ? SVFUtil::dyn_cast<ValVar>(operand) : nullptr;
        if (!var)
            return;
        const ICFGNode* mapped = getICFGNode(var);
        const ICFGNode* raw = var->getICFGNode() ? var->getICFGNode() : node;
        reads.set(mapped->getId());
        reads.set(raw->getId());
        if (write)
            writes.set(raw->getId());
    };
    // Reads: the list the memo key is built from (NodeScalarReads.h).
    forEachScalarRead(*icfg, node, readHooks(),
                      [&](const SVFVar* operand, ScalarRead kind, const ICFGNode*)
    {
        if (kind == ScalarRead::SiteActual && preEntryCallerSets_)
            return; // the activating site's actuals: preEntrySiteReads
        add(operand, false);
    });
    // -ae-dep-order (D-071): a block's first node tests its CD parent edges at their branches (depReached ->
    // isArmLive), reading each condition's operands as a branch in-edge's test does.
    if (depControlled(node))
        if (const DepControl::Parents* parents = depCtl_->parents(node))
        {
            const auto back = wpoBackEdges_.find(node);
            for (const IntraCFGEdge* edge : parents->edges)
            {
                // AE_WPO_A (c′): a later branch's edge is evaluated by its loop head, which reads these operands.
                bool carried = false;
                if (back != wpoBackEdges_.end())
                    for (const auto& item : back->second)
                        carried |= item.first == edge;
                if (!carried)
                    forEachBranchEdgeRead(edge, readHooks(), ScalarRead::EdgeCondition,
                                          [&](const SVFVar* operand, ScalarRead, const ICFGNode*) { add(operand, false); });
            }
        }
    if (const auto carried = wpoCarried_.find(node); carried != wpoCarried_.end())
        for (const IntraCFGEdge* edge : carried->second)
            forEachBranchEdgeRead(edge, readHooks(), ScalarRead::EdgeCondition,
                                  [&](const SVFVar* operand, ScalarRead, const ICFGNode*) { add(operand, false); });
    for (const SVFStmt* statement : node->getSVFStmts())
        add(statement->getDstNode(), !SVFUtil::isa<StoreStmt>(statement));
    if (const auto* call = SVFUtil::dyn_cast<CallICFGNode>(node))
    {
        if (call->getRetICFGNode()->getActualRet())
            add(call->getRetICFGNode()->getActualRet(), true);
    }
    else if (const auto* ret = SVFUtil::dyn_cast<RetICFGNode>(node))
    {
        if (ret->getActualRet())
            add(ret->getActualRet(), true);
    }
    else if (const auto* entry = SVFUtil::dyn_cast<FunEntryICFGNode>(node))
    {
        for (const SVFVar* parameter : entry->getFormalParms())
            add(parameter, true);
    }
}

void SemiSparseAbstractInterpretation::preEntrySiteReads(const ICFGNode* entry, const ICFGNode* site,
                                                         NodeBS& reads)
{
    Base::preEntrySiteReads(entry, site, reads);
    for (const SVFStmt* statement : entry->getSVFStmts())
        if (const auto* callPE = SVFUtil::dyn_cast<CallPE>(statement))
            for (u32_t index = 0; index < callPE->getOpVarNum(); ++index)
            {
                if (callPE->getOpCallICFGNode(index) != site)
                    continue;
                const auto* var = SVFUtil::dyn_cast<ValVar>(callPE->getOpVar(index));
                if (!var)
                    continue;
                reads.set(getICFGNode(var)->getId());
                reads.set((var->getICFGNode() ? var->getICFGNode() : entry)->getId());
            }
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

bool SemiSparseAbstractInterpretation::mergeStatesFromPredecessors(const ICFGNode* node)
{
    readcheck::MergeScope merging(node);
    OvlAt ovlAt(node);
    CensusAt censusAt(node);
    // -ae-context-depth: a post-pass root starts from its Top entry; the return site of a capped call takes the
    // call node's state in place of the callee exits it never ran.
    if (capOn() && capTopEntry(node))
    {
        capInstallTopEntry(SVFUtil::cast<FunEntryICFGNode>(node));
        return true;
    }
    const bool capped = capAny() && cappedReturn(node);
    const ICFGNode* cappedCall = capped ? SVFUtil::cast<RetICFGNode>(node)->getCallICFGNode() : nullptr;
    if (capped && !hasAbsState(cappedCall))
        return false;
    // v1.10's merge over the in-edges. `chain` (D-072 dual check) joins each source's chain shadow instead of its
    // propagated state, so the result is what the facet chain would carry.
    const auto mergeInto = [&](State& merged, bool chain, bool census) -> bool
    {
        const auto carried = [&](const State& source) { return chain ? chainOf(source) : propagatedState(source); };
        bool hasFeasiblePredecessor = false;
        if (capped)
        {
            merged.joinWith(carried(state(cappedCall)));
            hasFeasiblePredecessor = true;
        }
        for (const ICFGEdge* edge : node->getInEdges())
        {
            const ICFGNode* predecessor = edge->getSrcNode();
            if (capped && SVFUtil::isa<RetCFGEdge>(edge)) continue;
            // C: other call sites are not read at all (overlays keep them elsewhere).
            if (SVFUtil::isa<CallCFGEdge>(edge) && !entryJoins(node, predecessor)) continue;
            if (!hasAbsState(predecessor)) continue;
            const auto* branch = SVFUtil::dyn_cast<IntraCFGEdge>(edge);
            if (!branch && !SVFUtil::isa<CallCFGEdge>(edge) && !SVFUtil::isa<RetCFGEdge>(edge)) continue;
            if (census && SVFUtil::isa<RetCFGEdge>(edge))
                preCensusRead(node, SVFUtil::cast<RetICFGNode>(node)->getCallICFGNode(), CensusRead::Flow);
            if (SVFUtil::isa<RetCFGEdge>(edge) && Options::HandleRecur() != TOP &&
                    !hasAbsState(SVFUtil::cast<RetICFGNode>(node)->getCallICFGNode())) continue;
            if (census)
                preCensusRead(node, predecessor, CensusRead::Flow);
            if (branch && branch->getCondition())
            {
                const State& input = state(predecessor);
                std::optional<State> refined;
                const BranchMemory decision = refineBranchMemory(branch, input, refined);
                if (decision == BranchMemory::Infeasible) continue;
                merged.joinWith(carried(decision == BranchMemory::Unrefined &&
                                        PreserveFeasibleBranchMemory() ? input : *refined));
            }
            else
                merged.joinWith(carried(state(predecessor)));
            hasFeasiblePredecessor = true;
        }
        return hasFeasiblePredecessor;
    };
    State merged = bottomState();
    bool hasFeasiblePredecessor = false;
    const bool dual = depDual_ && !pre::inPhase();
    std::optional<State> chain;
    bool chainReached = false;
    if (dual)
    {
        readcheck::Mute mute;
        chain.emplace(bottomState());
        chainReached = mergeInto(*chain, true, false);
    }
    if (depControlled(node))
    {
        // -ae-dep-order (D-071, D-072): reachability by control dependence, one value per block; the state starts
        // from the memory Top base with no facets. Lifetimes and sizes arrive on the routes (full-sparse merge).
        hasFeasiblePredecessor = depReached(node);
        if (hasFeasiblePredecessor)
            merged = depBaseState();
        if (dual && chainReached && !hasFeasiblePredecessor)
        {
            SVFUtil::errs() << "AE_DEP_STRICT: the in-edge merge reaches node " << node->getId() << " in "
                            << (node->getFun() ? node->getFun()->getName() : std::string("-"))
                            << ", control dependence does not: " << node->toString() << '\n';
            std::abort();
        }
    }
    else
        hasFeasiblePredecessor = mergeInto(merged, false, true);
    // D-074: in a function iterated by dependence SCCs a node can be reached before a definition it reads (the
    // definition sits at an SCC head whose in-edges are cut, and the head runs first in a pass). The value is then
    // bottom, not undefined: the node waits for a later pass. Under ICFG order a definition dominates its uses, so a
    // reached use has a reached definition and this never fires. Phi operands are per in-edge and not tested.
    if (hasFeasiblePredecessor && !d074Funs_.empty() && d074Funs_.count(node->getFun()))
    {
        bool phi = false;
        for (const SVFStmt* statement : node->getSVFStmts())
            phi |= SVFUtil::isa<PhiStmt>(statement);
        // A return site reads its call: the callee outputs exist only once the call has run.
        if (const auto* ret = SVFUtil::dyn_cast<RetICFGNode>(node); ret && !hasAbsState(ret->getCallICFGNode()))
            hasFeasiblePredecessor = false;
        if (!phi && hasFeasiblePredecessor)
            forEachScalarRead(*icfg, node, readHooks(),
                              [&](const SVFVar* operand, ScalarRead kind, const ICFGNode*)
            {
                if (kind != ScalarRead::Operand && kind != ScalarRead::StoreTarget &&
                        kind != ScalarRead::CallArgument && kind != ScalarRead::CallTarget)
                    return;
                const auto* var = SVFUtil::dyn_cast<ValVar>(operand);
                if (!var || !adapter_.contains(*var))
                    return;
                const ICFGNode* def = getICFGNode(var);
                if (def && def != node && def->getFun() == node->getFun() && !hasAbsState(def))
                    hasFeasiblePredecessor = false;
            });
    }
    if (hasFeasiblePredecessor && dual)
        merged.setChainShadow(std::make_shared<State>(chainReached ? std::move(*chain) : depBaseState()));
    if (hasFeasiblePredecessor)
        updateFlowState(node, std::move(merged));
    return hasFeasiblePredecessor;
}

bool SemiSparseAbstractInterpretation::depSameFacets(const State& before, const State& after) const
{
    return propagatedState(before).isIdenticalTo(propagatedState(after));
}

static const Option<bool> ComponentMemoTransferOperands(
    "ae-component-memo-transfer-operands",
    "Include store destinations and actual call arguments in the component memo key",
    true);

void SemiSparseAbstractInterpretation::collectComponentScalarInputs(
    const ICFGNode* node, State& input, const ICFGNode* readAt)
{
    readcheck::Mute mute;
    OvlAt ovlAt(readAt ? readAt : node);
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
    // the list preNodeSets also uses), filtered by kind. A select's condition
    // and a phi's edge guards were missing (Room #3033).
    const bool includeTransferOperands = ComponentMemoTransferOperands();
    forEachScalarRead(*icfg, node, readHooks(),
                      [&](const SVFVar* operand, ScalarRead kind, const ICFGNode* site)
    {
        switch (kind)
        {
        case ScalarRead::SiteActual:
            // C: the entry's key holds the actuals its transfer reads.
            if (entryJoins(node, site))
            {
                CensusVia via(site);
                copyValue(operand);
            }
            return;
        case ScalarRead::CalleeOutput:
            if (cKeySkipsCalleeOutput(node))
                return; // C: produced by the component's own call
            break;
        case ScalarRead::StoreTarget:
        case ScalarRead::CallArgument:
            if (!includeTransferOperands)
                return;
            break;
        case ScalarRead::AllocationSize:
            if (!allocationSizeStateEnabled())
                return;
            break;
        default:
            break;
        }
        copyValue(operand);
    });
}

std::unique_ptr<SVF::AbstractDomain>
SemiSparseAbstractInterpretation::cloneCycleHeadState(const ICFGCycleWTO* cycle)
{
    // D-074 (Reviewer #6916, Boss #6919): a dependence head widens and narrows only its own state; no gather of the
    // cycle's values from other definition sites (and no scatter back).
    if (d074Cycles_.count(cycle))
        return std::make_unique<State>(state(cycle->head()->getICFGNode()));
    CensusAt censusAt(cycle->head()->getICFGNode());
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
        {
            const SVF::Interval interval = snapshot.interval(variable);
            const SVF::AddressSet addresses = snapshot.addressSet(variable);
            const ICFGNode* target = var->getICFGNode() ? var->getICFGNode() : node;
            // Pre-scheduled runtime: a value defined outside the cycle is not
            // in the cycle's write set and other tasks may read or write it.
            // Write it only when the write changes it (counted; Room #1714).
            // Under C the one-thread baseline skips the same writes (Boss #4180).
            const bool skipRule = pre::inPhase() || cSameRules();
            if ((skipRule || preCountScatter()) && !preInCycle(node, target))
            {
                const bool unchanged = preValueUnchanged(var, interval, addresses, target);
                preNoteOutsideWrite(!unchanged);
                if (unchanged && skipRule)
                    continue;
            }
            updateValue(var, interval, addresses, node);
        }
}

bool SemiSparseAbstractInterpretation::widenCycleState(const SVF::AbstractDomain& previous,
        const SVF::AbstractDomain& current, const ICFGCycleWTO* cycle)
{
    const bool fixpoint = Base::widenCycleState(previous, current, cycle);
    if (d074Cycles_.count(cycle))
        return fixpoint;
    const ICFGNode* head = cycle->head()->getICFGNode();
    const State snapshot = state(head);
    scatterCycleValues(snapshot, head);
    return fixpoint;
}

bool SemiSparseAbstractInterpretation::narrowCycleState(const SVF::AbstractDomain& previous,
        const SVF::AbstractDomain& current, const ICFGCycleWTO* cycle)
{
    const bool fixpoint = Base::narrowCycleState(previous, current, cycle);
    if (!fixpoint && !d074Cycles_.count(cycle))
    {
        const ICFGNode* head = cycle->head()->getICFGNode();
        const State snapshot = state(head);
        scatterCycleValues(snapshot, head);
    }
    return fixpoint;
}

namespace
{
void collectCycleNodes(const ICFGCycleWTO* cycle, Set<const ICFGNode*>& nodes)
{
    nodes.insert(cycle->head()->getICFGNode());
    for (const ICFGWTOComp* component : cycle->getWTOComponents())
        if (const auto* singleton = SVFUtil::dyn_cast<ICFGSingletonWTO>(component))
            nodes.insert(singleton->getICFGNode());
        else
            collectCycleNodes(SVFUtil::cast<ICFGCycleWTO>(component), nodes);
}

/// Nodes with an intra-procedural edge out of a WTO cycle they belong to.
void collectLoopExits(const ICFGWTOComp* component, Set<const ICFGNode*>& exits)
{
    const auto* cycle = SVFUtil::dyn_cast<ICFGCycleWTO>(component);
    if (!cycle)
        return;
    Set<const ICFGNode*> nodes;
    collectCycleNodes(cycle, nodes);
    for (const ICFGNode* node : nodes)
        for (const ICFGEdge* edge : node->getOutEdges())
            if (SVFUtil::isa<IntraCFGEdge>(edge) && !nodes.count(edge->getDstNode()))
                exits.insert(node);
    for (const ICFGWTOComp* inner : cycle->getWTOComponents())
        collectLoopExits(inner, exits);
}

/// AE_WPO_A (b): the head of every WTO cycle, nested cycles included.
void collectLoopHeads(const ICFGWTOComp* component, Set<const ICFGNode*>& heads)
{
    const auto* cycle = SVFUtil::dyn_cast<ICFGCycleWTO>(component);
    if (!cycle)
        return;
    heads.insert(cycle->head()->getICFGNode());
    for (const ICFGWTOComp* inner : cycle->getWTOComponents())
        collectLoopHeads(inner, heads);
}
} // namespace

FullSparseAbstractInterpretation::FullSparseAbstractInterpretation()
{
    aetime::routesStart = aetime::Clock::now();
    // -ae-dep-order item 3 (D-072): frees, variable-size allocations and their reads become route events.
    DepLifetimeSizeRoutes = RelationalOptions::DepOrder();
    // AE_ROUTES_SPLIT (print-only, Boss #7644/#7670): where route setup spends its time.
    const bool routesSplit = std::getenv("AE_ROUTES_SPLIT") != nullptr;
    const auto splitAt = [] { return aetime::Clock::now(); };
    // AE_ROUTES_META_THREAD=1 (Boss #7697 item 4): the lifetime/size route graph reads only points-to, the call
    // graph and the ICFG, so it is built on a second thread while this one builds memory SSA, the value-flow graph
    // and the content routes. Same inputs, same graph: only the setup time changes.
    static const bool metaThread = []
    {
        const char* value = std::getenv("AE_ROUTES_META_THREAD");
        return value && value[0] == '1';
    }();
    const bool metaAside = metaThread && RelationalOptions::DepOrder();
    std::thread metaWorker;
    double prefillSeconds = 0, metaSeconds = 0, joinWaitSeconds = 0;
    Set<const ICFGNode*> loopExits;
    // AE_WPO_A (b): every loop head is a route stop for every base, in both graphs (set until both are built).
    Set<const ICFGNode*> loopHeads;
    if (wpoA() && SparseRoutesOption())
    {
        for (const auto& [fun, wto] : preAnalysis->getFuncToWTO())
        {
            (void)fun;
            for (const ICFGWTOComp* component : wto->getWTOComponents())
                collectLoopHeads(component, loopHeads);
        }
        LoopHeadStops = &loopHeads;
    }
    const auto collectExits = [&]
    {
        if (SparseRoutesOption())
            for (const auto& [fun, wto] : preAnalysis->getFuncToWTO())
            {
                (void)fun;
                for (const ICFGWTOComp* component : wto->getWTOComponents())
                    collectLoopExits(component, loopExits);
            }
    };
    if (metaAside)
    {
        // The loop exits read only the WTO, so they can come first.
        collectExits();
        // getPts inserts a missing key (ptsMap[var]); touch every SVFIR node once here, so that afterwards both
        // threads only find existing keys. AE_ROUTES_META_PREFILL=0 skips it (the TSan control).
        static const bool prefill = []
        {
            const char* value = std::getenv("AE_ROUTES_META_PREFILL");
            return !value || value[0] != '0';
        }();
        const auto prefillStart = splitAt();
        if (prefill)
        {
            auto* pta = preAnalysis->getPointerAnalysis();
            for (auto it = svfir->begin(); it != svfir->end(); ++it)
                (void)pta->getPts(it->first);
        }
        prefillSeconds = aetime::since(prefillStart, splitAt());
        metaWorker = std::thread([this, &loopExits, &metaSeconds]
        {
            const auto start = aetime::Clock::now();
            metaRoutes_ = std::make_unique<SparseObjGraph>(MetaRoutes{}, *icfg, *preAnalysis->getPointerAnalysis(),
                          *svfir, SparseRoutesOption(), loopExits);
            metaSeconds = aetime::since(start, aetime::Clock::now());
        });
    }
    SVFGBuilder builder(true);
    builder.buildFullSVFG(preAnalysis->getPointerAnalysis());
    const auto afterSvfg = splitAt();
    if (!metaAside)
        collectExits();
    const auto afterExits = splitAt();
    if (RelationalOptions::DepOrder() && !metaAside)
        metaRoutes_ = std::make_unique<SparseObjGraph>(MetaRoutes{}, *icfg, *preAnalysis->getPointerAnalysis(),
                      *svfir, SparseRoutesOption(), loopExits);
    const auto afterMeta = splitAt();
    // D-073 option 2 (Room #6675/#6677): under -ae-dep-order a base that only passes a call skips the call and its
    // return site, so neither copies it. It must stop where a callee may be external or recursive, or where a
    // capped call could weaken it (capHavoc's capWrites_/capWritesAll_). AE_DEP_PASS_CALLS=0 keeps v1.10's stops.
    static const bool passCalls = []
    {
        const char* value = std::getenv("AE_DEP_PASS_CALLS");
        return !value || value[0] != '0';
    }();
    if (RelationalOptions::DepOrder() && passCalls)
    {
        if (capAny() && capWrites_.empty())
            capPrepare();
        auto* pta = preAnalysis->getPointerAnalysis();
        DepCallPass = [this, pta](const CallICFGNode* call, NodeBS& keep)
        {
            std::vector<const FunObjVar*> callees;
            if (const FunObjVar* callee = call->getCalledFunction())
                callees.push_back(callee);
            else if (callGraph->hasIndCSCallees(call))
                for (const FunObjVar* callee : callGraph->getIndCSCallees(call))
                    callees.push_back(callee);
            if (callees.empty() || isExtCall(call))
                return false;
            for (const FunObjVar* callee : callees)
            {
                if (callee->isDeclaration() || SVFUtil::isExtCall(callee))
                    return false;
                if (pta->inSameCallGraphSCC(call->getCaller(), callee))
                    return false;
                if (capAny())
                {
                    if (capWritesAll_.count(callee))
                        return false;
                    if (const auto found = capWrites_.find(callee); found != capWrites_.end())
                        keep |= found->second;
                }
            }
            return true;
        };
    }
    // The meta thread reads loopExits, so the content graph takes a copy while it runs.
    objRoutes_ = std::make_unique<SparseObjGraph>(
                     *builder.getSVFG(), *icfg, *preAnalysis->getPointerAnalysis(),
                     *svfir, SparseRoutesOption(),
                     metaAside ? Set<const ICFGNode*>(loopExits) : std::move(loopExits));
    DepCallPass = nullptr;
    if (metaWorker.joinable())
    {
        const auto joinStart = splitAt();
        metaWorker.join();
        joinWaitSeconds = aetime::since(joinStart, splitAt());
        std::fprintf(stderr, "AE_ROUTES_META_THREAD prefill_s=%.3f meta_s=%.3f join_wait_s=%.3f\n", prefillSeconds,
                     metaSeconds, joinWaitSeconds);
    }
    LoopHeadStops = nullptr;
    if (!loopHeads.empty())
        std::fprintf(stderr, "AE_WPO_A route_stop_heads=%zu\n", loopHeads.size());
    const auto afterObj = splitAt();
    // D-076 (Reviewer #6901 R3): a capped call's havoc lands at its return site, so no base it may write or free may
    // pass that call on an option-2 route. Checked for every D-076 call.
    if (recTopOn())
        for (NodeID id : recTopCalls_)
        {
            const auto* call = SVFUtil::cast<CallICFGNode>(icfg->getICFGNode(id));
            const NodeBS* keep = objRoutes_->passKeep(call);
            if (!keep)
                continue;
            NodeBS needed;
            bool all = false;
            for (const FunObjVar* callee : capCallees(call))
            {
                all |= capWritesAll_.count(callee) != 0;
                if (const auto w = capWrites_.find(callee); w != capWrites_.end())
                    needed |= w->second;
                if (const auto f = capFrees_.find(callee); f != capFrees_.end())
                    for (NodeID object : f->second)
                        if (const auto* base = svfir->getBaseObject(object))
                            needed.set(base->getId());
            }
            if (const auto extra = capCallExtra_.find(id); extra != capCallExtra_.end())
            {
                needed |= extra->second.first;
                all |= extra->second.second;
            }
            needed.intersectWithComplement(*keep);
            if (all || !needed.empty())
            {
                std::fprintf(stderr, "AE_RECURSIVE_TOP: call %u passes %u bases its capped callees may write%s\n",
                             id, needed.count(), all ? " (write-all)" : "");
                std::abort();
            }
        }
    aetime::routesEnd = aetime::Clock::now();
    if (routesSplit)
        std::fprintf(stderr, "AE_ROUTES_SPLIT total_s=%.3f svfg_build_s=%.3f loop_exits_s=%.3f meta_routes_s=%.3f "
                     "obj_routes_s=%.3f rectop_check_s=%.3f\n", aetime::since(aetime::routesStart, aetime::routesEnd),
                     aetime::since(aetime::routesStart, afterSvfg), aetime::since(afterSvfg, afterExits),
                     aetime::since(afterExits, afterMeta), aetime::since(afterMeta, afterObj),
                     aetime::since(afterObj, aetime::routesEnd));
    // AE_DET_STATIC_DUMP=<file> (diagnostic, DET.md §3): write the static id
    // maps; AE_DET_STATIC_EXIT=1 then stops before the analysis.
    if (const char* dumpFile = std::getenv("AE_DET_STATIC_DUMP"))
    {
        detStaticDump(dumpFile, *svfir, *icfg, *preAnalysis, *builder.getSVFG(), objRoutes_.get());
        if (std::getenv("AE_DET_STATIC_EXIT"))
            std::exit(0);
    }
    // AE_ROUTE_SHAPE (diagnostic): route edges by where they cross functions.
    // body_from_other counts routes from another function's node straight
    // into a body node (neither entry nor return site), the C1 body class.
    if (std::getenv("AE_ROUTE_SHAPE"))
    {
        std::uint64_t self = 0, intra = 0, global = 0, entryFromCall = 0, entryOther = 0,
                      retFromCallee = 0, retOther = 0, bodyOther = 0;
        unsigned shown = 0;
        for (const auto& [id, node] : *icfg)
        {
            (void)id;
            for (const auto* edge : objRoutes_->getInputs(node))
            {
                const ICFGNode* source = edge->getSrcNode()->getICFGNode();
                if (source == node)
                    ++self;
                else if (!source->getFun())
                    ++global;
                else if (source->getFun() == node->getFun())
                    ++intra;
                else if (SVFUtil::isa<FunEntryICFGNode>(node))
                    ++(SVFUtil::isa<CallICFGNode>(source) ? entryFromCall : entryOther);
                else if (SVFUtil::isa<RetICFGNode>(node))
                    ++(SVFUtil::isa<FunExitICFGNode>(source) ? retFromCallee : retOther);
                else
                {
                    ++bodyOther;
                    if (shown++ < 8)
                        SVFUtil::errs() << "AE_ROUTE_SHAPE body_from_other node=" << node->getId()
                                        << " fun=" << node->getFun()->getName() << " source=" << source->getId()
                                        << " source_fun=" << source->getFun()->getName() << '\n';
                }
            }
        }
        SVFUtil::errs() << "AE_ROUTE_SHAPE self=" << self << " intra=" << intra << " global=" << global
                        << " entry_from_call=" << entryFromCall << " entry_other=" << entryOther
                        << " ret_from_exit=" << retFromCallee << " ret_other=" << retOther
                        << " body_from_other=" << bodyOther << '\n';
    }
}

bool FullSparseAbstractInterpretation::isArmLive(const IntraCFGEdge* passed)
{
    // The test the merge applies to a route leaving this branch on this edge.
    const ICFGNode* branch = passed->getSrcNode();
    if (!hasAbsState(branch))
        return false;
    if (!passed->getCondition())
        return !state(branch).isBottom();
    if (!isBranchEdgeFeasibleAt(passed, branch))
        return false;
    State refined = state(branch);
    return collectBranchRefinement(passed, refined);
}

FullSparseAbstractInterpretation::~FullSparseAbstractInterpretation() = default;

FullSparseAbstractInterpretation::State FullSparseAbstractInterpretation::
propagatedState(const State& source) const
{
    // -ae-dep-order: no state rides a whole-state chain (D-072); facets travel on the routes.
    if (depCtl_)
        return source.isBottom() ? bottomState() : topState();
    return facetState(source);
}

FullSparseAbstractInterpretation::State FullSparseAbstractInterpretation::chainOf(const State& source) const
{
    if (source.isBottom())
        return bottomState();
    if (const State* shadow = source.chainShadow())
        return *shadow;
    return facetState(source);
}

FullSparseAbstractInterpretation::State FullSparseAbstractInterpretation::
facetState(const State& source) const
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
    // D-083 (AE_UNKNOWN_DEREF_ALARM=1): the store wrote only the known targets, so it defines only those.
    // I-011 (AE_I011=1) never drops an `any` target, so it keeps the all-cells definitions.
    static const bool unknownAlarm = [] { const char* e = std::getenv("AE_UNKNOWN_DEREF_ALARM"); return e && std::string(e) == "1"; }() &&
                                     !i011::on();
    if (targets.hasUnknownObject() && unknownAlarm)
    {
    }
    else if (targets.hasUnknownObject())
    {
        preCheckAll();
        for (const auto& [location, variable] : adapter_.memoryLayout().cells())
        {
            (void)variable;
            record(location);
        }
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

std::uint64_t FullSparseAbstractInterpretation::newCoordinateSerial()
{
    static std::atomic<std::uint64_t> next{0};
    return ++next;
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

void FullSparseAbstractInterpretation::preNodeSets(const ICFGNode* node, NodeBS& reads,
                                                   NodeBS& writes)
{
    Base::preNodeSets(node, reads, writes);
    // Memory reaches the node along its routes; J1 reads each passed branch.
    const bool callerOnly = preEntryCallerSets_ && SVFUtil::isa<FunEntryICFGNode>(node);
    // -ae-dep-order: lifetimes and sizes arrive on the meta routes; a capped return reads them at its call.
    const bool capped = metaRoutes_ && capAny() && cappedReturn(node);
    for (const SparseObjGraph* routes : {objRoutes_.get(), metaRoutes_.get()})
        if (routes)
            for (const auto* edge : routes->getInputs(node))
            {
                const ICFGNode* source = edge->getSrcNode()->getICFGNode();
                if (callerOnly && source != node && SVFUtil::isa<CallICFGNode>(source))
                    continue; // the activating site's routes: preEntrySiteReads
                if (routes == metaRoutes_.get() && capped && source != node && SVFUtil::isa<FunExitICFGNode>(source))
                    source = SVFUtil::cast<RetICFGNode>(node)->getCallICFGNode();
                reads.set(source->getId());
                if (const auto* arrivals = routes->getArrivals(edge))
                    for (const auto& [passed, bases] : arrivals->passed)
                    {
                        (void)bases;
                        reads.set(passed->getSrcNode()->getId());
                    }
            }
}

int FullSparseAbstractInterpretation::preReadKind(const ICFGNode* node, const ICFGNode* source) const
{
    // AE_WPO_CHECK (print-only): a route from `source` (contents, lifetimes, sizes) or a branch a route passed.
    for (const SparseObjGraph* routes : {objRoutes_.get(), metaRoutes_.get()})
        if (routes)
            for (const auto* edge : routes->getInputs(node))
            {
                if (edge->getSrcNode()->getICFGNode() == source)
                    return 3;
                if (const auto* arrivals = routes->getArrivals(edge))
                    for (const auto& [passed, bases] : arrivals->passed)
                    {
                        (void)bases;
                        if (passed->getSrcNode() == source)
                            return 3;
                    }
            }
    return Base::preReadKind(node, source);
}

void FullSparseAbstractInterpretation::preEntrySiteReads(const ICFGNode* entry, const ICFGNode* site,
                                                         NodeBS& reads)
{
    Base::preEntrySiteReads(entry, site, reads);
    for (const SparseObjGraph* routes : {objRoutes_.get(), metaRoutes_.get()})
        if (routes)
            for (const auto* edge : routes->getInputs(entry))
            {
                if (edge->getSrcNode()->getICFGNode() != site)
                    continue;
                if (const auto* arrivals = routes->getArrivals(edge))
                    for (const auto& [passed, bases] : arrivals->passed)
                    {
                        (void)bases;
                        reads.set(passed->getSrcNode()->getId());
                    }
            }
}

bool FullSparseAbstractInterpretation::preSelfDependent(const ICFGNode* node) const
{
    if (Base::preSelfDependent(node))
        return true;
    for (const SparseObjGraph* routes : {objRoutes_.get(), metaRoutes_.get()})
        if (routes)
            for (const auto* edge : routes->getInputs(node))
                if (edge->getSrcNode()->getICFGNode() == node)
                    return true;
    return false;
}

void FullSparseAbstractInterpretation::routeBranchEdges(const ICFGNode* node,
                                                        std::vector<const IntraCFGEdge*>& edges) const
{
    for (const SparseObjGraph* routes : {objRoutes_.get(), metaRoutes_.get()})
        if (routes)
            for (const auto* edge : routes->getInputs(node))
            {
                if (edge->getSrcNode()->branch)
                    edges.push_back(edge->getSrcNode()->branch);
                if (const auto* arrivals = routes->getArrivals(edge))
                    for (const auto& passed : arrivals->passed)
                        edges.push_back(passed.first);
            }
    std::sort(edges.begin(), edges.end());
    edges.erase(std::unique(edges.begin(), edges.end()), edges.end());
}

void FullSparseAbstractInterpretation::collectComponentRouteInputs(const ICFGNode* node,
        const Set<const ICFGNode*>& inside, ComponentRoutes& inputs)
{
    readcheck::Mute mute;
    OvlAt ovlAt(node);
    std::vector<const SparseObjEdge*> edges(objRoutes_->getInputs(node).begin(), objRoutes_->getInputs(node).end());
    if (metaRoutes_)
        edges.insert(edges.end(), metaRoutes_->getInputs(node).begin(), metaRoutes_->getInputs(node).end());
    for (const auto* edge : edges)
    {
        const auto* source = edge->getSrcNode()->getICFGNode();
        // C: a callee output at a return site whose call is in the component
        // comes from the component's own run (tested first: under overlays
        // that callee has no record before the component runs).
        if (entryCallerOnly() && source->getFun() != node->getFun())
            if (const auto* ret = SVFUtil::dyn_cast<RetICFGNode>(node))
                if (inside.count(ret->getCallICFGNode()))
                    continue;
        if (inside.count(source) || inputs.count(source->getId()) || !hasAbsState(source))
            continue;
        auto sourceState = state(source);
        // A source in another function (a callee's exit at a return site whose call is outside the component,
        // e.g. on the return path of a recursive SCC's WTO; a caller's call node at an entry) is read where its
        // state was just read: in node's activation, so a return site reaches the callee through the call's
        // record. In its own context the callee has no frame on the chain (Room #5151: wget, dot_set_params).
        collectComponentScalarInputs(source, sourceState, source->getFun() != node->getFun() ? node : nullptr);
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
    // Other threads may read the same sets: test with a private cursor.
    if (accepted != supports.end() && accepted->second.testShared(object.getId()))
        return false;
    // A missing cell at a sparse read can also be ordinary uninitialized
    // storage. Require an incoming route that could supply its definition.
    const auto* base = staticMemoryCell(object).base;
    if (!base)
        return false;
    const bool entry = SVFUtil::isa<FunEntryICFGNode>(node);
    auto* self = const_cast<FullSparseAbstractInterpretation*>(this);
    for (const auto* edge : objRoutes_->getInputs(node))
    {
        const auto* origin = edge->getSrcNode()->getICFGNode();
        if (origin == node || !edge->getBases().testShared(base->getId()))
            continue;
        // C: the merge reads an entry's routes only from its activating site.
        if (entry && SVFUtil::isa<CallICFGNode>(origin) && !self->entryJoins(node, origin))
            continue;
        const auto source = supports.find(origin);
        if (source != supports.end() && source->second.testShared(object.getId()))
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

// AE_FACET_REUSE (Boss #7720): per node, the last facet step's inputs (as size-map and lifetime handles) and its
// result. Lifetime handles take part only when some input carries a freed mark, the only case that writes them.
namespace facetreuse
{
using Handle = BoxAddressDomain::SharedAllocationSizes;
using Life = LifetimeDomain::Handle;
struct In
{
    const SparseObjEdge* edge;
    Handle sizes;
    Life life; // empty unless this input carries a freed mark
    bool freed;
    NodeBS dropped;
};
struct Entry
{
    Handle before;
    Life beforeLife; // empty unless anyFreed
    bool anyFreed = false;
    std::size_t objects = 0; // SVFIR node count when anyFreed: a new field object would change the release set
    std::vector<In> ins;
    Handle result;
    Life resultLife;
    bool sameKey(const Entry& other) const
    {
        if (before != other.before || anyFreed != other.anyFreed || objects != other.objects ||
                !(beforeLife == other.beforeLife) ||
                ins.size() != other.ins.size())
            return false;
        for (std::size_t i = 0; i < ins.size(); ++i)
            if (ins[i].edge != other.ins[i].edge || ins[i].sizes != other.ins[i].sizes ||
                    ins[i].freed != other.ins[i].freed || !(ins[i].life == other.ins[i].life) ||
                    !(ins[i].dropped == other.ins[i].dropped))
                return false;
        return true;
    }
};
std::atomic<std::uint64_t> hits{0}, misses{0}, sameContent{0}, freedHits{0}, freedMisses{0};
// Shared by all worker threads, so a node's last step is found whichever thread runs it next. An entry is immutable
// once stored; a lookup copies its pointer under the shard lock and compares outside it.
struct Shard
{
    std::mutex lock;
    std::unordered_map<NodeID, std::shared_ptr<const Entry>> entries;
};
constexpr std::size_t shardCount = 64;
Shard shards[shardCount];
std::shared_ptr<const Entry> lookup(NodeID node)
{
    Shard& shard = shards[node % shardCount];
    std::lock_guard<std::mutex> guard(shard.lock);
    const auto found = shard.entries.find(node);
    return found == shard.entries.end() ? nullptr : found->second;
}
void store(NodeID node, std::shared_ptr<const Entry> entry)
{
    Shard& shard = shards[node % shardCount];
    std::lock_guard<std::mutex> guard(shard.lock);
    shard.entries[node] = std::move(entry);
}
struct Report
{
    ~Report()
    {
        if (std::getenv("AE_FACET_REUSE") && std::string(std::getenv("AE_FACET_REUSE")) != "0")
            std::fprintf(stderr, "AE_FACET_REUSE hits=%llu misses=%llu same_content=%llu freed_hits=%llu freed_misses=%llu\n",
                         (unsigned long long)hits.load(), (unsigned long long)misses.load(),
                         (unsigned long long)sameContent.load(), (unsigned long long)freedHits.load(),
                         (unsigned long long)freedMisses.load());
    }
} report;
} // namespace facetreuse

bool FullSparseAbstractInterpretation::facetReuseOn()
{
    static const bool on = [] { const char* v = std::getenv("AE_FACET_REUSE"); return v && *v && *v != '0'; }();
    return on;
}

bool FullSparseAbstractInterpretation::mergeStatesFromPredecessors(
    const ICFGNode* node)
{
    readcheck::MergeScope merging(node);
    OvlAt ovlAt(node);
    if (capOn() && capTopEntry(node))
        return Base::mergeStatesFromPredecessors(node);
    const bool capped = capAny() && cappedReturn(node);
    NodeBS cappedBases; // bases routed from the exits of the callees a capped call never ran (Reviewer #4894 B)
    std::optional<State> previous;
    NodeBS previousSupport;
    const auto& edges = objRoutes_->getInputs(node);
    for (const auto* edge : edges)
        if (edge->getSrcNode()->getICFGNode() == node && hasAbsState(node))
        {
            previous = state(node);
            previousSupport = std::move(memoryDefinitionSupport_[node]);
            break;
        }
    memoryDefinitionSupport_.erase(node);
    // -ae-dep-order: a meta self edge reads the node's own last state, taken before the merge overwrites it.
    std::optional<State> metaPrevious;
    if (metaRoutes_ && !previous && hasAbsState(node))
        for (const auto* edge : metaRoutes_->getInputs(node))
            if (edge->getSrcNode()->getICFGNode() == node)
            {
                metaPrevious = state(node);
                break;
            }
    if (!Base::mergeStatesFromPredecessors(node))
        return false;
    const double memoryStart = pre::spanClock();
    static const bool mergeProfileOn = std::getenv("AE_MERGE_PROFILE") != nullptr;
    const double mergeProfileStart = mergeProfileOn
        ? std::chrono::duration<double>(std::chrono::steady_clock::now().time_since_epoch()).count() : 0.0;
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
    Map<const IntraCFGEdge*, bool> armLive;
    const bool entry = SVFUtil::isa<FunEntryICFGNode>(node);
    // J1: the bases of a route edge that arrive only by passing a branch edge that is not live at its branch.
    const auto droppedOn = [&](const SparseObjGraph& routes, const SparseObjEdge* edge)
    {
        NodeBS dropped;
        if (const auto* arrivals = routes.getArrivals(edge))
        {
            NodeBS live;
            for (const auto& [passed, bases] : arrivals->passed)
            {
                NodeBS pending = bases;
                pending.intersectWithComplement(arrivals->direct);
                if (pending.empty())
                    continue;
                dropped |= pending;
                auto known = armLive.find(passed);
                if (known == armLive.end())
                {
                    preCensusRead(node, passed->getSrcNode(), CensusRead::Arm);
                    known = armLive.emplace(passed, isArmLive(passed)).first;
                }
                if (known->second)
                    live |= pending;
            }
            dropped.intersectWithComplement(live);
        }
        return dropped;
    };
    // -ae-dep-order (D-072): lifetimes and allocation sizes are per-object values on the routes. A route edge from
    // a live source carries each of its bases' freed marks (base and fields) and allocation size, under the same
    // source, branch and J1 tests the contents pass below. Done first so the freed status is final before
    // contents are mapped (a freed object's contents live in the black-hole cell).
    // The meta graph (Logan #6525) carries them when built.
    const SparseObjGraph& facetRoutes = metaRoutes_ ? *metaRoutes_ : *objRoutes_;
    // One route edge's lifetimes and sizes into the merged state (the facet step's body).
    const auto applyFacets = [&](const SparseObjEdge* edge, const State* input, const NodeBS& dropped, bool anyFreed)
    {
        for (NodeID base : edge->getBases())
        {
            if (dropped.test(base))
                continue;
            if (anyFreed)
            {
                const BaseObjVar* baseObject = svfir->getBaseObject(base);
                const auto release = [&](NodeID id)
                {
                    const auto* object = svfir->getObjVar(id);
                    if (!object)
                        return;
                    const Location location = adapter_.location(*object);
                    if (input->lifetimes().mayBeFreed(location))
                        merged.lifetimes().release(location);
                };
                release(base);
                for (NodeID id : svfir->getAllFieldsObjVars(baseObject))
                    release(id);
            }
            if (const Interval* size = input->allocationSize(base))
                merged.observeAllocationSize(base, *size);
        }
    };
    static const bool traceFacet = std::getenv("AE_I011_TRACE") != nullptr;
    // AE_FACET_REUSE=1 (Boss #7720): the edges' decisions are taken first; when no input carries a freed mark, the
    // sizes this step produces depend only on the merged state's sizes before it and, per contributing edge, on the
    // edge, its dropped bases and its input's size map. If all of these are the same objects as at this node's
    // last facet step (on this thread), the result is that step's result and is reused. Size maps are shared and
    // copied on write, and the cache holds every map it compares, so an equal handle means equal content.
    const bool reuse = facetReuseOn() && !traceFacet;
    struct FacetIn
    {
        const SparseObjEdge* edge;
        const State* input;
        NodeBS dropped;
        bool anyFreed;
    };
    std::vector<FacetIn> facetIns;
    if (depCtl_)
        for (const auto* edge : facetRoutes.getInputs(node))
        {
            const auto* sourceNode = edge->getSrcNode();
            const ICFGNode* source = sourceNode->getICFGNode();
            if (entry && source != node && SVFUtil::isa<CallICFGNode>(source) && !entryJoins(node, source))
                continue;
            // A capped call never ran its callees: the bases routed from their exits keep the lifetimes and sizes
            // that reached the call (the call's chi reads them; capHavoc then adds the capped frees).
            const bool cappedExit = capped && source != node && SVFUtil::isa<FunExitICFGNode>(source);
            const ICFGNode* from = cappedExit ? SVFUtil::cast<RetICFGNode>(node)->getCallICFGNode() : source;
            const State* input = from == node ? (previous ? &*previous : metaPrevious ? &*metaPrevious : nullptr)
                                 : (hasAbsState(from) ? &state(from) : nullptr);
            if (!input || input->isBottom())
                continue;
            std::optional<State> refined;
            if (!cappedExit && sourceNode->branch)
            {
                const BranchMemory decision = refineBranchMemory(sourceNode->branch, *input, refined);
                if (decision == BranchMemory::Infeasible ||
                        (decision == BranchMemory::Unrefined && !PreserveFeasibleBranchMemory()))
                    continue;
            }
            NodeBS dropped = cappedExit ? NodeBS() : droppedOn(facetRoutes, edge);
            const bool anyFreed = !input->lifetimes().isBottom();
            if (traceFacet)
            {
                std::string bases;
                for (NodeID base : edge->getBases())
                    bases += std::to_string(base) + (dropped.test(base) ? "(dropped)," : ",");
                SVFUtil::errs() << "I011_FACET node=" << node->getId() << " from=" << from->getId()
                                << " anyFreed=" << anyFreed << " bases=" << bases << "\n";
            }
            if (reuse)
                facetIns.push_back({edge, input, std::move(dropped), anyFreed});
            else
                applyFacets(edge, input, dropped, anyFreed);
        }
    if (depCtl_ && reuse)
    {
        bool anyFreed = false;
        for (const FacetIn& in : facetIns)
            anyFreed = anyFreed || in.anyFreed;
        facetreuse::Entry key;
        key.before = merged.allocationSizesHandle();
        key.anyFreed = anyFreed;
        if (anyFreed)
        {
            key.beforeLife = merged.lifetimes().handle();
            key.objects = svfir->getTotalNodeNum();
        }
        key.ins.reserve(facetIns.size());
        for (const FacetIn& in : facetIns)
            key.ins.push_back({in.edge, in.input->allocationSizesHandle(),
                               in.anyFreed ? in.input->lifetimes().handle() : facetreuse::Life{}, in.anyFreed,
                               in.dropped});
        const std::shared_ptr<const facetreuse::Entry> found = facetreuse::lookup(node->getId());
        if (found && found->sameKey(key))
        {
            ++(anyFreed ? facetreuse::freedHits : facetreuse::hits);
            merged.adoptAllocationSizes(found->result);
            if (anyFreed)
                merged.lifetimes().adopt(found->resultLife);
        }
        else
        {
            ++(anyFreed ? facetreuse::freedMisses : facetreuse::misses);
            for (const FacetIn& in : facetIns)
                applyFacets(in.edge, in.input, in.dropped, in.anyFreed);
            // Keep one handle per content: an equal result takes the previous result's handle, so the nodes
            // that read this one see the same objects as before.
            if (found)
            {
                const bool sameSizes = merged.sameAllocationSizesAs(found->result);
                if (sameSizes)
                    merged.adoptAllocationSizes(found->result);
                if (anyFreed && found->anyFreed &&
                        merged.lifetimes().handle().sameContent(found->resultLife))
                    merged.lifetimes().adopt(found->resultLife);
                if (sameSizes)
                    ++facetreuse::sameContent;
            }
            key.result = merged.allocationSizesHandle();
            if (anyFreed)
                key.resultLife = merged.lifetimes().handle();
            facetreuse::store(node->getId(), std::make_shared<const facetreuse::Entry>(std::move(key)));
        }
    }
    const bool targetAllLive = merged.lifetimes().isBottom();
    const NodeID blackHole = svfir->getBlackHoleNode();
    CensusAt censusAt(node);
    std::uint64_t profileUsed = 0, profilePairs = 0;
    for (const auto* edge : edges)
    {
        const auto* sourceNode = edge->getSrcNode();
        const ICFGNode* source = sourceNode->getICFGNode();
        // C: memory enters a callee only through its activating call site.
        if (entry && source != node && SVFUtil::isa<CallICFGNode>(source) && !entryJoins(node, source))
            continue;
        if (capped && source != node && SVFUtil::isa<FunExitICFGNode>(source))
        {
            cappedBases |= edge->getBases();
            continue;
        }
        // Overlays: a return site's routes from another function come from
        // the callee exit its call ran (Room #2095 P2).
        if (ovlOn() && source != node && source->getFun() && source->getFun() != node->getFun() &&
                !SVFUtil::isa<FunEntryICFGNode>(node) &&
                !(SVFUtil::isa<RetICFGNode>(node) && SVFUtil::isa<FunExitICFGNode>(source)))
        {
            SVFUtil::errs() << "AE_OVL: route from another function into node " << node->getId()
                            << " from " << source->getId() << "\n";
            std::abort();
        }
        if (source != node || previous)
            preCensusRead(node, source, CensusRead::Route);
        const State* input =
            source == node ? (previous ? &*previous : nullptr)
            : (hasAbsState(source) ? &state(source) : nullptr);
        if (!input)
            continue;
        ++profileUsed;
        profilePairs += edge->getBases().count();
        std::optional<State> refined;
        const State* values = input;
        if (sourceNode->branch)
        {
            const BranchMemory decision = refineBranchMemory(sourceNode->branch, *input, refined);
            if (decision == BranchMemory::Infeasible ||
                    (decision == BranchMemory::Unrefined && !PreserveFeasibleBranchMemory()))
                continue;
            if (decision == BranchMemory::Refined)
                values = &*refined;
        }
        // J1: a base that reached this node only by passing a branch counts
        // only if one of the branch edges it passed is feasible there.
        const NodeBS dropped = droppedOn(*objRoutes_, edge);
        static const char* probeNode = std::getenv("AE_PROBE_MERGE");
        if (probeNode && node->getId() == (NodeID)std::atoi(probeNode))
        {
            std::string bases, drops;
            for (NodeID base : edge->getBases())
                bases += std::to_string(base) + ",";
            for (NodeID base : dropped)
                drops += std::to_string(base) + ",";
            SVFUtil::errs() << "AE_PROBE_MERGE node=" << node->getId() << " source=" << source->getId()
                            << " live=" << hasAbsState(source) << " branch=" << (sourceNode->branch != nullptr)
                            << " arrivals=" << (objRoutes_->getArrivals(edge) != nullptr)
                            << " bases=" << bases << " dropped=" << drops << '\n';
        }
        static const NodeBS noSupport;
        const auto sourceSupport = std::as_const(memoryDefinitionSupport_).find(source);
        const NodeBS& support = source == node ? previousSupport
                                : sourceSupport != memoryDefinitionSupport_.end() ? sourceSupport->second
                                : noSupport;
        // Other merges may read the same source's support (no shared cursor).
        NodeBS::Reader supportReader(support);
        const bool sourceAllLive = values->lifetimes().isBottom();
        bool canImportFresh = merged.canImportFreshBoxFrom(*values);
        const bool reuseGuards = canImportFresh && values == input &&
                                 sourceAllLive && targetAllLive;
        State::ObjectInitialization initialization(*input);
        NodeBS pendingBounds;
        std::optional<State> walkSource;
        const auto importFresh = [&](Variable content,
                                     State::CoordinateInitialization guards, bool batch)
        {
            if (merged.importFreshBoxCoordinate(content, *values, guards, batch) && batch)
                pendingBounds.set(content.id());
        };
        // The type of each PAG object, cached per thread: the pre-scheduled
        // runtime merges on several threads. Fields added during analysis
        // get their own entries; field membership is still read live.
        thread_local std::uint64_t coordinateOwner = 0;
        thread_local std::vector<std::pair<const ObjVar*, Variable>> fieldCoordinates;
        if (coordinateOwner != coordinateSerial_)
        {
            fieldCoordinates.clear();
            coordinateOwner = coordinateSerial_;
        }
        for (NodeID base : edge->getBases())
        {
            if (dropped.test(base))
                continue;
            // No field-set key (E1): a field created by a concurrent task has
            // no value and no definition at the source, which the DAG orders
            // before this merge, so the loop below skips it. Batched and
            // single imports copy the same bounds.
            const auto& fields = svfir->getAllFieldsObjVars(svfir->getBaseObject(base));
            if (traceLoad)
                SVFUtil::errs() << "AE_WALK_ROUTE read=" << node->getId()
                                << " source=" << source->getId()
                                << " site=" << source->getSourceLoc()
                                << " base=" << base
                                << " marker=" << (values->walkMarker(base) != nullptr) << '\n';
            const bool batch = canImportFresh && fields.count() >= 16;
            for (NodeID id : fields)
            {
                if (id >= fieldCoordinates.size())
                    fieldCoordinates.resize(std::max<std::size_t>(id + std::size_t{1},
                                                                    fieldCoordinates.size() * 2));
                auto& field = fieldCoordinates[id];
                if (!field.first)
                {
                    const auto* object = SVFUtil::dyn_cast<ObjVar>(svfir->getSVFVar(id));
                    if (!object)
                        continue;
                    field = {object, adapter_.contentVariable(*object)};
                }
                const auto [object, content] = field;
                const auto skip = [&] { if (absentTop && !values->walkMarker(base)) skipped.set(id); };
                if (!absentTop && needsWalkValue(*object, *values))
                {
                    // Materialize in a local source so a late field affects
                    // this predecessor even when another already defined it.
                    if (!walkSource)
                        walkSource = *values;
                    materializeWalkValue(*object, *walkSource);
                    const Variable from = memoryVariable(*object, *walkSource);
                    const Variable to = memoryVariable(*object, merged);
                    if (pulled.test_and_set(id))
                        merged.assignValueFrom(to, *walkSource, from);
                    else
                        merged.joinValueFrom(to, *walkSource, from);
                    continue;
                }
                if (reuseGuards)
                {
                    const auto guards = initialization.initialization(content);
                    if (!guards.hasInitializedFacet() && !supportReader.test(id))
                    {
                        skip();
                        continue;
                    }
                    if (pulled.test_and_set(id))
                        importFresh(content, guards, batch);
                    else if (!pendingBounds.test(id) &&
                             !merged.retainsCanonicalBoxCoordinate(content, *input, guards))
                        merged.joinBoxCoordinateFrom(content, *input, content, guards);
                    continue;
                }

                if (!input->hasValue(content) && !supportReader.test(id))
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
                const Variable from = sourceAllLive ? content : routedContent(*values);
                const Variable to = targetAllLive ? content : routedContent(merged);
                if (pulled.test_and_set(id))
                {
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
            merged.importFreshObjectBounds(*values, boundIds);
        }
    }
    if (absentTop && !merged.isBottom())
        for (NodeID id : pulled & skipped)
        {
            // C: the coordinate cache is per thread and scoped to the loop above; look the field up again.
            const auto* object = SVFUtil::cast<ObjVar>(svfir->getSVFVar(id));
            const Variable content = memoryVariable(*object, merged);
            merged.addUninitializedNumericalAlternative(content);
            merged.addUninitializedAddressAlternative(content);
        }
    // AE_PRE_SPAN: memory merges over 64 or more objects could be split by
    // object (route b); their time is reported separately.
    if (memoryStart > 0 && pulled.count() >= 64)
        pre::addSplittable(pre::spanClock() - memoryStart);
    // AE_MERGE_PROFILE (diagnostic, one thread): merges over 64 or more objects by node kind, with their input
    // edges and object-edge pairs, and the time of the memory part.
    static const bool mergeProfile = std::getenv("AE_MERGE_PROFILE") != nullptr;
    if (mergeProfile && pulled.count() >= 64)
    {
        struct Row { std::uint64_t n = 0, objects = 0, edges = 0, pairs = 0; double seconds = 0; };
        static std::map<std::string, Row> rows;
        static std::vector<std::uint64_t> edgeHist(8, 0);
        static bool registered = false;
        if (!registered)
        {
            registered = true;
            std::atexit([] {
                for (const auto& [kind, row] : rows)
                    std::fprintf(stderr, "AE_MERGE_PROFILE kind=%s merges=%llu objects=%llu edges=%llu pairs=%llu seconds=%.3f\n",
                                 kind.c_str(), (unsigned long long)row.n, (unsigned long long)row.objects,
                                 (unsigned long long)row.edges, (unsigned long long)row.pairs, row.seconds);
                std::string hist;
                for (std::uint64_t v : edgeHist)
                    hist += " " + std::to_string(v);
                std::fprintf(stderr, "AE_MERGE_PROFILE edges_hist(1,2,3,4,5-8,9-16,17-64,65+)=%s\n", hist.c_str());
            });
        }
        std::string kind = SVFUtil::isa<FunEntryICFGNode>(node) ? "entry" : SVFUtil::isa<FunExitICFGNode>(node) ? "exit"
                           : SVFUtil::isa<CallICFGNode>(node) ? "call" : SVFUtil::isa<RetICFGNode>(node) ? "ret" : "intra";
        if (preCycleNodes_.count(node))
            kind += "-head";
        const std::uint64_t used = profileUsed, pairs = profilePairs;
        // Pure pass-through at a call or return: bases the call routes straight to its return site (bypass) that
        // no callee reads or returns, and that no capped call could weaken (capWrites, or all if capWritesAll).
        static std::map<std::string, std::pair<std::uint64_t, double>> pass;
        static bool passRegistered = false;
        if (!passRegistered)
        {
            passRegistered = true;
            std::atexit([] {
                for (const auto& [k, v] : pass)
                    std::fprintf(stderr, "AE_MERGE_PASS kind=%s pass_objects=%llu pass_seconds_est=%.3f\n", k.c_str(),
                                 (unsigned long long)v.first, v.second);
            });
        }
        const CallICFGNode* call = SVFUtil::dyn_cast<CallICFGNode>(node);
        if (const auto* ret = SVFUtil::dyn_cast<RetICFGNode>(node))
            call = ret->getCallICFGNode();
        if (call)
        {
            const RetICFGNode* ret = call->getRetICFGNode();
            NodeBS bypass, mu, returned;
            for (const auto* edge : objRoutes_->getInputs(ret))
            {
                const ICFGNode* from = edge->getSrcNode()->getICFGNode();
                if (from == call)
                    bypass |= edge->getBases();
                else if (from != ret)
                    returned |= edge->getBases();
            }
            bool blocked = false;
            for (const FunObjVar* callee : capCallees(call))
            {
                if (callee->isDeclaration() || SVFUtil::isExtCall(callee))
                    blocked = true;
                else
                    for (const auto* edge : objRoutes_->getInputs(icfg->getFunEntryICFGNode(callee)))
                        if (edge->getSrcNode()->getICFGNode() == call)
                            mu |= edge->getBases();
                if (capAny())
                {
                    if (capWritesAll_.count(callee))
                        blocked = true;
                    else if (const auto w = capWrites_.find(callee); w != capWrites_.end())
                        returned |= w->second;
                }
            }
            if (capCallees(call).empty())
                blocked = true;
            NodeBS pure = blocked ? NodeBS() : bypass;
            pure.intersectWithComplement(mu);
            pure.intersectWithComplement(returned);
            NodeBS pulledBases;
            for (NodeID id : pulled)
                if (const auto* object = svfir->getObjVar(id))
                    if (!svfir->isNullOrBlkObj(id))
                        pulledBases.set(svfir->getBaseObject(id)->getId());
            const std::uint64_t hit = (pulledBases & pure).count();
            const double secs = std::chrono::duration<double>(std::chrono::steady_clock::now().time_since_epoch()).count() -
                                mergeProfileStart;
            auto& slot = pass[kind];
            slot.first += hit;
            slot.second += pulledBases.empty() ? 0.0 : secs * double(hit) / double(pulledBases.count());
        }
        Row& row = rows[kind];
        ++row.n;
        row.objects += pulled.count();
        row.edges += used;
        row.pairs += pairs;
        row.seconds += std::chrono::duration<double>(std::chrono::steady_clock::now().time_since_epoch()).count() -
                       mergeProfileStart;
        const std::size_t bucket = used <= 4 ? (used ? used - 1 : 0) : used <= 8 ? 4 : used <= 16 ? 5 : used <= 64 ? 6 : 7;
        ++edgeHist[bucket];
    }
    if (!pulled.empty())
        memoryDefinitionSupport_.insert_or_assign(node, std::move(pulled));
    // -ae-context-depth: the return site of a capped call (after the bypass routes, so a base in W that arrives
    // over a bypass is weakened too). Its definitions and support stay in this activation's frame.
    if (capped)
        capHavoc(SVFUtil::cast<RetICFGNode>(node), cappedBases);
    return true;
}

} // namespace SVF

void SVF::FullSparseAbstractInterpretation::ovlEnableTables()
{
    Base::ovlEnableTables();
    memoryDefinitionSupport_.enableOverlay();
}

void SVF::FullSparseAbstractInterpretation::actTake(const ICFGNode* node, ActTables& out)
{
    Base::actTake(node, out);
    const auto found = memoryDefinitionSupport_.find(node);
    if (found != memoryDefinitionSupport_.end())
    {
        out.support.emplace(std::move(found->second));
        memoryDefinitionSupport_.erase(node);
    }
}

void SVF::FullSparseAbstractInterpretation::actPeekSupport(const ICFGNode* node, ActTables& out) const
{
    const auto found = std::as_const(memoryDefinitionSupport_).find(node);
    if (found != memoryDefinitionSupport_.end())
        out.support.emplace(found->second);
}

void SVF::FullSparseAbstractInterpretation::actDropSupport(const ICFGNode* node)
{
    memoryDefinitionSupport_.erase(node);
}

void SVF::FullSparseAbstractInterpretation::actPut(const ICFGNode* node, ActTables& in)
{
    Base::actPut(node, in);
    if (in.support)
        memoryDefinitionSupport_.insert_or_assign(node, std::move(*in.support));
}

void SVF::FullSparseAbstractInterpretation::preDigestNode(const ICFGNode* node,
        std::vector<std::string>& lines) const
{
    Base::preDigestNode(node, lines);
    const auto found = std::as_const(memoryDefinitionSupport_).find(node);
    if (found == memoryDefinitionSupport_.end())
        return;
    std::vector<std::string> names;
    for (NodeID id : found->second)
        names.push_back(preObjectName(id));
    std::sort(names.begin(), names.end());
    std::string line = "M";
    for (const std::string& name : names)
        line += " " + name;
    lines.push_back(line);
}
