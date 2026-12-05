//===- FullSparseRelationalAbstractInterpretation.cpp -- Sparse packed Octagon
// SPDX-License-Identifier: AGPL-3.0-or-later
//
// T-107 N5. Pack-SSA definitions: a node defines the packs of its statement
// targets and of its store targets (Andersen points-to); an external call
// defines the packed memory cells and its result; a call that may reach a
// recursive function, and its return, define all packs (Top recursion
// summary). Intra edges define the packs of their branch condition and of the
// phis of their target block. Function entries and returns also carry every
// pack as an interface input (PackSSA formal-in/actual-out).
#include "AE/Svfexe/FullSparseRelationalAbstractInterpretation.h"
#include "AE/Svfexe/AEWTO.h"
#include "AE/Svfexe/DuetPacking.h"
#include "AE/Svfexe/PublishedPacking.h"
#include "AE/Svfexe/QueryLedger.h"
#include "AE/Svfexe/RelationalOptions.h"
#include "Graphs/ICFG.h"
#include "Graphs/PAG.h"
#include "Util/Options.h"
#include "Util/SVFUtil.h"
#include "WPA/Andersen.h"

#include <algorithm>
#include <chrono>
#include <cstdlib>
#include <functional>
#include <sstream>
#include <fstream>

namespace
{
/// Adds the lifetime of the object to a seconds counter.
struct Timer
{
    double& total;
    std::chrono::steady_clock::time_point start = std::chrono::steady_clock::now();
    explicit Timer(double& t) : total(t) {}
    ~Timer()
    {
        total += std::chrono::duration<double>(std::chrono::steady_clock::now() - start).count();
    }
};
}

using namespace SVF;

FullSparseRelationalAbstractInterpretation::FullSparseRelationalAbstractInterpretation() : rules_(adapter_) {}

void FullSparseRelationalAbstractInterpretation::computePacks()
{
    if (RelationalOptions::usesPublishedPacking())
    {
        rules_.setPackingSource(packingSource_);
        rules_.setPacks(makePublishedPacks(packingSource_, *icfg));
        return;
    }
    DuetPacking duet(*svfir, adapter_, *preAnalysis->getPointerAnalysis());
    auto packs = duet.pack(RelationalOptions::DuetPackWidth(), RelationalOptions::ClosurePacking());
    if (!RelationalOptions::Demand().empty() && !RelationalOptions::Integrated())
        packs = demandedPacks(std::move(packs));
    rules_.setPacks(std::move(packs));
    std::size_t coordinates = 0, largest = 0;
    for (const auto& pack : rules_.packs())
    {
        coordinates += pack.size();
        largest = std::max(largest, pack.size());
    }
    const auto& stats = duet.statistics();
    SVFUtil::outs() << "AE_RELATIONAL_PACKS packs=" << rules_.packs().size() << " coordinates=" << coordinates
                    << " largest=" << largest << " policy="
                    << (RelationalOptions::ClosurePacking() ? "closure" : "legacy-duet-capped")
                    << " width=" << (RelationalOptions::ClosurePacking() ? std::string("closure") :
                                     std::to_string(RelationalOptions::DuetPackWidth()))
                    << " events=" << stats.events << " eligible=" << stats.eligible
                    << " merges=" << stats.merges << " refused_by_width=" << stats.refusedByWidth << '\n';
    if (RelationalOptions::DumpPacks())
        for (std::size_t p = 0; p < rules_.packs().size(); ++p)
        {
            SVFUtil::outs() << "AE_RELATIONAL_PACK " << p << ':';
            for (Variable variable : rules_.packs()[p])
                SVFUtil::outs() << " v" << variable.id();
            SVFUtil::outs() << '\n';
        }
}

RelationPacking FullSparseRelationalAbstractInterpretation::demandedPacks(RelationPacking packs)
{
    // Box-May numeric queries of the Box run: (node, statement) pairs, from the
    // in-process Box pass (integrated) or from a Box ledger file.
    std::set<std::pair<NodeID, NodeID>> queries;
    std::size_t rows = 0;
    if (RelationalOptions::Integrated())
        for (const auto& [node, statement, kind] : QueryLedger::instance().alarmed())
        {
            ++rows;
            if (kind != "null-dereference")
            {
                queries.emplace(node, statement);
                demandedKeys_.emplace(node, statement, kind);
            }
        }
    std::ifstream in;
    if (!RelationalOptions::Integrated())
    {
        in.open(RelationalOptions::Demand());
        if (!in)
        {
            SVFUtil::errs() << "AE_RELATIONAL_DEMAND cannot read " << RelationalOptions::Demand() << '\n';
            std::exit(2);
        }
    }
    std::string line;
    if (in.is_open())
        std::getline(in, line);
    while (in.is_open() && std::getline(in, line))
    {
        std::istringstream fields(line);
        std::string node, statement, kind, outcome;
        if (!std::getline(fields, node, '\t') || !std::getline(fields, statement, '\t') ||
                !std::getline(fields, kind, '\t') || !std::getline(fields, outcome, '\t'))
            continue;
        ++rows;
        // Null dereferences are pointer facts; Octagon packs cannot decide them.
        if (outcome == "May" && kind != "null-dereference")
        {
            queries.emplace(std::stoul(node), std::stoul(statement));
            demandedKeys_.emplace(std::stoul(node), std::stoul(statement), kind);
        }
    }
    // Numeric values a query reads: its operands, and the GEP offsets (through
    // copies, phis and GEP chains) of the pointers it reads.
    std::set<const SVFVar*> values;
    std::vector<const SVFVar*> pointers;
    auto operand = [&](const SVFVar* v)
    {
        const auto* value = v ? SVFUtil::dyn_cast<ValVar>(v) : nullptr;
        if (!value)
            return;
        if (value->isPointer())
            pointers.push_back(value);
        else
            values.insert(value);
    };
    demandedQueries_ = queries;
    std::size_t unmatched = 0;
    for (const auto& [nodeId, statementId] : queries)
    {
        const ICFGNode* node = icfg->getICFGNode(nodeId);
        bool matched = false;
        for (const SVFStmt* stmt : node->getSVFStmts())
        {
            if (statementId != 0 && stmt->getEdgeID() != statementId)
                continue;
            matched = true;
            if (const auto* gep = SVFUtil::dyn_cast<GepStmt>(stmt))
            {
                operand(gep->getRHSVar());
                for (const auto& [offset, type] : gep->getOffsetVarAndGepTypePairVec())
                    operand(offset);
            }
            else if (const auto* load = SVFUtil::dyn_cast<LoadStmt>(stmt))
                operand(load->getRHSVar());
            else if (const auto* store = SVFUtil::dyn_cast<StoreStmt>(stmt))
            {
                operand(store->getLHSVar());
                operand(store->getRHSVar());
            }
            else if (const auto* binary = SVFUtil::dyn_cast<BinaryOPStmt>(stmt))
                for (const auto* v : binary->getOpndVars())
                    operand(v);
            else if (const auto* assign = SVFUtil::dyn_cast<AssignStmt>(stmt))
                operand(assign->getRHSVar());
        }
        if (const auto* call = SVFUtil::dyn_cast<CallICFGNode>(node))
        {
            matched = true;
            for (const auto* argument : call->getActualParms())
                operand(argument);
        }
        unmatched += !matched;
    }
    // SV-COMP assertions (-ae-reach-error-queries): an error call that the Box
    // pass reaches demands the branch conditions of its function.
    std::size_t errorCalls = 0;
    if (RelationalOptions::ReachErrorQueries() && RelationalOptions::Integrated())
    {
        std::set<const FunObjVar*> functions;
        for (auto it = icfg->begin(); it != icfg->end(); ++it)
            if (const auto* call = SVFUtil::dyn_cast<CallICFGNode>(it->second))
                if (const auto* callee = call->getCalledFunction())
                {
                    const std::string& name = callee->getName();
                    if ((name == "reach_error" || name == "__VERIFIER_error" || name == "__assert_fail") &&
                            hasAbsState(call) && !getAbstractState(call).isBottom())
                    {
                        ++errorCalls;
                        functions.insert(call->getFun());
                        demandedQueries_.emplace(call->getId(), 0);
                    }
                }
        for (auto it = icfg->begin(); it != icfg->end(); ++it)
            if (functions.count(it->second->getFun()))
                for (const SVFStmt* stmt : it->second->getSVFStmts())
                    if (const auto* branch = SVFUtil::dyn_cast<BranchStmt>(stmt))
                        if (branch->isConditional())
                            operand(branch->getCondition());
    }
    std::set<const SVFVar*> seen;
    while (!pointers.empty())
    {
        const SVFVar* pointer = pointers.back();
        pointers.pop_back();
        if (!seen.insert(pointer).second)
            continue;
        for (const auto* definition : pointer->getInEdges())
        {
            if (const auto* gep = SVFUtil::dyn_cast<GepStmt>(definition))
            {
                for (const auto& [offset, type] : gep->getOffsetVarAndGepTypePairVec())
                    operand(offset);
                operand(gep->getRHSVar());
            }
            else if (const auto* copy = SVFUtil::dyn_cast<CopyStmt>(definition))
                operand(copy->getRHSVar());
            else if (const auto* phi = SVFUtil::dyn_cast<PhiStmt>(definition))
                for (const auto* source : phi->getOpndVars())
                    operand(source);
            else if (const auto* address = SVFUtil::dyn_cast<AddrStmt>(definition))
                if (RelationalOptions::AllocSize())
                    for (const auto* size : address->getArrSize())
                        operand(size); // Size(o) coordinate (D-049 prototype)
        }
    }
    // A numeric operand that is a comparison result or a cast (svf_assert(x == y)
    // reads the comparison) demands the values compared or cast.
    std::set<Variable> demand;
    auto* pointerAnalysis = preAnalysis->getPointerAnalysis();
    std::vector<const SVFVar*> numeric(values.begin(), values.end());
    std::set<const SVFVar*> walked;
    while (!numeric.empty())
    {
        const SVFVar* v = numeric.back();
        numeric.pop_back();
        if (!walked.insert(v).second)
            continue;
        for (const auto* definition : v->getInEdges())
        {
            std::vector<const SVFVar*> sources;
            if (const auto* cmp = SVFUtil::dyn_cast<CmpStmt>(definition))
                for (const auto* source : cmp->getOpndVars())
                    sources.push_back(source);
            else if (const auto* copy = SVFUtil::dyn_cast<CopyStmt>(definition))
                sources.push_back(copy->getRHSVar());
            else if (RelationalOptions::usesPublishedPacking())
            {
                if (const auto* load = SVFUtil::dyn_cast<LoadStmt>(definition))
                {
                    const auto& targets = pointerAnalysis->getPts(load->getRHSVar()->getId());
                    if (targets.empty() || targets.test(PAG::BlackHole))
                    {
                        for (const auto& pack : packs)
                            for (Variable coordinate : pack)
                                if (!adapter_.value(coordinate))
                                    demand.insert(coordinate);
                    }
                    else
                        for (NodeID target : targets)
                            if (const auto* object = svfir->getObjVar(target))
                                demand.insert(adapter_.contentVariable(*object));
                }
                else if (const auto* expr = SVFUtil::dyn_cast<MultiOpndStmt>(definition))
                    sources.insert(sources.end(), expr->getOpndVars().begin(), expr->getOpndVars().end());
                else if (const auto* unary = SVFUtil::dyn_cast<UnaryOPStmt>(definition))
                    sources.push_back(unary->getOpVar());
                else if (const auto* ret = SVFUtil::dyn_cast<RetPE>(definition))
                    sources.push_back(ret->getRHSVar());
            }
            for (const SVFVar* source : sources)
            {
                const auto* value = source ? SVFUtil::dyn_cast<ValVar>(source) : nullptr;
                if (!value || value->isPointer())
                    continue;
                values.insert(value);
                numeric.push_back(value);
            }
        }
    }
    for (const SVFVar* v : values)
        if (const auto* value = SVFUtil::dyn_cast<ValVar>(v))
            if (adapter_.contains(*value))
                demand.insert(adapter_.variable(*value));
    RelationPacking kept;
    for (auto& pack : packs)
        if (std::any_of(pack.begin(), pack.end(), [&](Variable v)
    {
        return demand.count(v) > 0;
        }))
        kept.push_back(std::move(pack));
    // Box split (C-009 singleton split, -ae-closure-box-split): a top-level value
    // that the Box pass proves constant, or never reaches, leaves its pack; Box
    // keeps it exactly, so no relation through it is lost.
    std::size_t split = 0, largestBefore = 0, largestAfter = 0, keptBefore = kept.size();
    if (RelationalOptions::BoxSplit() && RelationalOptions::Integrated())
    {
        RelationPacking narrowed;
        for (auto& pack : kept)
        {
            largestBefore = std::max(largestBefore, pack.size());
            std::vector<Variable> members;
            for (Variable v : pack)
            {
                const ValVar* value = adapter_.value(v);
                if (value && !value->isPointer())
                {
                    const SVF::Interval box = Base::getInterval(value, value->getICFGNode());
                    if (box.isBottom() || box.isSingleton())
                    {
                        ++split;
                        continue;
                    }
                }
                members.push_back(v);
            }
            if (members.size() >= 2)
            {
                largestAfter = std::max(largestAfter, members.size());
                narrowed.push_back(std::move(members));
            }
        }
        kept = std::move(narrowed);
        SVFUtil::outs() << "AE_RELATIONAL_BOX_SPLIT removed=" << split << " packs_before=" << keptBefore
                        << " packs_after=" << kept.size() << " largest_before=" << largestBefore
                        << " largest_after=" << largestAfter << '\n';
    }
    SVFUtil::outs() << "AE_RELATIONAL_DEMAND rows=" << rows << " may_queries=" << queries.size()
                    << " unmatched=" << unmatched << " error_calls=" << errorCalls << " values=" << values.size() << " demand=" << demand.size()
                    << " packs_before=" << packs.size() << " packs_kept=" << kept.size() << '\n';
    return kept;
}

void FullSparseRelationalAbstractInterpretation::resetPackState()
{
    values_.clear();
    contentObjects_.clear();
    interface_.clear();
    modifiedAtReturn_.clear();
    recursiveReturns_.clear();
    externalWrites_.clear();
    componentPackInputs_.clear();
    componentReads_.clear();
    componentDefines_.clear();
    snapshots_.clear();
    current_ = nullptr;
    definedNodes_ = 0;
    ssa_.reset();
}

void FullSparseRelationalAbstractInterpretation::buildPackSSA()
{
    PackSSA::PackSet all;
    for (std::size_t p = 0; p < rules_.packs().size(); ++p)
        all.insert(p);
    auto* pointsTo = preAnalysis->getPointerAnalysis();
    for (const auto& [location, variable] : adapter_.memoryLayout().cells())
        contentObjects_[variable] = &adapter_.object(location);
    PackSSA::NodeDefinitions writes;
    PackSSA::EdgeDefinitions edgeWrites;
    // A call may get the Top recursion summary (handleLoopOrRecursion) when a
    // possible callee is recursive; calls inside recursive functions likewise.
    auto mayReachRecursion = [&](const CallICFGNode* call)
    {
        if (isRecursiveFun(call->getCaller()))
            return true;
        if (const FunObjVar* callee = call->getCalledFunction())
            return isRecursiveFun(callee);
        if (callGraph->hasIndCSCallees(call))
            for (const FunObjVar* callee : callGraph->getIndCSCallees(call))
                if (isRecursiveFun(callee))
                    return true;
        return false;
    };
    std::set<const ICFGNode*>& recursiveReturns = recursiveReturns_;
    std::map<const FunObjVar*, PackSSA::PackSet> loaded;
    for (auto it = icfg->begin(); it != icfg->end(); ++it)
        if (const auto* call = SVFUtil::dyn_cast<CallICFGNode>(it->second))
            if (mayReachRecursion(call))
                recursiveReturns.insert(call->getRetICFGNode());
    for (auto it = icfg->begin(); it != icfg->end(); ++it)
    {
        const ICFGNode* node = it->second;
        PackSSA::PackSet defs;
        if (const auto* call = SVFUtil::dyn_cast<CallICFGNode>(node))
        {
            // Calls that may reach recursion get their Top-summary writes
            // below, once the packs their callees modify are known.
            if (isExtCall(call))
            {
                // handleExtCall: the external model (AbsExtAPI) writes only
                // through pointer arguments, so the packed cells of objects an
                // argument may point to, and the result.
                std::set<NodeID> bases;
                for (const ValVar* argument : call->getActualParms())
                    for (NodeID id : pointsTo->getPts(argument->getId()))
                        bases.insert(svfir->getBaseObjVarID(id));
                for (const auto& [variable, packs] : rules_.owners())
                    if (!adapter_.value(variable))
                    {
                        const auto object = contentObjects_.find(variable);
                        if (object == contentObjects_.end() || bases.count(svfir->getBaseObjVarID(object->second->getId())))
                            for (const auto pack : packs)
                            {
                                defs.insert(pack);
                                externalWrites_[call][pack].push_back(variable);
                            }
                    }
                if (const auto* ret = call->getRetICFGNode())
                    for (const auto pack : rules_.packsOf(ret->getActualRet()))
                        defs.insert(pack);
            }
        }
        for (const SVFStmt* stmt : node->getSVFStmts())
        {
            if (SVFUtil::isa<BranchStmt>(stmt) || SVFUtil::isa<PhiStmt>(stmt))
                continue;
            if (const auto* load = SVFUtil::dyn_cast<LoadStmt>(stmt))
                for (NodeID id : pointsTo->getPts(load->getRHSVar()->getId()))
                    if (const auto* object = SVFUtil::dyn_cast<ObjVar>(svfir->getGNode(id)))
                        for (const auto pack : rules_.packsOf(adapter_.contentVariable(*object)))
                            loaded[node->getFun()].insert(pack);
            if (const auto* store = SVFUtil::dyn_cast<StoreStmt>(stmt))
            {
                const auto& targets = pointsTo->getPts(store->getLHSVar()->getId());
                if (targets.empty() || targets.test(PAG::BlackHole))
                {
                    // An unknown target may be any packed memory cell.
                    for (const auto& [variable, packs] : rules_.owners())
                        if (!adapter_.value(variable))
                            defs.insert(packs.begin(), packs.end());
                    continue;
                }
                for (NodeID id : targets)
                    if (const auto* object = SVFUtil::dyn_cast<ObjVar>(svfir->getGNode(id)))
                        for (const auto pack : rules_.packsOf(adapter_.contentVariable(*object)))
                            defs.insert(pack);
                continue;
            }
            const SVFVar* target = nullptr;
            if (const auto* assign = SVFUtil::dyn_cast<AssignStmt>(stmt))
                target = assign->getLHSVar();
            else if (const auto* multi = SVFUtil::dyn_cast<MultiOpndStmt>(stmt))
                target = multi->getRes();
            else if (const auto* unary = SVFUtil::dyn_cast<UnaryOPStmt>(stmt))
                target = unary->getRes();
            for (const auto pack : rules_.packsOf(target))
                defs.insert(pack);
        }
        for (const auto& [pack, constraint] : rules_.nodeAssumptions(node))
            defs.insert(pack);
        definedNodes_ += !defs.empty();
        writes[node] = std::move(defs);
        for (const ICFGEdge* incoming : node->getInEdges())
            if (const auto* edge = SVFUtil::dyn_cast<IntraCFGEdge>(incoming))
            {
                PackSSA::PackSet edgeDefs;
                for (const auto& [pack, constraint] : rules_.branch(edge))
                    edgeDefs.insert(pack);
                const auto phis = rules_.edgePhis(edge, node);
                for (const auto& [p, assignments] : phis.relational)
                    edgeDefs.insert(p);
                for (const auto& [pack, assignments] : phis.unary)
                    edgeDefs.insert(pack);
                edgeWrites[edge] = std::move(edgeDefs);
            }
    }
    // Packs each function may modify, including through its callees.
    std::map<const FunObjVar*, PackSSA::PackSet> modified;
    std::map<const FunObjVar*, std::vector<const CallICFGNode*>> calls;
    for (const auto& [node, defs] : writes)
        if (node->getFun())
        {
            modified[node->getFun()].insert(defs.begin(), defs.end());
            if (const auto* call = SVFUtil::dyn_cast<CallICFGNode>(node))
                calls[node->getFun()].push_back(call);
        }
    auto callees = [&](const CallICFGNode* call)
    {
        std::vector<const FunObjVar*> result;
        if (const FunObjVar* callee = call->getCalledFunction())
            result.push_back(callee);
        else if (callGraph->hasIndCSCallees(call))
            for (const FunObjVar* callee : callGraph->getIndCSCallees(call))
                result.push_back(callee);
        return result;
    };
    for (bool changed = true; changed;)
    {
        changed = false;
        for (auto& [fun, callList] : calls)
            for (const CallICFGNode* call : callList)
                for (const FunObjVar* callee : callees(call))
                {
                    const auto it = modified.find(callee);
                    if (it == modified.end() || callee == fun)
                        continue;
                    auto& mine = modified[fun];
                    const std::size_t before = mine.size();
                    mine.insert(it->second.begin(), it->second.end());
                    changed |= mine.size() != before;
                }
    }
    for (auto it = icfg->begin(); it != icfg->end(); ++it)
        if (const auto* call = SVFUtil::dyn_cast<CallICFGNode>(it->second))
        {
            auto& mod = modifiedAtReturn_[call->getRetICFGNode()];
            for (const FunObjVar* callee : callees(call))
            {
                const auto found = modified.find(callee);
                if (found != modified.end())
                    mod.insert(found->second.begin(), found->second.end());
            }
            if (recursiveReturns.count(call->getRetICFGNode()))
            {
                // Top summary (skipRecursionWithTop): the callees' writes and the result.
                PackSSA::PackSet top = mod;
                for (const auto pack : rules_.packsOf(call->getRetICFGNode()->getActualRet()))
                    top.insert(pack);
                writes[call].insert(top.begin(), top.end());
                writes[call->getRetICFGNode()].insert(top.begin(), top.end());
            }
        }
    // Scope of a function: packs it writes or loads, packs of its own values,
    // and the scopes of its callees.
    PackSSA::Scopes scopes;
    for (const auto& [node, defs] : writes)
        if (node->getFun())
            scopes[node->getFun()].insert(defs.begin(), defs.end());
    for (const auto& [edge, defs] : edgeWrites)
        if (edge->getSrcNode()->getFun())
            scopes[edge->getSrcNode()->getFun()].insert(defs.begin(), defs.end());
    for (const auto& [fun, packs] : loaded)
        if (fun)
            scopes[fun].insert(packs.begin(), packs.end());
    for (const auto& [variable, packs] : rules_.owners())
        if (const ValVar* v = adapter_.value(variable))
            if (const FunObjVar* fun = v->getFunction())
                scopes[fun].insert(packs.begin(), packs.end());
    for (bool changed = true; changed;)
    {
        changed = false;
        for (auto& [fun, callList] : calls)
            for (const CallICFGNode* call : callList)
                for (const FunObjVar* callee : callees(call))
                {
                    const auto it = scopes.find(callee);
                    if (it == scopes.end() || callee == fun)
                        continue;
                    auto& mine = scopes[fun];
                    const std::size_t before = mine.size();
                    mine.insert(it->second.begin(), it->second.end());
                    changed |= mine.size() != before;
                }
    }
    PackSSA::NodeDefinitions returnInputs(modifiedAtReturn_.begin(), modifiedAtReturn_.end());
    ssa_ = std::make_unique<PackSSA>(*icfg, all, writes, edgeWrites, scopes, returnInputs);
    for (const auto& connection : ssa_->connections())
        interface_[connection.target].emplace_back(connection.source, connection.edge->getSrcNode());
    std::size_t scoped = 0;
    for (const auto& [fun, packs] : scopes)
        scoped += packs.size();
    SVFUtil::outs() << "AE_RELATIONAL_SCOPE functions=" << scopes.size() << " scoped_packs=" << scoped
                    << " packs=" << all.size() << '\n';
    SVFUtil::outs() << "AE_RELATIONAL_PACKSSA versions=" << ssa_->versions().size()
                    << " defining_nodes=" << definedNodes_ << '\n';
}

void FullSparseRelationalAbstractInterpretation::runOnModule()
{
    const auto start = std::chrono::steady_clock::now();
    if (RelationalOptions::Integrated())
    {
        QueryLedger::enableInMemory();
        // Integrated on-demand analysis in one process: pass 1 is the Box
        // analysis (no packs); its May queries select the packs; pass 2 runs on
        // top of the pass-1 fixpoint and re-executes only components whose Box
        // input changed or that read or define a selected pack.
        RelationPacking full;
        {
            Timer t(tSetup_);
            computePacks();
            full = rules_.packs();
            rules_.setPacks({});
            buildPackSSA();
        }
        Base::runOnModule();
        const double pass1 = std::chrono::duration<double>(std::chrono::steady_clock::now() - start).count();
        {
            Timer t(tSetup_);
            rules_.setPacks(demandedPacks(std::move(full)));
            resetPackState();
            buildPackSSA();
        }
        // Functions holding a demanded query, and their transitive callers,
        // re-run in every context in pass 2, so each demanded query is seen
        // again in all its contexts before its pass-1 outcome may be replaced.
        std::vector<const FunObjVar*> pending;
        for (const auto& [nodeId, statementId] : demandedQueries_)
            if (const FunObjVar* fun = icfg->getICFGNode(nodeId)->getFun())
                pending.push_back(fun);
        while (!pending.empty())
        {
            const FunObjVar* fun = pending.back();
            pending.pop_back();
            if (!forcedFunctions_.insert(fun).second)
                continue;
            if (const ICFGNode* entry = icfg->getFunEntryICFGNode(fun))
                for (const ICFGEdge* edge : entry->getInEdges())
                    if (const FunObjVar* caller = edge->getSrcNode()->getFun())
                        pending.push_back(caller);
        }
        QueryLedger::instance().beginPass(demandedKeys_);
        // Forced functions restart from bottom, as in the eager run: a cycle
        // whose head already holds the pass-1 fixpoint would otherwise count
        // as converged before the packs (and the Box values they reduce) grow.
        std::size_t forgotten = 0;
        for (const auto& [id, node] : *icfg)
        {
            if (!node->getFun() || !forcedFunctions_.count(node->getFun()))
                continue;
            const auto trace = abstractTrace_.find(node);
            if (trace != abstractTrace_.end())
            {
                // Clears the memory-definition support and defined values too.
                Base::installComponentInput(node, ComponentInput{trace->second, {}, {}, false});
                abstractTrace_.erase(node);
                ++forgotten;
            }
            definedValues_.erase(node);
            preIterationInputs_.erase(node);
        }
        SVFUtil::outs() << "AE_RELATIONAL_INTEGRATED forced_functions=" << forcedFunctions_.size()
                        << " forgotten_nodes=" << forgotten << '\n';
        integratedPass2_ = true;
        Base::runOnModule();
        SVFUtil::outs() << "AE_RELATIONAL_INTEGRATED pass1_s=" << pass1 << '\n';
    }
    else
    {
        {
            Timer t(tSetup_);
            computePacks();
            buildPackSSA();
        }
        Base::runOnModule();
    }
    const double total = std::chrono::duration<double>(std::chrono::steady_clock::now() - start).count();
    if (RelationalOptions::PostCheck())
        postCheck();
    SVFUtil::outs() << "AE_RELATIONAL_TIME setup_s=" << tSetup_ << " run_s=" << total << " merge_s=" << tMerge_
                    << " statement_s=" << tStatement_ << " read_s=" << tRead_ << " cycle_s=" << tCycle_
                    << " nondecreasing_narrow=" << nonDecreasingNarrow_ << '\n';
    std::size_t coordinates = 0;
    for (const auto& [version, pack] : values_)
    {
        (void)version;
        coordinates += pack.supportVariables().size();
    }
    SVFUtil::outs() << "AE_RELATIONAL_TRANSFERS relational=" << relational_ << " interval=" << interval_
                    << " assumptions=" << assumptions_ << '\n';
    SVFUtil::outs() << "AE_RELATIONAL_STORAGE versions_with_value=" << values_.size()
                    << " coordinates=" << coordinates << '\n';
}

const OctagonDomain* FullSparseRelationalAbstractInterpretation::value(PackSSA::VersionID version) const
{
    const auto it = values_.find(version);
    return it == values_.end() ? nullptr : &it->second;
}

const OctagonDomain* FullSparseRelationalAbstractInterpretation::readPack(const ICFGNode* node,
        std::size_t pack) const
{
    if (node == current_)
    {
        const auto& out = ssa_->outputDefinitions(node);
        const auto it = out.find(pack);
        if (it != out.end())
            if (const auto* v = value(it->second))
                return v;
    }
    const auto& before = ssa_->before(node);
    const auto it = before.find(pack);
    return it == before.end() ? nullptr : value(it->second);
}

void FullSparseRelationalAbstractInterpretation::beginVisit(const ICFGNode* node)
{
    current_ = node;
    // Output versions start as the reaching (or merged) value of the pack.
    const auto& before = ssa_->before(node);
    for (const auto& [pack, version] : ssa_->outputDefinitions(node))
    {
        const auto it = before.find(pack);
        const OctagonDomain* source = it == before.end() ? nullptr : value(it->second);
        values_.insert_or_assign(version, source ? *source : OctagonDomain::top());
    }
}

OctagonDomain* FullSparseRelationalAbstractInterpretation::writePack(const ICFGNode* node, std::size_t pack)
{
    if (node != current_)
        beginVisit(node);
    const auto& out = ssa_->outputDefinitions(node);
    const auto it = out.find(pack);
    if (it == out.end())
        return nullptr;
    return &values_.at(it->second);
}

SVF::Interval FullSparseRelationalAbstractInterpretation::nativeValue(Variable variable, const ICFGNode* node)
{
    if (const ValVar* v = adapter_.value(variable))
    {
        if (Base::numericalValueMayBeUninitialized(v, node))
            return Interval::top();
        return Base::getInterval(v, node);
    }
    const auto it = contentObjects_.find(variable);
    return it == contentObjects_.end() ? Interval::top() : Base::getInterval(it->second, node);
}

void FullSparseRelationalAbstractInterpretation::seed(OctagonDomain& pack, Variable variable, const ICFGNode* node)
{
    const Interval value = nativeValue(variable, node);
    if (value.isBottom() || value.isTop())
        pack.forget(variable);
    else
        pack.assignInterval(variable, value);
    ++interval_;
}

SVF::Interval FullSparseRelationalAbstractInterpretation::reduced(Variable variable, SVF::Interval native,
        const ICFGNode* node) const
{
    if (native.isBottom() || !ssa_)
        return native;
    for (const auto packIndex : rules_.packsOf(variable))
        if (const OctagonDomain* pack = readPack(node, packIndex))
            native.meetWith(pack->bound(variable));
    return native;
}

SVF::Interval FullSparseRelationalAbstractInterpretation::getInterval(const ValVar* var, const ICFGNode* node)
{
    const SVF::Interval native = Base::getInterval(var, node);
    Timer timer(tRead_);
    if (!var || var->isPointer() || !adapter_.contains(*var))
        return native;
    return reduced(adapter_.variable(*var), native, node);
}

SVF::Interval FullSparseRelationalAbstractInterpretation::getInterval(const ObjVar* var, const ICFGNode* node)
{
    const SVF::Interval native = Base::getInterval(var, node);
    if (!var || var->isPointer())
        return native;
    return reduced(adapter_.contentVariable(*var), native, node);
}

bool FullSparseRelationalAbstractInterpretation::mergeStatesFromPredecessors(const ICFGNode* node)
{
    if (!Base::mergeStatesFromPredecessors(node))
        return false;
    mergePacks(node);
    return true;
}

std::vector<PackSSA::VersionID> FullSparseRelationalAbstractInterpretation::mergeVersions(const ICFGNode* node) const
{
    std::vector<PackSSA::VersionID> versions;
    for (const ICFGEdge* incoming : node->getInEdges())
        if (const auto* edge = SVFUtil::dyn_cast<IntraCFGEdge>(incoming))
            for (const auto& [pack, version] : ssa_->edgeDefinitions(edge))
                versions.push_back(version);
    for (const auto& [pack, version] : ssa_->inputDefinitions(node))
        versions.push_back(version);
    for (const auto& [pack, version] : ssa_->outputDefinitions(node))
        versions.push_back(version);
    return versions;
}

std::optional<AbstractInterpretation::ComponentInput>
FullSparseRelationalAbstractInterpretation::probeComponentInput(const ICFGNode* node)
{
    // The native probe merges (through mergeStatesFromPredecessors) and then
    // restores its own state; restore the pack versions the merge wrote too.
    Values saved;
    std::vector<PackSSA::VersionID> absent;
    const auto touched = mergeVersions(node);
    for (const auto version : touched)
    {
        const auto it = values_.find(version);
        if (it == values_.end())
            absent.push_back(version);
        else
            saved.emplace(version, it->second);
    }
    const ICFGNode* current = current_;
    auto input = Base::probeComponentInput(node);
    // The memoization key: the head's merged edge and input versions, and
    // every version the component reads from outside it.
    std::vector<PackSSA::VersionID> keys;
    Values packs;
    if (input)
    {
        for (const ICFGEdge* incoming : node->getInEdges())
            if (const auto* edge = SVFUtil::dyn_cast<IntraCFGEdge>(incoming))
                for (const auto& [pack, version] : ssa_->edgeDefinitions(edge))
                    keys.push_back(version);
        for (const auto& [pack, version] : ssa_->inputDefinitions(node))
            keys.push_back(version);
        const auto& reads = componentReads(node);
        keys.insert(keys.end(), reads.begin(), reads.end());
        for (const auto version : keys)
        {
            const auto it = values_.find(version);
            if (it != values_.end())
                packs.emplace(version, it->second);
        }
    }
    for (const auto version : absent)
        values_.erase(version);
    for (auto& [version, value] : saved)
        values_.insert_or_assign(version, std::move(value));
    current_ = current;
    if (!input)
        return input;
    // Covered only if every pack input is below the last executed visit's
    // (missingness unchanged); otherwise run the component.
    const auto previous = componentPackInputs_.find(node);
    bool covered = previous != componentPackInputs_.end();
    // Integrated pass 2: a component that reads and defines no pack keeps the
    // native (Box) decision against its pass-1 input.
    // The same holds whenever there are no packs at all (the integrated Box pass).
    if (!covered && (integratedPass2_ || rules_.packs().empty()) && keys.empty() && !componentDefines(node) &&
            !(integratedPass2_ && forcedFunctions_.count(node->getFun())))
        return input;
    if (covered)
        for (const auto version : keys)
        {
            const auto now = packs.find(version);
            const auto old = previous->second.find(version);
            // A missing value is read as Top by statements but skipped (as not
            // yet computed) by phis, so missingness must not change.
            if (old == previous->second.end())
            {
                if (now != packs.end())
                {
                    covered = false;
                    break;
                }
                continue;
            }
            if (now == packs.end() || now->second.isSubsetOf(old->second) != CheckResult::True)
            {
                covered = false;
                break;
            }
        }
    // Forced functions restart from bottom in pass 2 (their pass-1 states and
    // memoization inputs are forgotten), so ordinary memoization applies to
    // them as in the eager run.
    if (covered)
        return input;
    componentPackInputs_[node] = std::move(packs);
    return std::nullopt;
}

bool FullSparseRelationalAbstractInterpretation::componentDefines(const ICFGNode* head)
{
    componentReads(head);
    const auto it = componentDefines_.find(head);
    return it == componentDefines_.end() || it->second;
}

const std::vector<PackSSA::VersionID>& FullSparseRelationalAbstractInterpretation::componentReads(const ICFGNode* head)
{
    const auto found = componentReads_.find(head);
    if (found != componentReads_.end())
        return found->second;
    const auto& versions = ssa_->versions();
    auto readsOf = [&](const std::set<const ICFGNode*>& nodes)
    {
        auto inside = [&](PackSSA::VersionID v)
        {
            const auto& d = versions.at(v);
            const ICFGNode* at = d.edge ? d.edge->getDstNode() : d.node;
            return at && nodes.count(at);
        };
        std::set<PackSSA::VersionID> reads;
        auto add = [&](PackSSA::VersionID v)
        {
            if (v != PackSSA::InvalidVersion && !inside(v))
                reads.insert(v);
        };
        for (const ICFGNode* n : nodes)
        {
            for (const auto& [pack, v] : ssa_->before(n))
                add(v);
            for (const ICFGEdge* incoming : n->getInEdges())
                if (const auto* edge = SVFUtil::dyn_cast<IntraCFGEdge>(incoming))
                {
                    const auto& after = ssa_->after(edge->getSrcNode());
                    for (const auto& [pack, v] : ssa_->edgeDefinitions(edge))
                    {
                        (void)v;
                        const auto it = after.find(pack);
                        if (it != after.end())
                            add(it->second);
                    }
                }
            for (const auto& [pack, v] : ssa_->inputDefinitions(n))
            {
                for (const auto& operand : versions.at(v).operands)
                    add(operand.version);
                const auto sources = interface_.find(v);
                if (sources != interface_.end())
                    for (const auto& [source, from] : sources->second)
                        add(source);
                if (const auto* ret = SVFUtil::dyn_cast<RetICFGNode>(n))
                {
                    const auto& after = ssa_->after(ret->getCallICFGNode());
                    const auto it = after.find(pack);
                    if (it != after.end())
                        add(it->second);
                }
                if (SVFUtil::isa<FunEntryICFGNode>(n))
                {
                    const auto& global = ssa_->after(icfg->getGlobalICFGNode());
                    const auto it = global.find(pack);
                    if (it != global.end())
                        add(it->second);
                }
            }
        }
        return std::vector<PackSSA::VersionID>(reads.begin(), reads.end());
    };
    const auto wto = preAnalysis->getFuncToWTO().find(head->getFun());
    if (wto != preAnalysis->getFuncToWTO().end())
    {
        std::function<void(const ICFGWTOComp*)> visit = [&](const ICFGWTOComp* comp)
        {
            std::set<const ICFGNode*> nodes;
            std::vector<const ICFGWTOComp*> pending{comp};
            while (!pending.empty())
            {
                const ICFGWTOComp* next = pending.back();
                pending.pop_back();
                if (const auto* single = SVFUtil::dyn_cast<ICFGSingletonWTO>(next))
                    nodes.insert(single->getICFGNode());
                else
                {
                    const auto* cycle = SVFUtil::cast<ICFGCycleWTO>(next);
                    nodes.insert(cycle->head()->getICFGNode());
                    for (const auto* child : cycle->getWTOComponents())
                        pending.push_back(child);
                }
            }
            const auto* single = SVFUtil::dyn_cast<ICFGSingletonWTO>(comp);
            const ICFGNode* h = single ? single->getICFGNode() : SVFUtil::cast<ICFGCycleWTO>(comp)->head()->getICFGNode();
            componentReads_[h] = readsOf(nodes);
            bool defines = false;
            for (const ICFGNode* n : nodes)
            {
                defines |= !ssa_->outputDefinitions(n).empty() || !ssa_->inputDefinitions(n).empty();
                for (const ICFGEdge* incoming : n->getInEdges())
                    if (const auto* edge = SVFUtil::dyn_cast<IntraCFGEdge>(incoming))
                        defines |= !ssa_->edgeDefinitions(edge).empty();
            }
            componentDefines_[h] = defines;
            if (!single)
                for (const auto* child : SVFUtil::cast<ICFGCycleWTO>(comp)->getWTOComponents())
                    visit(child);
        };
        for (const auto* comp : wto->second->getWTOComponents())
            visit(comp);
    }
    return componentReads_[head];
}

void FullSparseRelationalAbstractInterpretation::installComponentInput(const ICFGNode* node, ComponentInput input)
{
    Base::installComponentInput(node, std::move(input));
    mergePacks(node);
}

void FullSparseRelationalAbstractInterpretation::mergePacks(const ICFGNode* node)
{
    Timer timer(tMerge_);
    // Edge versions: branch assumption, then the block's phi assignments.
    for (const ICFGEdge* incoming : node->getInEdges())
    {
        const auto* edge = SVFUtil::dyn_cast<IntraCFGEdge>(incoming);
        if (!edge || !hasAbsState(edge->getSrcNode()))
            continue;
        const auto& defined = ssa_->edgeDefinitions(edge);
        if (defined.empty())
            continue;
        const auto& after = ssa_->after(edge->getSrcNode());
        const auto assumptions = rules_.branch(edge);
        const auto phis = rules_.edgePhis(edge, node);
        for (const auto& [pack, version] : defined)
        {
            const auto source = after.find(pack);
            const OctagonDomain* from = source == after.end() ? nullptr : value(source->second);
            OctagonDomain result = from ? *from : OctagonDomain::top();
            const auto constraints = assumptions.equal_range(pack);
            for (auto it = constraints.first; it != constraints.second; ++it)
            {
                result.assume(it->second);
                ++assumptions_;
            }
            const auto relational = phis.relational.find(pack);
            if (relational != phis.relational.end())
            {
                result.assignParallel(relational->second);
                relational_ += relational->second.size();
            }
            const auto unary = phis.unary.find(pack);
            if (unary != phis.unary.end())
                for (const auto& [variable, operandValue] : unary->second)
                {
                    const auto* op = SVFUtil::dyn_cast<ValVar>(operandValue);
                    const Interval v = op && !op->isPointer() ? Base::getInterval(op, edge->getSrcNode())
                                       : Interval::top();
                    if (v.isBottom() || v.isTop())
                        result.forget(variable);
                    else
                        result.assignInterval(variable, v);
                    ++interval_;
                }
            if (std::getenv("AE_RELATIONAL_CYCLE_DEBUG"))
                SVFUtil::errs() << "AE_EDGE " << edge->getSrcNode()->getId() << "->" << node->getId() << " pack=" << pack
                                << " v" << version << " src_v=" << (source == after.end() ? -1 : (long)source->second)
                                << " from=" << (from ? from->toString() : "null")
                                << " rel=" << (relational != phis.relational.end() ? relational->second.size() : 0)
                                << " result=" << result.toString() << '\n';
            values_.insert_or_assign(version, std::move(result));
        }
    }
    // Input versions: phis join their feasible operands; call interfaces take
    // their values from call sites, callee exits or the call node.
    const auto& versions = ssa_->versions();
    for (const auto& [pack, version] : ssa_->inputDefinitions(node))
    {
        std::optional<OctagonDomain> joined;
        const auto kind = versions.at(version).kind;
        if (kind == PackSSA::Kind::FormalIn || kind == PackSSA::Kind::ActualOut)
            joined = interfaceValue(node, pack, version);
        else
            for (const auto& operand : versions.at(version).operands)
            {
                if (operand.predecessor && !hasAbsState(operand.predecessor))
                    continue;
                const OctagonDomain* v = value(operand.version);
                if (!v || v->isBottom())
                    continue;
                joined = joined ? joined->join(*v) : *v;
            }
        if (std::getenv("AE_RELATIONAL_CYCLE_DEBUG"))
        {
            SVFUtil::errs() << "AE_INPUT node=" << node->getId() << " pack=" << pack << " v" << version << " kind=" << static_cast<int>(kind) << " ops=";
            for (const auto& operand : versions.at(version).operands)
                SVFUtil::errs() << operand.version << "(pred=" << (operand.predecessor ? (long)operand.predecessor->getId() : -1)
                                << ",abs=" << (operand.predecessor ? hasAbsState(operand.predecessor) : 1)
                                << ",val=" << (value(operand.version) ? 1 : 0) << ") ";
            SVFUtil::errs() << " joined=" << (joined ? joined->toString() : "none") << '\n';
        }
        if (joined)
            values_.insert_or_assign(version, std::move(*joined));
        else
            values_.erase(version);
    }
    beginVisit(node);
}

void FullSparseRelationalAbstractInterpretation::postCheck()
{
    // Re-execute each analysed node once from the stored versions, with the
    // detectors detached, and require every recomputed version (edge, input
    // and output definitions of the node) to be below the stored one. Stored
    // values are restored after each node, so every check reads fixpoint inputs.
    auto detached = std::move(detectors);
    detectors.clear();
    const Values stored = values_;
    // The native engine analyses a callee once per call site and keeps the
    // last visit's values, so only functions with one context (at most one
    // call site, not recursive) have stored values that a joined re-execution
    // can be compared with; the others are counted as multi-context.
    std::size_t nodes = 0, checked = 0, failed = 0, multiContext = 0;
    for (auto it = icfg->begin(); it != icfg->end(); ++it)
    {
        const ICFGNode* node = it->second;
        if (!hasAbsState(node))
            continue;
        auto multi = [&](const FunObjVar* fun)
        {
            const ICFGNode* entry = fun ? icfg->getFunEntryICFGNode(fun) : nullptr;
            return fun && (isRecursiveFun(fun) || (entry && entry->getInEdges().size() > 1));
        };
        bool skip = multi(node->getFun());
        // A return reads its callees' exits, which hold their last visit.
        if (const auto* ret = SVFUtil::dyn_cast<RetICFGNode>(node))
            for (const ICFGEdge* edge : ret->getInEdges())
                if (SVFUtil::isa<RetCFGEdge>(edge))
                    skip |= multi(edge->getSrcNode()->getFun());
        if (skip)
        {
            ++multiContext;
            continue;
        }
        current_ = nullptr;
        if (!mergeStatesFromPredecessors(node))
            continue;
        ++nodes;
        for (const SVFStmt* stmt : node->getSVFStmts())
            handleSVFStatement(stmt);
        if (const auto* call = SVFUtil::dyn_cast<CallICFGNode>(node))
            if (isExtCall(call))
                handleExtCall(call);
        std::vector<PackSSA::VersionID> touched;
        for (const auto& [pack, version] : ssa_->outputDefinitions(node))
            touched.push_back(version);
        for (const auto& [pack, version] : ssa_->inputDefinitions(node))
            touched.push_back(version);
        for (const ICFGEdge* incoming : node->getInEdges())
            if (const auto* edge = SVFUtil::dyn_cast<IntraCFGEdge>(incoming))
                for (const auto& [pack, version] : ssa_->edgeDefinitions(edge))
                    touched.push_back(version);
        for (const PackSSA::VersionID version : touched)
        {
            ++checked;
            const auto now = values_.find(version);
            const auto old = stored.find(version);
            // A missing value is Top.
            const bool below = old == stored.end() ? true
                               : now == values_.end() ? old->second.isTop()
                               : now->second.isSubsetOf(old->second) == CheckResult::True;
            if (!below && failed++ < 20)
            {
                const auto& v = ssa_->versions().at(version);
                std::size_t callers = 0;
                if (const FunObjVar* fun = node->getFun())
                    if (const ICFGNode* entry = icfg->getFunEntryICFGNode(fun))
                        callers = entry->getInEdges().size();
                SVFUtil::errs() << "AE_RELATIONAL_POST_FAIL node=" << node->getId() << " kind=" << node->getNodeKind()
                                << " fun=" << (node->getFun() ? node->getFun()->getName() : "-") << " callers=" << callers
                                << " version=" << version << " vkind=" << static_cast<int>(v.kind)
                                << " pack=" << v.pack << " stored=" << (old == stored.end() ? "top" : old->second.toString())
                                << " now=" << (now == values_.end() ? "top" : now->second.toString()) << '\n';
                if (std::getenv("AE_RELATIONAL_POST_DEBUG"))
                {
                    SVFUtil::errs() << "  DEBUG node " << node->toString() << '\n';
                    const auto& before = ssa_->before(node);
                    const auto b = before.find(v.pack);
                    if (b != before.end())
                    {
                        const auto sv = stored.find(b->second);
                        SVFUtil::errs() << "  DEBUG before=" << b->second << " kind="
                                        << static_cast<int>(ssa_->versions().at(b->second).kind) << " value="
                                        << (sv == stored.end() ? "top" : sv->second.toString()) << '\n';
                    }
                    for (const auto& operand : v.operands)
                    {
                        const auto sv = stored.find(operand.version);
                        SVFUtil::errs() << "  DEBUG operand=" << operand.version << " pred="
                                        << (operand.predecessor ? std::to_string(operand.predecessor->getId()) : "-")
                                        << " has=" << (operand.predecessor ? hasAbsState(operand.predecessor) : 1)
                                        << " value=" << (sv == stored.end() ? "top" : sv->second.toString()) << '\n';
                    }
                    const auto src = interface_.find(version);
                    if (src != interface_.end())
                        for (const auto& [source, from] : src->second)
                        {
                            const auto sv = stored.find(source);
                            SVFUtil::errs() << "  DEBUG source=" << source << " from=" << from->getId()
                                            << " has=" << hasAbsState(from)
                                            << " value=" << (sv == stored.end() ? "top" : sv->second.toString()) << '\n';
                        }
                }
                if (failed == 1)
                {
                    SVFUtil::errs() << "AE_RELATIONAL_POST_NODE " << node->toString() << '\n';
                    if (const auto* call = SVFUtil::dyn_cast<CallICFGNode>(node))
                        SVFUtil::errs() << "AE_RELATIONAL_POST_CALL ext=" << isExtCall(call) << " recursion_ret="
                                        << recursiveReturns_.count(call->getRetICFGNode()) << " external_cells="
                                        << (externalWrites_.count(call) ? externalWrites_.at(call).size() : 0) << '\n';
                }
            }
            if (old == stored.end())
                values_.erase(version);
            else
                values_.insert_or_assign(version, old->second);
        }
    }
    current_ = nullptr;
    detectors = std::move(detached);
    SVFUtil::outs() << "AE_RELATIONAL_POST nodes=" << nodes << " checked=" << checked << " failed=" << failed
                    << " multi_context_nodes=" << multiContext << '\n';
}

std::optional<OctagonDomain> FullSparseRelationalAbstractInterpretation::interfaceValue(
    const ICFGNode* node, std::size_t pack, PackSSA::VersionID version)
{
    std::optional<OctagonDomain> joined;
    auto join = [&](PackSSA::VersionID source)
    {
        const OctagonDomain* v = value(source);
        if (v && !v->isBottom())
            joined = joined ? joined->join(*v) : *v;
    };
    if (const auto* ret = SVFUtil::dyn_cast<RetICFGNode>(node))
    {
        // A Top recursion summary may change any pack.
        if (recursiveReturns_.count(node))
            return std::nullopt;
        const auto mod = modifiedAtReturn_.find(node);
        if (mod == modifiedAtReturn_.end() || !mod->second.count(pack))
        {
            // The callees do not write this pack: its value bypasses the call.
            const auto& after = ssa_->after(ret->getCallICFGNode());
            const auto it = after.find(pack);
            if (it != after.end())
                join(it->second);
            return joined;
        }
    }
    const auto sources = interface_.find(version);
    if (sources != interface_.end())
        for (const auto& [source, from] : sources->second)
            if (hasAbsState(from))
                join(source);
    if (!joined && SVFUtil::isa<FunEntryICFGNode>(node))
    {
        // An entry without analysed callers starts from the global node.
        const auto& global = ssa_->after(icfg->getGlobalICFGNode());
        const auto it = global.find(pack);
        if (it != global.end())
            join(it->second);
    }
    return joined;
}

void FullSparseRelationalAbstractInterpretation::handleSVFStatement(const SVFStmt* stmt)
{
    Base::handleSVFStatement(stmt);
    Timer timer(tStatement_);
    const ICFGNode* node = stmt->getICFGNode();
    if (!node || !hasAbsState(node))
        return;
    if (node != current_)
        beginVisit(node);

    if (const auto* store = SVFUtil::dyn_cast<StoreStmt>(stmt))
    {
        const auto* pointer = SVFUtil::dyn_cast<ValVar>(store->getLHSVar());
        if (!pointer)
            return;
        const AddressSet targets = getAddressSet(pointer, node);
        if (targets.hasUnknownObject() || !targets.isFinite())
        {
            for (const auto& [variable, packs] : rules_.owners())
                if (!adapter_.value(variable))
                    for (const auto pack : packs)
                        if (OctagonDomain* written = writePack(node, pack))
                            seed(*written, variable, node);
            return;
        }
        std::size_t count = 0;
        for (Location location : targets)
            count += location.isNull() ? 0 : 1;
        for (Location location : targets)
        {
            const ObjVar* object = location.isNull() ? nullptr : objectAt(location);
            if (!object)
                continue;
            const Variable content = adapter_.contentVariable(*object);
            const bool strong = count == 1 && canStrongStore(targets, *object, ensureState(node));
            for (const auto pack : rules_.packsOf(content))
                if (OctagonDomain* current = writePack(node, pack))
                {
                    OctagonDomain written = *current;
                    if (const auto value = rules_.storeExpression(stmt, content, pack))
                    {
                        written.assign(content, *value);
                        ++relational_;
                    }
                    else
                        seed(written, content, node);
                    *current = strong ? std::move(written) : current->join(written);
                }
        }
        return;
    }
    if (SVFUtil::isa<PhiStmt>(stmt))
        return; // assigned on the incoming edges

    const SVFVar* target = nullptr;
    if (const auto* assign = SVFUtil::dyn_cast<AssignStmt>(stmt))
        target = assign->getLHSVar();
    else if (const auto* multi = SVFUtil::dyn_cast<MultiOpndStmt>(stmt))
        target = multi->getRes();
    else if (const auto* unary = SVFUtil::dyn_cast<UnaryOPStmt>(stmt))
        target = unary->getRes();
    for (const auto packIndex : rules_.packsOf(target))
    {
        OctagonDomain* pack = writePack(node, packIndex);
        if (!pack)
            continue;
        const Variable variable = adapter_.variable(*SVFUtil::cast<ValVar>(target));
        std::optional<LinearExpression> expression = rules_.expression(stmt, packIndex);
        if (!expression)
            if (const auto* load = SVFUtil::dyn_cast<LoadStmt>(stmt))
            {
                const auto* pointer = SVFUtil::dyn_cast<ValVar>(load->getRHSVar());
                const AddressSet sources = pointer ? getAddressSet(pointer, node) : AddressSet::top();
                if (!sources.hasUnknownObject() && sources.isFinite())
                {
                    const ObjVar* only = nullptr;
                    std::size_t count = 0;
                    for (Location location : sources)
                        if (!location.isNull())
                        {
                            ++count;
                            only = objectAt(location);
                        }
                    if (count == 1 && only)
                    {
                        const Variable content = adapter_.contentVariable(*only);
                        if (rules_.contains(content, packIndex) && !nativeValue(content, node).isTop())
                            expression = LinearExpression(content);
                    }
                }
            }
        const Interval native = nativeValue(variable, node);
        if (std::getenv("AE_RELATIONAL_CYCLE_DEBUG"))
        {
            const auto& bf = ssa_->before(node);
            const auto b = bf.find(packIndex);
            SVFUtil::errs() << "AE_STMT node=" << node->getId() << " var=" << target->getId() << " pack=" << packIndex
                            << " before_v=" << (b == bf.end() ? -1 : (long)b->second)
                            << " before=" << (b != bf.end() && value(b->second) ? value(b->second)->toString() : "null")
                            << " native=" << native.toString() << " expr=" << (expression ? 1 : 0) << '\n';
        }
        if (expression && !Base::numericalValueMayBeUninitialized(SVFUtil::cast<ValVar>(target), node))
        {
            pack->assign(variable, *expression);
            ++relational_;
            // T-111: the native iterate of a loop-carried value inside a cycle is
            // not a post-fixpoint (it is recomputed from pack-reduced reads after
            // the head widening), so meeting the pack with it can freeze a finite
            // unsound bound. Readers still meet pack and native values.
            static const bool nativeAssume = std::getenv("AE_T111_NATIVE_ASSUME") != nullptr;
            if (nativeAssume && !native.isTop() && !native.isBottom())
            {
                if (native.lower().isFinite())
                    pack->assume(greaterEqual(LinearExpression(variable), LinearExpression(native.lower().value())));
                if (native.upper().isFinite())
                    pack->assume(lessEqual(LinearExpression(variable), LinearExpression(native.upper().value())));
            }
        }
        else
            seed(*pack, variable, node);
    }
}

FullSparseRelationalAbstractInterpretation::Values FullSparseRelationalAbstractInterpretation::snapshotHead(
    const ICFGNode* head) const
{
    Values snapshot;
    for (const auto& [pack, version] : ssa_->after(head))
    {
        (void)pack;
        if (const auto* v = value(version))
            snapshot.emplace(version, *v);
    }
    return snapshot;
}

bool FullSparseRelationalAbstractInterpretation::equalValues(const Values& left, const Values& right) const
{
    if (left.size() != right.size())
        return false;
    for (const auto& [version, pack] : left)
    {
        const auto it = right.find(version);
        if (it == right.end() || pack.isEquivalentTo(it->second) != CheckResult::True)
            return false;
    }
    return true;
}

std::unique_ptr<SVF::AbstractDomain> FullSparseRelationalAbstractInterpretation::cloneCycleHeadState(
    const ICFGCycleWTO* cycle)
{
    auto clone = Base::cloneCycleHeadState(cycle);
    snapshots_[clone.get()] = snapshotHead(cycle->head()->getICFGNode());
    return clone;
}


static void cycleDebug(const char* tag, const ICFGNode* head, bool box, bool pack,
                       const std::map<PackSSA::VersionID, OctagonDomain>& before,
                       const std::map<PackSSA::VersionID, OctagonDomain>& after,
                       const std::map<PackSSA::VersionID, OctagonDomain>& result)
{
    if (!std::getenv("AE_RELATIONAL_CYCLE_DEBUG"))
        return;
    SVFUtil::errs() << "AE_CYCLE " << tag << " head=" << head->getId() << " box_fix=" << box << " pack_fix=" << pack
                    << " before=" << before.size() << " after=" << after.size() << '\n';
    for (const auto& [version, value] : result)
    {
        const auto b = before.find(version);
        const auto a = after.find(version);
        SVFUtil::errs() << "  v" << version << " before=" << (b == before.end() ? "-" : b->second.toString())
                        << "\n    after=" << (a == after.end() ? "-" : a->second.toString())
                        << "\n    result=" << value.toString() << '\n';
    }
}

bool FullSparseRelationalAbstractInterpretation::widenCycleState(const SVF::AbstractDomain& previous,
        const SVF::AbstractDomain& current, const ICFGCycleWTO* cycle)
{
    const bool boxFixpoint = Base::widenCycleState(previous, current, cycle);
    Timer timer(tCycle_);
    const ICFGNode* head = cycle->head()->getICFGNode();
    const Values before = snapshots_.count(&previous) ? snapshots_.at(&previous) : snapshotHead(head);
    const Values after = snapshots_.count(&current) ? snapshots_.at(&current) : snapshotHead(head);
    Values widened;
    for (const auto& [version, pack] : after)
    {
        const auto it = before.find(version);
        widened.emplace(version, it == before.end() ? pack : it->second.widen(pack));
    }
    const bool packFixpoint = equalValues(widened, before);
    cycleDebug("widen", head, boxFixpoint, packFixpoint, before, after, widened);
    for (auto& [version, pack] : widened)
        values_.insert_or_assign(version, pack);
    snapshots_.erase(&previous);
    snapshots_.erase(&current);
    return boxFixpoint && packFixpoint;
}

bool FullSparseRelationalAbstractInterpretation::narrowCycleState(const SVF::AbstractDomain& previous,
        const SVF::AbstractDomain& current, const ICFGCycleWTO* cycle)
{
    const bool boxFixpoint = Base::narrowCycleState(previous, current, cycle);
    Timer timer(tCycle_);
    const ICFGNode* head = cycle->head()->getICFGNode();
    const Values before = snapshots_.count(&previous) ? snapshots_.at(&previous) : snapshotHead(head);
    const Values after = snapshots_.count(&current) ? snapshots_.at(&current) : snapshotHead(head);
    Values narrowed;
    bool decreasing = true;
    for (const auto& [version, pack] : after)
    {
        const auto it = before.find(version);
        if (it == before.end())
            narrowed.emplace(version, pack);
        else if (!widenOnly_.count(cycle) && pack.isSubsetOf(it->second) == CheckResult::True)
            narrowed.emplace(version, it->second.narrow(pack));
        else if (widenOnly_.count(cycle))
        {
            narrowed.emplace(version, it->second.widen(pack));
            decreasing &= it->second.isEquivalentTo(narrowed.at(version)) == CheckResult::True;
        }
        else
        {
            // Narrowing is sound only on a decreasing sequence; otherwise widen
            // (a join alone need not terminate, T-111) and continue iterating.
            narrowed.emplace(version, it->second.widen(pack));
            decreasing = false;
            widenOnly_.insert(cycle);
            ++nonDecreasingNarrow_;
        }
    }
    const bool packFixpoint = decreasing && equalValues(narrowed, before);
    if (packFixpoint && boxFixpoint)
        widenOnly_.erase(cycle);
    cycleDebug("narrow", head, boxFixpoint, packFixpoint, before, after, narrowed);
    for (auto& [version, pack] : narrowed)
        values_.insert_or_assign(version, pack);
    snapshots_.erase(&previous);
    snapshots_.erase(&current);
    return boxFixpoint && packFixpoint;
}

void FullSparseRelationalAbstractInterpretation::handleExtCall(const CallICFGNode* call)
{
    Base::handleExtCall(call);
    if (!hasAbsState(call))
        return;
    // The external model writes the cells its arguments may point to and the result.
    const auto cells = externalWrites_.find(call);
    if (cells != externalWrites_.end())
        for (const auto& [pack, variables] : cells->second)
            if (OctagonDomain* written = writePack(call, pack))
                for (const Variable variable : variables)
                    seed(*written, variable, call);
    if (const auto* result = call->getRetICFGNode() ? call->getRetICFGNode()->getActualRet() : nullptr)
        for (const auto pack : rules_.packsOf(result))
            if (OctagonDomain* written = writePack(call, pack))
                seed(*written, adapter_.variable(*SVFUtil::cast<ValVar>(result)), call);
    for (const auto& [pack, constraint] : rules_.nodeAssumptions(call))
        if (OctagonDomain* written = writePack(call, pack))
        {
            written->assume(constraint);
            ++assumptions_;
        }
}

void FullSparseRelationalAbstractInterpretation::skipRecursionWithTop(const CallICFGNode* call)
{
    Base::skipRecursionWithTop(call);
    // The Top summary may change any packed value.
    for (const ICFGNode* node : {static_cast<const ICFGNode*>(call),
                                 static_cast<const ICFGNode*>(call->getRetICFGNode())})
        if (node && hasAbsState(node))
            for (const auto& [pack, version] : ssa_->outputDefinitions(node))
            {
                (void)pack;
                values_.insert_or_assign(version, OctagonDomain::top());
            }
}

bool FullSparseRelationalAbstractInterpretation::relationalOffsetBelowSize(const GepStmt* gep, const AddrStmt* address,
        const ICFGNode* node)
{
    // Size(o) prototype (D-049): the byte count of a heap allocation is its
    // single size operand s, an SSA value. If the GEP base is the allocation's
    // own result and the allocation node lies on no cycle, s cannot change
    // between the allocation and the GEP, so offset <= s - 1 proves the GEP.
    const bool dbg = std::getenv("AE_RELATIONAL_SIZE_DEBUG") != nullptr;
    auto reject = [&](const char* why) { if (dbg) SVFUtil::errs() << "AE_SIZE_REJECT gep=" << gep->getEdgeID() << " " << why << '\n'; return false; };
    if (!RelationalOptions::AllocSize() || !ssa_)
        return false;
    const auto& sizes = address->getArrSize();
    if (sizes.size() != 1)
        return reject("sizes");
    if (!baseIsAllocation(gep->getRHSVar(), address))
        return reject("base");
    const auto* size = SVFUtil::dyn_cast<ValVar>(sizes.front());
    if (!size || !adapter_.contains(*size))
        return reject("sizevar");
    if (onCycle(address->getICFGNode()))
        return reject("cycle");
    const Variable n = adapter_.variable(*size);
    std::vector<LinearExpression> offsets;
    if (packingSource_)
    {
        const auto found = packingSource_->byteOffsets.find(gep);
        if (found != packingSource_->byteOffsets.end())
            offsets.push_back(found->second);
    }
    const auto& pairs = gep->getOffsetVarAndGepTypePairVec();
    if (pairs.size() == 1 && SVFUtil::isa<SVFPointerType>(pairs.front().second) &&
            gep->getAccessPath().gepSrcPointeeType()->getByteSize() == 1)
    {
        const ValVar* index = pairs.front().first;
        if (index && adapter_.contains(*index))
            offsets.emplace_back(adapter_.variable(*index));
    }
    for (const auto member : rules_.packsOf(n))
    {
        const OctagonDomain* pack = readPack(node, member);
        if (!pack || pack->isBottom())
            continue;
        for (const auto& offset : offsets)
        {
            if (!std::all_of(offset.terms().begin(), offset.terms().end(), [&](const auto& term)
            {
                return rules_.contains(term.first, member);
            }))
                continue;
            const Interval bound = pack->bound(offset - LinearExpression(n));
            const bool proved = bound.upper().isFinite() && bound.upper().value() <= Rational(-1);
            if (dbg)
                SVFUtil::errs() << "AE_SIZE gep=" << gep->getEdgeID() << " node=" << node->getId()
                                << " size=" << size->getId() << " bound=" << bound.toString()
                                << " proved=" << proved << '\n';
            if (proved)
                return true;
        }
    }
    return reject("no-pack-bound");
}

bool FullSparseRelationalAbstractInterpretation::onCycle(const ICFGNode* start)
{
    const auto cached = onCycle_.find(start);
    if (cached != onCycle_.end())
        return cached->second;
    std::set<const ICFGNode*> seen;
    std::vector<const ICFGNode*> work;
    for (const auto* edge : start->getOutEdges())
        if (SVFUtil::isa<IntraCFGEdge>(edge))
            work.push_back(edge->getDstNode());
    bool found = false;
    while (!work.empty() && !found)
    {
        const ICFGNode* n = work.back();
        work.pop_back();
        if (n == start)
            found = true;
        else if (seen.insert(n).second)
            for (const auto* edge : n->getOutEdges())
                if (SVFUtil::isa<IntraCFGEdge>(edge))
                    work.push_back(edge->getDstNode());
    }
    // Recursion re-enters the function with fresh SSA values, which is fine.
    onCycle_[start] = found;
    return found;
}

bool FullSparseRelationalAbstractInterpretation::baseIsAllocation(const SVFVar* base, const AddrStmt* address)
{
    // The base is the allocation result itself, or a load from a stack slot
    // that does not escape and whose every store writes that result (code
    // without mem2reg keeps `p = malloc(n)` in such a slot).
    if (base == address->getLHSVar())
        return true;
    const LoadStmt* load = nullptr;
    for (const auto* edge : base->getInEdges())
        if (const auto* l = SVFUtil::dyn_cast<LoadStmt>(edge))
            load = l;
    if (!load || base->getInEdges().size() != 1)
        return false;
    const auto* slotPointer = SVFUtil::dyn_cast<ValVar>(load->getRHSVar());
    if (!slotPointer)
        return false;
    // The slot pointer must be the address of one stack object.
    const AddrStmt* slotAddress = nullptr;
    for (const auto* edge : slotPointer->getInEdges())
    {
        if (const auto* a = SVFUtil::dyn_cast<AddrStmt>(edge))
            slotAddress = a;
        else if (!SVFUtil::isa<StoreStmt>(edge))
            return false;
    }
    if (!slotAddress || !slotAddress->getArrSize().empty())
        return false;
    const auto* slot = SVFUtil::dyn_cast<ObjVar>(slotAddress->getRHSVar());
    const BaseObjVar* object = slot ? PAG::getPAG()->getBaseObject(slot->getId()) : nullptr;
    if (!object || !object->isStack())
        return false;
    const auto key = std::make_pair(slotPointer, address);
    const auto cached = slotHoldsAllocation_.find(key);
    if (cached != slotHoldsAllocation_.end())
        return cached->second;
    bool ok = true;
    std::size_t stores = 0;
    // No escape: the slot address is only loaded from or stored through.
    for (const auto* edge : slotPointer->getOutEdges())
        if (!SVFUtil::isa<LoadStmt>(edge))
            ok = false;
    for (const auto* edge : slotPointer->getInEdges())
        if (const auto* store = SVFUtil::dyn_cast<StoreStmt>(edge))
        {
            ++stores;
            ok &= store->getRHSVar() == address->getLHSVar();
        }
    ok &= stores >= 1;
    slotHoldsAllocation_[key] = ok;
    return ok;
}
