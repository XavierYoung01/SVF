//===- AEPostCheck.cpp -- Dense transfer-equation validation -----------===//
//
//                     SVF: Static Value-Flow Analysis
//
// This program is free software: you can redistribute it and/or modify
// it under the terms of the GNU Affero General Public License as published by
// the Free Software Foundation, either version 3 of the License, or
// (at your option) any later version.
//
// This program is distributed in the hope that it will be useful,
// but WITHOUT ANY WARRANTY; without even the implied warranty of
// MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE. See the
// GNU Affero General Public License for more details.
//
// You should have received a copy of the GNU Affero General Public License
// along with this program. If not, see <http://www.gnu.org/licenses/>.
//
//===----------------------------------------------------------------------===//

#include "AE/Svfexe/AbstractInterpretation.h"

#include "AE/Svfexe/AbsExtAPI.h"
#include "Util/BitVector.h"
#include "Util/Options.h"

#include <algorithm>
#include <chrono>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <tuple>

namespace SVF
{


namespace
{

enum class EquationStatus
{
    Pass,
    Unreachable,
    Infeasible,
    Unsupported,
    Fail
};

struct EquationRecord
{
    std::string id;
    std::string semanticId;
    std::string semanticSource;
    std::string semanticTarget;
    std::string semanticDiscriminator;
    std::string kind;
    NodeID source = 0;
    NodeID target = 0;
    EquationStatus status = EquationStatus::Pass;
    std::string reason;
};

const char* statusName(EquationStatus status)
{
    switch (status)
    {
    case EquationStatus::Pass:
        return "Pass";
    case EquationStatus::Unreachable:
        return "Unreachable";
    case EquationStatus::Infeasible:
        return "Infeasible";
    case EquationStatus::Unsupported:
        return "Unsupported";
    case EquationStatus::Fail:
        return "Fail";
    }
    return "Fail";
}

std::string escapeField(const std::string& field)
{
    std::string result;
    result.reserve(field.size());
    for (char character : field)
    {
        switch (character)
        {
        case '\t':
            result += "\\t";
            break;
        case '\n':
            result += "\\n";
            break;
        case '\r':
            result += "\\r";
            break;
        default:
            result += character;
            break;
        }
    }
    return result;
}

const char* edgeKind(const ICFGEdge* edge)
{
    if (SVFUtil::isa<CallCFGEdge>(edge))
        return "call";
    if (SVFUtil::isa<RetCFGEdge>(edge))
        return "return";
    return "intra";
}

bool isDiagnosticOnlyExternal(const FunObjVar* function)
{
    if (!function)
        return false;
    const std::string name = function->getName();
    return name == "svf_assert" || name == "svf_assert_eq" ||
           name == "svf_print" || name == "SAFE_LOAD" ||
           name == "UNSAFE_LOAD" || name == "SAFE_BUFACCESS" ||
           name == "UNSAFE_BUFACCESS";
}

bool isEquationEdge(
    const ICFGEdge* edge,
    const Map<const ICFGNode*, AbstractInterpretation::State>& reachable)
{
    if (SVFUtil::isa<IntraCFGEdge>(edge) || SVFUtil::isa<CallCFGEdge>(edge))
        return true;
    if (!SVFUtil::isa<RetCFGEdge>(edge))
        return false;
    // A context-insensitive callee exit may be reachable through a different
    // call site.  Its other return edges are not feasible unless their own
    // call sites are reachable; treating every return edge as an equation
    // under the TOP recursion policy fabricates caller continuations.
    const auto* returnSite = SVFUtil::dyn_cast<RetICFGNode>(edge->getDstNode());
    return returnSite && reachable.count(returnSite->getCallICFGNode()) != 0;
}

std::set<SVF::Variable> definedScalars(const ICFGNode* node,
                                       const SVFIRAdapter& adapter)
{
    std::set<SVF::Variable> result;
    const auto add = [&](const SVFVar* variable)
    {
        if (!variable)
            return;
        const auto* value = SVFUtil::dyn_cast<ValVar>(variable);
        if (value && adapter.contains(*value))
            result.insert(adapter.variable(*value));
    };
    for (const SVFStmt* statement : node->getSVFStmts())
    {
        if (const auto* address = SVFUtil::dyn_cast<AddrStmt>(statement))
            add(address->getLHSVar());
        else if (const auto* binary =
                     SVFUtil::dyn_cast<BinaryOPStmt>(statement))
            add(binary->getRes());
        else if (const auto* compare = SVFUtil::dyn_cast<CmpStmt>(statement))
            add(compare->getRes());
        else if (const auto* load = SVFUtil::dyn_cast<LoadStmt>(statement))
            add(load->getLHSVar());
        else if (const auto* copy = SVFUtil::dyn_cast<CopyStmt>(statement))
            add(copy->getLHSVar());
        else if (const auto* gep = SVFUtil::dyn_cast<GepStmt>(statement))
            add(gep->getLHSVar());
        else if (const auto* select = SVFUtil::dyn_cast<SelectStmt>(statement))
            add(select->getRes());
        else if (const auto* phi = SVFUtil::dyn_cast<PhiStmt>(statement))
            add(phi->getRes());
        else if (const auto* call = SVFUtil::dyn_cast<CallPE>(statement))
            add(call->getRes());
        else if (const auto* ret = SVFUtil::dyn_cast<RetPE>(statement))
            add(ret->getLHSVar());
    }
    // An external model binds the actual return in the call node.  An internal
    // call's result belongs to the RetICFGNode equation; treating it as already
    // available at the call boundary would use a future definition.
    if (const auto* call = SVFUtil::dyn_cast<CallICFGNode>(node))
        if (call->getCalledFunction() &&
                SVFUtil::isExtCall(call->getCalledFunction()))
            add(call->getRetICFGNode()->getActualRet());
    if (const auto* returnSite = SVFUtil::dyn_cast<RetICFGNode>(node))
        add(returnSite->getActualRet());
    return result;
}

struct ScalarAvailability
{
    Map<const ICFGNode*, BitVector> bits;
    std::vector<SVF::Variable> variablesById;

    std::set<SVF::Variable> at(const ICFGNode* node) const
    {
        std::set<SVF::Variable> result;
        auto hint = result.end();
        for (u32_t id : bits.at(node))
        {
            if (variablesById.at(id).id() != id)
                throw std::logic_error("Post availability has an unknown scalar ID");
            hint = result.emplace_hint(hint, variablesById.at(id));
        }
        return result;
    }
};

ScalarAvailability computeAvailability(
    ICFG* graph, const PAG& svfir, const SVFIRAdapter& adapter,
    const Map<const ICFGNode*, AbstractInterpretation::State>& reachable,
    const std::vector<const FunObjVar*>& roots,
    const Map<const ICFGNode*, const CallICFGNode*>& summaryReturns)
{
    ScalarAvailability result;
    BitVector universe;
    for (auto iterator = svfir.begin(); iterator != svfir.end(); ++iterator)
    {
        const auto* value = SVFUtil::dyn_cast<ValVar>(iterator->second);
        if (value && adapter.contains(*value))
        {
            const SVF::Variable variable = adapter.variable(*value);
            if (result.variablesById.size() <= variable.id())
                result.variablesById.resize(variable.id() + 1);
            if (universe.test(variable.id()) &&
                    result.variablesById[variable.id()] != variable)
                throw std::logic_error("Post scalar ID has two numerical types");
            result.variablesById[variable.id()] = variable;
            universe.set(variable.id());
        }
    }

    const bool profile = std::getenv("SVF_AE_POST_AVAIL_PROFILE") != nullptr;
    if (profile)
        std::cerr << "AE_POST_AVAIL start universe=" << universe.count()
                  << " reachable=" << reachable.size() << '\n';
    std::vector<const ICFGNode*> nodes;
    auto& available = result.bits;
    for (const auto& [node, state] : reachable)
    {
        (void)state;
        nodes.push_back(node);
        available.emplace(node, universe);
    }
    std::sort(nodes.begin(), nodes.end(),
              [](const ICFGNode* left, const ICFGNode* right)
    {
        return left->getId() < right->getId();
    });
    if (profile)
        std::cerr << "AE_POST_AVAIL initialized reachable="
                  << nodes.size() << '\n';

    const ICFGNode* global = graph->getGlobalICFGNode();
    BitVector globalDefinitions;
    BitVector globalOut;
    for (SVF::Variable variable : definedScalars(global, adapter))
    {
        globalDefinitions.set(variable.id());
        globalOut.set(variable.id());
    }
    for (const FunObjVar* root : roots)
    {
        const FunEntryICFGNode* entry = graph->getFunEntryICFGNode(root);
        for (const SVFVar* argument : entry->getFormalParms())
        {
            const auto* value = SVFUtil::dyn_cast<ValVar>(argument);
            if (value && adapter.contains(*value))
                globalOut.set(adapter.variable(*value).id());
        }
    }
    if (available.count(global))
        available[global] = globalOut;

    bool changed = true;
    unsigned rounds = 0;
    while (changed)
    {
        ++rounds;
        changed = false;
        for (const ICFGNode* node : nodes)
        {
            if (node == global)
                continue;
            bool first = true;
            BitVector incoming;
            // A TOP summary bypasses the unexecuted callee exit. Its return
            // keeps the caller's available SSA names, including addresses.
            const auto summary = summaryReturns.find(node);
            if (summary != summaryReturns.end())
            {
                incoming = available.at(summary->second);
                first = false;
            }
            for (const ICFGEdge* edge : node->getInEdges())
            {
                if (summary != summaryReturns.end())
                    break;
                const ICFGNode* predecessor = edge->getSrcNode();
                if (!isEquationEdge(edge, reachable) ||
                        reachable.count(predecessor) == 0)
                    continue;
                BitVector edgeAvailable =
                    available.at(predecessor);
                // RetPE consumes its callee's formal-return ghost on the
                // return edge.  After that edge only the caller frame remains
                // live; the node definitions below add the actual return.
                // Keeping every alternative callee's formal ghost at a shared
                // return site would make each single-edge Post obligation
                // prove facts about the other alternatives.
                if (const auto* ret = SVFUtil::dyn_cast<RetCFGEdge>(edge))
                {
                    edgeAvailable.clear();
                    const auto caller = available.find(ret->getCallSite());
                    if (caller != available.end())
                        edgeAvailable = caller->second;
                }
                if (first)
                {
                    incoming = std::move(edgeAvailable);
                    first = false;
                }
                else
                    incoming &= edgeAvailable;
            }
            if (first)
                incoming.clear();
            for (SVF::Variable variable : definedScalars(node, adapter))
                incoming.set(variable.id());
            if (incoming != available.at(node))
            {
                available[node] = std::move(incoming);
                changed = true;
            }
        }
    }
    BitVector stackAddressDefinitions;
    for (const ICFGNode* node : nodes)
        for (const SVFStmt* statement : node->getSVFStmts())
        {
            const auto* address = SVFUtil::dyn_cast<AddrStmt>(statement);
            const auto* value = address
                ? SVFUtil::dyn_cast<ValVar>(address->getLHSVar()) : nullptr;
            const auto* object = address
                ? SVFUtil::dyn_cast<ObjVar>(address->getRHSVar()) : nullptr;
            const BaseObjVar* base = object
                ? svfir.getBaseObject(object->getId()) : nullptr;
            if (value && adapter.contains(*value) && base && base->isStack())
                stackAddressDefinitions.set(adapter.variable(*value).id());
        }
    std::size_t restoredStackUses = 0;
    std::size_t restoredCallActualUses = 0;
    // An LLVM alloca address is a single-definition SSA value. Its definition
    // dominates each direct use, even if an orphan return in the Post graph
    // erased an unrelated CFG availability bit. Keep the address only at
    // that use; heap allocation results can depend on the executed path.
    for (const ICFGNode* node : nodes)
    {
        const auto addAddressUse = [&](const SVFVar* operand)
        {
            if (!operand)
                return;
            const auto* value = SVFUtil::dyn_cast<ValVar>(operand);
            if (!value || !adapter.contains(*value))
                return;
            const u32_t id = adapter.variable(*value).id();
            if (globalDefinitions.test(id) ||
                    stackAddressDefinitions.test(id))
            {
                if (stackAddressDefinitions.test(id) &&
                        !available.at(node).test(id))
                    ++restoredStackUses;
                available.at(node).set(id);
            }
        };
        // CallPEs live at the callee entry, but their actual parameters are
        // read from the caller's call state when the call edge is replayed.
        // Retain immutable address operands at that source coordinate too.
        if (const auto* call = SVFUtil::dyn_cast<CallICFGNode>(node))
            for (const ValVar* actual : call->getActualParms())
            {
                if (actual && adapter.contains(*actual))
                {
                    const u32_t id = adapter.variable(*actual).id();
                    if ((globalDefinitions.test(id) ||
                            stackAddressDefinitions.test(id)) &&
                            !available.at(node).test(id))
                        ++restoredCallActualUses;
                }
                addAddressUse(actual);
            }
        for (const SVFStmt* statement : node->getSVFStmts())
        {
            if (const auto* multi = SVFUtil::dyn_cast<MultiOpndStmt>(statement))
            {
                // CallPE alternatives are read at their individual caller
                // nodes. Adding all of them at this shared callee entry
                // imports one caller's stack address into another caller.
                if (SVFUtil::isa<CallPE>(statement))
                    continue;
                for (u32_t index = 0; index < multi->getOpVarNum(); ++index)
                    addAddressUse(multi->getOpVar(index));
            }
            else if (const auto* assign = SVFUtil::dyn_cast<AssignStmt>(statement))
            {
                addAddressUse(assign->getRHSVar());
                if (SVFUtil::isa<StoreStmt>(statement))
                    addAddressUse(assign->getLHSVar());
            }
            else if (const auto* branch = SVFUtil::dyn_cast<BranchStmt>(statement))
                addAddressUse(branch->getCondition());
        }
    }
    if (profile)
    {
        std::cerr << "AE_POST_AVAIL stack_direct_uses="
                  << restoredStackUses
                  << " call_actual_uses=" << restoredCallActualUses << '\n';
        std::size_t finalBits = 0;
        for (const auto& [node, mask] : available)
        {
            (void)node;
            finalBits += mask.count();
        }
        std::cerr << "AE_POST_AVAIL done rounds=" << rounds
                  << " final_bits=" << finalBits << '\n';
    }
    return result;
}

void writeReport(const std::vector<EquationRecord>& records)
{
    std::ofstream output(Options::AEPostCheckFile(),
                         std::ios::out | std::ios::trunc);
    if (!output)
        throw std::runtime_error("cannot open AE Post report: " +
                                 Options::AEPostCheckFile());
    output << "equation_id\tinput_id\tequation_kind\tsource\ttarget\t"
              "status\treason\tpost_schema\tsemantic_equation_id\t"
              "semantic_source\tsemantic_target\tsemantic_discriminator\n";
    const std::string input = escapeField(Options::AEQueryInputID());
    for (const EquationRecord& record : records)
    {
        output << escapeField(record.id) << '\t' << input << '\t'
               << record.kind << '\t' << record.source << '\t'
               << record.target << '\t' << statusName(record.status) << '\t'
               << escapeField(record.reason) << "\tpost-v2\t"
               << escapeField(record.semanticId) << '\t'
               << escapeField(record.semanticSource) << '\t'
               << escapeField(record.semanticTarget) << '\t'
               << escapeField(record.semanticDiscriminator) << '\n';
    }
    if (!output)
        throw std::runtime_error("failed to write AE Post report: " +
                                 Options::AEPostCheckFile());
}

} // namespace

bool AbstractInterpretation::postCheckEnabled() const
{
    return !Options::AEPostCheckFile().empty();
}

AbstractInterpretation::State AbstractInterpretation::reconstructPostState(
    const ICFGNode* node, const std::set<SVF::Variable>&)
{
    return state(node);
}

void AbstractInterpretation::completePostReplayObjectRoutes(
    State&, const ICFGNode*)
{
}

void AbstractInterpretation::normalizePostReplayState(
    State&, const std::set<SVF::Variable>&) const
{
}

void AbstractInterpretation::preparePostReplayState(
    State&, const ICFGNode*, const std::set<SVF::Variable>&) const
{
}

void AbstractInterpretation::restorePostReplayCallerFrame(
    State&, const RetICFGNode*, const State&,
    const std::set<SVF::Variable>&) const
{
}

void AbstractInterpretation::verifyPostFixpoint()
{
    if (const char* skip = std::getenv("SVF_AE_SKIP_POST_CHECK"))
        if (std::string(skip) == "1")
        {
            std::cerr << "AE_POST_CHECK disabled-by-user\n";
            return;
        }
    if (!postCheckEnabled())
        return;
    if (Options::AEQueryInputID().empty())
        throw std::invalid_argument(
            "-ae-query-input-id is required with -ae-post-check");

    const std::string input = escapeField(Options::AEQueryInputID());
    std::vector<EquationRecord> records;
    std::set<std::string> semanticKeys;
    const auto semanticNode = [&](NodeID id)
    {
        const auto* node = icfg->getICFGNode(id);
        if (!node || node->getSemanticSite().empty())
            throw std::runtime_error("AE_POST_IDENTITY: missing node identity");
        return node->getSemanticSite();
    };
    const auto field = [](const std::string& text)
    {
        return std::to_string(text.size()) + ":" + text;
    };
    std::string semanticDiscriminator;
    bool failed = false;
    const auto addRecord = [&](const std::string& kind, NodeID source,
                               NodeID target, EquationStatus status,
                               const std::string& reason,
                               const std::string& discriminator)
    {
        EquationRecord record;
        record.kind = kind;
        record.source = source;
        record.target = target;
        record.status = status;
        record.reason = reason;
        record.id = input + ':' + kind + ':' + std::to_string(source) + ':' +
                    std::to_string(target) + discriminator;
        record.semanticSource = kind == "initial"
                                ? semanticNode(icfg->getGlobalICFGNode()->getId()) + ":initial-seed"
                                : semanticNode(source);
        record.semanticTarget = kind == "initial"
                                ? semanticNode(icfg->getGlobalICFGNode()->getId()) : semanticNode(target);
        record.semanticDiscriminator = semanticDiscriminator;
        if (std::getenv("SVF_AE_POST_IDENTITY_DROP_SITE"))
            throw std::runtime_error("AE_POST_IDENTITY: injected missing site");
        record.semanticId = "post-v2:" + field(Options::AEQueryInputID()) + field(kind) +
                            field(record.semanticSource) + field(record.semanticTarget) +
                            field(record.semanticDiscriminator);
        if (!semanticKeys.insert(record.semanticId).second ||
                std::getenv("SVF_AE_POST_IDENTITY_DUPLICATE_KEY"))
            throw std::runtime_error("AE_POST_IDENTITY: duplicate semantic equation");
        records.push_back(std::move(record));
        failed |= status == EquationStatus::Fail ||
                  status == EquationStatus::Unsupported;
    };
    const auto traceFailure = [&](const std::string& label,
                                  const State& replayed,
                                  const State& finalState)
    {
        if (!std::getenv("SVF_AE_TRACE_POST_FAILURE"))
            return;
        std::cerr << "AE Post failure " << label << '\n'
                  << "  replayed: " << replayed.toString() << '\n'
                  << "  final:    " << finalState.toString() << '\n'
                  << "  facets: numerical="
                  << SVF::toString(replayed.numerical().isSubsetOf(
                                       finalState.numerical()))
                  << " addresses="
                  << SVF::toString(replayed.addresses().isSubsetOf(
                                       finalState.addresses()))
                  << " lifetimes="
                  << SVF::toString(replayed.lifetimes().isSubsetOf(
                                       finalState.lifetimes()))
                  << " numeric-init="
                  << SVF::toString(
                      replayed.numericalInitialization().isSubsetOf(
                          finalState.numericalInitialization()))
                  << " address-init="
                  << SVF::toString(replayed.addressInitialization().isSubsetOf(
                                       finalState.addressInitialization()))
                  << '\n';
        for (SVF::Variable variable :
                finalState.numerical().supportVariables())
        {
            const SVF::Interval replayedBound =
                replayed.numerical().bound(variable);
            const SVF::Interval finalBound =
                finalState.numerical().bound(variable);
            if (!replayedBound.isSubsetOf(finalBound))
            {
                std::cerr << "  numerical difference v" << variable.id()
                          << " replayed=" << replayedBound.toString()
                          << " final=" << finalBound.toString();
                if (const ValVar* value = adapter_.value(variable))
                    std::cerr << " svfir=" << value->getId() << ' '
                              << value->toString();
                std::cerr << '\n';
            }
        }
        std::set<SVF::Variable> initialized;
        const std::vector<SVF::Variable> replayedInitialized =
            replayed.initializedVariables();
        const std::vector<SVF::Variable> finalInitialized =
            finalState.initializedVariables();
        initialized.insert(replayedInitialized.begin(),
                           replayedInitialized.end());
        initialized.insert(finalInitialized.begin(), finalInitialized.end());
        for (SVF::Variable variable : initialized)
        {
            const auto replayedNumeric =
                replayed.numericalInitialization().value(variable);
            const auto finalNumeric =
                finalState.numericalInitialization().value(variable);
            const auto replayedAddress =
                replayed.addressInitialization().value(variable);
            const auto finalAddress =
                finalState.addressInitialization().value(variable);
            if (replayedNumeric == finalNumeric &&
                    replayedAddress == finalAddress)
                continue;
            std::cerr << "  initialization difference v" << variable.id()
                      << " numerical="
                      << static_cast<unsigned>(replayedNumeric) << "->"
                      << static_cast<unsigned>(finalNumeric) << " address="
                      << static_cast<unsigned>(replayedAddress) << "->"
                      << static_cast<unsigned>(finalAddress);
            if (const ValVar* value = adapter_.value(variable))
                std::cerr << " svfir=" << value->getId() << ' '
                          << value->toString();
            std::cerr << '\n';
        }
    };

    std::vector<const FunObjVar*> roots;
    FIFOWorkList<const FunObjVar*> rootWorklist = collectProgEntryFuns();
    while (!rootWorklist.empty())
        roots.push_back(rootWorklist.pop());
    if (roots.size() != 1)
    {
        semanticDiscriminator = "global:initial:multi-root";
        addRecord("initial", 0, 0, EquationStatus::Unsupported,
                  "Post replay currently requires exactly one analysis entry",
                  "");
        writeReport(records);
        throw std::runtime_error(
            "AE Post check currently requires exactly one analysis entry");
    }

    const bool profilePost = std::getenv("SVF_AE_POST_AVAIL_PROFILE") != nullptr;
    const auto postStarted = std::chrono::steady_clock::now();
    const auto tracePhase = [&](const char* phase)
    {
        if (profilePost)
            std::cerr << "AE_POST_PHASE " << phase << " elapsed_s="
                      << std::chrono::duration<double>(
                          std::chrono::steady_clock::now() - postStarted).count()
                      << '\n';
    };
    tracePhase("start");
    const Map<const ICFGNode*, State> storedStates = abstractTrace_;
    Map<const ICFGNode*, const CallICFGNode*> summaryReturns;
    for (const auto& [node, stored] : storedStates)
    {
        (void)stored;
        const auto* call = SVFUtil::dyn_cast<CallICFGNode>(node);
        if (call && call->getCalledFunction() && recursiveTopSummary(call) &&
                storedStates.count(call->getRetICFGNode()))
            summaryReturns.emplace(call->getRetICFGNode(), call);
    }
    auto availability =
        computeAvailability(icfg, *svfir, adapter_, storedStates, roots,
                            summaryReturns);
    tracePhase("availability");
    // Phi transfer reads each operand at its annotated predecessor program
    // point. Keep those coordinates observable in the predecessor's Post
    // state even when the ordinary CFG availability recurrence does not carry
    // them into that node's own statements.
    for (auto nodeIterator = icfg->begin();
            Options::AEDomain() == AENumericalDomain::Box &&
            nodeIterator != icfg->end(); ++nodeIterator)
    {
        for (const SVFStmt* statement : nodeIterator->second->getSVFStmts())
        {
            const auto* phi = SVFUtil::dyn_cast<PhiStmt>(statement);
            if (!phi)
                continue;
            for (u32_t index = 0; index < phi->getOpVarNum(); ++index)
            {
                const ICFGNode* operandNode = phi->getOpICFGNode(index);
                const auto point = availability.bits.find(operandNode);
                const auto* operand =
                    SVFUtil::dyn_cast<ValVar>(phi->getOpVar(index));
                if (point != availability.bits.end() && operand &&
                        adapter_.contains(*operand))
                    point->second.set(adapter_.variable(*operand).id());
            }
        }
    }
    Map<const ICFGNode*, State> finalStates;
    for (const auto& [node, stored] : storedStates)
    {
        (void)stored;
        finalStates.emplace(node,
                            reconstructPostState(node, availability.at(node)));
    }
    tracePhase("reconstruction");
    if (strictQueryCoverage())
        recheckQueriesOnFinalStates(finalStates, queryLedgerPath() + ".recheck.tsv");
    else if (const char* recheck = std::getenv("SVF_AE_QUERY_RECHECK"))
        recheckQueriesOnFinalStates(
            finalStates, std::string(recheck) == "auto"
            ? queryLedgerPath() + ".recheck.tsv"
            : std::string(recheck));
    tracePhase("recheck");

    // Replay through a separate dense interpreter. This prevents virtual
    // sparse transfer hooks from mutating the analyzed SSA carrier while the
    // equations are checked. Reuse the exact symbol mapping so reconstructed
    // states and replay states remain lattice-compatible.
    AbstractInterpretation replay;
    replay.adapter_ = adapter_;
    replay.relationalVocabulary_ = relationalVocabulary_;
    replay.relationalPacking_ = relationalPacking_;
    replay.providedPacking_ = providedPacking_;
    replay.relationalSeedCount_ = relationalSeedCount_;
    replay.relationalDroppedCount_ = relationalDroppedCount_;
    replay.utils = new AbsExtAPI(&replay);
    const ICFGNode* global = icfg->getGlobalICFGNode();

    std::size_t replayNodes = 0;
    std::size_t replayMapCopies = 0;
    std::size_t replayDirtyRestores = 0;
    std::size_t targetInputSets = 0;
    std::size_t normalizationSets = 0;
    double replayNodeSeconds = 0.0;
    double replayMapCopySeconds = 0.0;
    double replayDirtyRestoreSeconds = 0.0;
    double targetInputSeconds = 0.0;
    double normalizationSetSeconds = 0.0;
    const auto secondsSince = [](std::chrono::steady_clock::time_point start)
    {
        return std::chrono::duration<double>(
                   std::chrono::steady_clock::now() - start).count();
    };
    const auto traceWork = [&]()
    {
        if (!profilePost)
            return;
        std::cerr << "AE_POST_WORK replay_nodes=" << replayNodes
                  << " replay_map_size=" << finalStates.size()
                  << " replay_map_copies=" << replayMapCopies
                  << " replay_map_copy_s=" << replayMapCopySeconds
                  << " replay_dirty_restores=" << replayDirtyRestores
                  << " replay_dirty_restore_s=" << replayDirtyRestoreSeconds
                  << " target_input_sets=" << targetInputSets
                  << " target_input_s=" << targetInputSeconds
                  << " normalization_sets=" << normalizationSets
                  << " normalization_set_s=" << normalizationSetSeconds
                  << " replay_node_s=" << replayNodeSeconds
                  << " elapsed_s=" << secondsSince(postStarted) << '\n';
    };
    const bool transactionalBoxReplay =
        Options::AEDomain() == AENumericalDomain::Box;
    bool replayTracePrepared = false;
    std::vector<const ICFGNode*> dirtyReplayNodes;

    const auto replayNode = [&](const ICFGNode* node,
                                const State& incoming) -> State
    {
        const auto replayStarted = std::chrono::steady_clock::now();
        const auto resetStarted = std::chrono::steady_clock::now();
        if (transactionalBoxReplay && replayTracePrepared)
        {
            // The original checker resets the whole trace immediately before
            // each node replay. Keep the previous replay visible to the edge
            // preparation above, then restore only the entries it could write.
            for (const ICFGNode* dirty : dirtyReplayNodes)
            {
                const auto previous = finalStates.find(dirty);
                if (previous == finalStates.end())
                    replay.abstractTrace_.erase(dirty);
                else
                    replay.abstractTrace_.insert_or_assign(dirty,
                                                          previous->second);
            }
            dirtyReplayNodes.clear();
            ++replayDirtyRestores;
            replayDirtyRestoreSeconds += secondsSince(resetStarted);
        }
        else
        {
            replay.abstractTrace_ = finalStates;
            ++replayMapCopies;
            replayMapCopySeconds += secondsSince(resetStarted);
            replayTracePrepared = true;
        }
        replay.abstractTrace_.insert_or_assign(node, incoming);
        if (transactionalBoxReplay)
            dirtyReplayNodes.push_back(node);
        for (const SVFStmt* statement : node->getSVFStmts())
        {
            if (SVFUtil::isa<RetICFGNode>(node) &&
                    SVFUtil::isa<RetPE>(statement))
                continue;
            replay.handleSVFStatement(statement);
        }
        replay.updateStateOnPhiGroupAtNode(node);
        if (const auto* call = SVFUtil::dyn_cast<CallICFGNode>(node))
        {
            if (replay.isExtCall(call))
            {
                if (!isDiagnosticOnlyExternal(call->getCalledFunction()))
                    replay.utils->handleExtAPI(call);
            }
            else if (Options::HandleRecur() == TOP &&
                     call->getCalledFunction() &&
                     replay.isRecursiveFun(call->getCalledFunction()))
            {
                replay.skipRecursionWithTop(call);
                if (transactionalBoxReplay)
                    dirtyReplayNodes.push_back(call->getRetICFGNode());
            }
            else if (!call->getCalledFunction())
            {
                bool hasConcreteCallee = false;
                if (replay.callGraph->hasIndCSCallees(call))
                {
                    for (const FunObjVar* callee :
                            replay.callGraph->getIndCSCallees(call))
                        hasConcreteCallee |= !callee->isDeclaration();
                }
                if (!hasConcreteCallee)
                {
                    const SVFVar* result =
                        call->getRetICFGNode()->getActualRet();
                    if (result && replay.getInterval(result, call).isBottom() &&
                            replay.getAddressSet(result, call).isBottom())
                        replay.updateInterval(result,
                                              replay.unknownInterval(result),
                                              call);
                }
            }
        }
        replay.finalizeAbstractState(node);
        State result = replay.state(node);
        // A full-sparse solver may materialize object values from independent
        // object routes at this point. Replay that route transfer before the
        // ordinary edge equation is compared with the reconstructed state.
        completePostReplayObjectRoutes(result, node);
        if (transactionalBoxReplay &&
                std::getenv("SVF_AE_POST_DIRTY_ASSERT") &&
                finalStates.size() <= 128)
        {
            const std::set<const ICFGNode*> allowed(
                dirtyReplayNodes.begin(), dirtyReplayNodes.end());
            for (const auto& [point, observed] : replay.abstractTrace_)
            {
                (void)observed;
                if (!allowed.count(point) && !finalStates.count(point))
                    throw std::logic_error(
                        "Post replay added a node outside its dirty set");
            }
            for (const auto& [point, expected] : finalStates)
            {
                if (allowed.count(point))
                    continue;
                const auto found = replay.abstractTrace_.find(point);
                if (found == replay.abstractTrace_.end() ||
                        found->second.isSubsetOf(expected) !=
                        SVF::CheckResult::True ||
                        expected.isSubsetOf(found->second) !=
                        SVF::CheckResult::True)
                    throw std::logic_error(
                        "Post replay wrote outside its dirty nodes");
            }
        }
        const auto normalizationStarted = std::chrono::steady_clock::now();
        const std::set<SVF::Variable> availableScalars =
            availability.at(node);
        ++normalizationSets;
        normalizationSetSeconds += secondsSince(normalizationStarted);
        normalizePostReplayState(result, availableScalars);
        ++replayNodes;
        replayNodeSeconds += secondsSince(replayStarted);
        if (replayNodes % 500 == 0)
            traceWork();
        return result;
    };

    const auto globalFinal = finalStates.find(global);
    semanticDiscriminator = "global:initial";
    if (globalFinal == finalStates.end())
    {
        addRecord("initial", 0, global->getId(), EquationStatus::Fail,
                  "global node has no final abstract state", "");
    }
    else
    {
        replay.abstractTrace_ = finalStates;
        replay.abstractTrace_.insert_or_assign(global, replay.topState());
        for (const SVFStmt* statement : global->getSVFStmts())
            replay.handleSVFStatement(statement);
        if (const auto* blackHole = SVFUtil::dyn_cast<ValVar>(
                                        replay.svfir->getGNode(PAG::getPAG()->getBlkPtr())))
            replay.updateValue(blackHole, SVF::Interval::top(),
                               replay.blackHoleAddressSet(), global);
        const FunObjVar* root = roots.front();
        const FunEntryICFGNode* rootEntry =
            replay.icfg->getFunEntryICFGNode(root);
        replay.initializeRootArguments(rootEntry, global);
        State replayedGlobal = replay.state(global);
        normalizePostReplayState(replayedGlobal, availability.at(global));
        const bool included = replayedGlobal.isSubsetOf(globalFinal->second) ==
                              SVF::CheckResult::True;
        if (!included)
            traceFailure("initial", replayedGlobal, globalFinal->second);
        addRecord("initial", 0, global->getId(),
                  included ? EquationStatus::Pass : EquationStatus::Fail,
                  included ? "initial state is covered"
                  : "final global state does not cover initialization",
                  "");

        if (included)
        {
            const State replayedEntry = replayNode(rootEntry, replayedGlobal);
            const auto entryFinal = finalStates.find(rootEntry);
            const bool entryIncluded =
                entryFinal != finalStates.end() &&
                replayedEntry.isSubsetOf(entryFinal->second) ==
                SVF::CheckResult::True;
            if (!entryIncluded && entryFinal != finalStates.end())
                traceFailure("entry", replayedEntry, entryFinal->second);
            semanticDiscriminator = "global:entry";
            addRecord(
                "entry", global->getId(), rootEntry->getId(),
                entryIncluded ? EquationStatus::Pass : EquationStatus::Fail,
                entryIncluded
                ? "entry transfer is covered"
                : "final entry state does not cover root initialization",
                "");
        }
    }

    // Check the synthetic summary edge as well as ordinary ICFG equations.
    // Replaying the havoc is idempotent; do not import an unexecuted exit or
    // apply RetPE from that exit to the summary's already-bound return value.
    for (const auto& [returnSite, call] : summaryReturns)
    {
        semanticDiscriminator = "recursive-summary";
        replay.abstractTrace_ = finalStates;
        replay.skipRecursionWithTop(call);
        State summarized = replay.state(returnSite);
        normalizePostReplayState(summarized, availability.at(returnSite));
        const bool included = summarized.isSubsetOf(finalStates.at(returnSite)) ==
                              SVF::CheckResult::True;
        if (!included)
            traceFailure("recursive-summary", summarized, finalStates.at(returnSite));
        addRecord("recursive-summary", call->getId(), returnSite->getId(),
                  included ? EquationStatus::Pass : EquationStatus::Fail,
                  included ? "recursive TOP summary is covered"
                  : "return state does not cover recursive TOP summary",
                  "");
    }
    // Summary replay above resets and mutates the trace directly. The first
    // ordinary edge must see that state during edge preparation, then perform
    // the original full reset immediately before its node replay.
    replayTracePrepared = false;
    dirtyReplayNodes.clear();

    std::vector<const ICFGEdge*> edges;
    for (auto nodeIterator = icfg->begin(); nodeIterator != icfg->end();
            ++nodeIterator)
    {
        for (const ICFGEdge* edge : nodeIterator->second->getOutEdges())
            edges.push_back(edge);
    }
    std::sort(edges.begin(), edges.end(),
              [](const ICFGEdge* left, const ICFGEdge* right)
    {
        return std::make_tuple(left->getSrcNode()->getId(),
                               left->getDstNode()->getId(),
                               left->getEdgeKind()) <
               std::make_tuple(right->getSrcNode()->getId(),
                               right->getDstNode()->getId(),
                               right->getEdgeKind());
    });

    for (const ICFGEdge* edge : edges)
    {
        if (!isEquationEdge(edge, finalStates))
            continue;
        const ICFGNode* source = edge->getSrcNode();
        const ICFGNode* target = edge->getDstNode();
        const auto* conditional = SVFUtil::dyn_cast<IntraCFGEdge>(edge);
        const std::string kind = edgeKind(edge);
        std::string discriminator =
            ":edge=" + std::to_string(edge->getEdgeKind());
        semanticDiscriminator = "edge=" + kind;
        if (conditional && conditional->getCondition())
        {
            if (source->getSemanticCondition().empty())
                throw std::runtime_error("AE_POST_IDENTITY: missing branch condition site");
            if (conditional->getSemanticBranch().empty())
                throw std::runtime_error("AE_POST_IDENTITY: missing IR branch label");
            semanticDiscriminator += ";condition=" + field(source->getSemanticCondition()) +
                                     ";label=" + field(conditional->getSemanticBranch());
        }
        if (conditional && conditional->getCondition())
            discriminator +=
                ":condition=" +
                std::to_string(conditional->getCondition()->getId()) +
                ":value=" +
                std::to_string(conditional->getSuccessorCondValue());
        // TOP recursion is represented by a conservative summary at the
        // caller.  Its body equations are intentionally absent from this
        // configured analysis and must not be mistaken for missing states.
        const bool summarizedRecursiveBody =
            Options::HandleRecur() == TOP &&
            ((source->getFun() && replay.isRecursiveFun(source->getFun())) ||
             (target->getFun() && replay.isRecursiveFun(target->getFun())));
        if (summarizedRecursiveBody)
        {
            addRecord(
                kind, source->getId(), target->getId(),
                EquationStatus::Unreachable,
                "recursive body is replaced by the configured top summary",
                discriminator);
            continue;
        }
        const auto sourceFinal = finalStates.find(source);
        if (sourceFinal == finalStates.end())
        {
            addRecord(kind, source->getId(), target->getId(),
                      EquationStatus::Unreachable,
                      "source has no final abstract state", discriminator);
            continue;
        }
        State incoming = sourceFinal->second;
        // Dense replay states have the same physical shape as dense solver
        // states. Semi-sparse finalStates are reconstructed with scalar
        // summaries that are absent from the propagated flow carrier; their
        // virtual caller-frame hook below already mirrors the sparse merge.
        if (Options::AESparsity() == AESparsity::Dense ||
                packSSAEnabled())
            replay.applyRelationalCallBoundary(incoming, edge, target);
        const auto targetAvailability = availability.bits.find(target);
        if (targetAvailability != availability.bits.end())
        {
            const auto targetInputStarted = std::chrono::steady_clock::now();
            std::set<SVF::Variable> targetInputs =
                availability.at(target);
            for (SVF::Variable definition : definedScalars(target, adapter_))
                targetInputs.erase(definition);
            ++targetInputSets;
            targetInputSeconds += secondsSince(targetInputStarted);
            preparePostReplayState(incoming, target, targetInputs);
        }
        if (const auto* ret = SVFUtil::dyn_cast<RetCFGEdge>(edge))
        {
            const CallICFGNode* call = ret->getCallSite();
            const auto callerFinal = finalStates.find(call);
            const auto callerAvailability = availability.bits.find(call);
            if (callerFinal != finalStates.end() &&
                    callerAvailability != availability.bits.end())
                restorePostReplayCallerFrame(
                    incoming, SVFUtil::cast<RetICFGNode>(target),
                    callerFinal->second, availability.at(call));
            replay.applyReturnEdgeTransfer(incoming, ret);
        }
        if (conditional && conditional->getCondition())
        {
            replay.assumeBranch(conditional, incoming);
            replay.collectBranchRefinement(conditional, incoming);
        }
        // D-009: the edge, not the phi node, executes the block's phis.
        replay.applyPhiEdgeTransfer(incoming, edge, target);
        if (incoming.isBottom())
        {
            addRecord(kind, source->getId(), target->getId(),
                      EquationStatus::Infeasible, "edge assumption is bottom",
                      discriminator);
            continue;
        }
        const auto targetFinal = finalStates.find(target);
        if (targetFinal == finalStates.end())
        {
            if (std::getenv("SVF_AE_TRACE_POST_FAILURE"))
                std::cerr << "AE Post failure missing target "
                          << source->getId() << ':' << target->getId()
                          << " incoming: " << incoming.toString() << '\n';
            addRecord(kind, source->getId(), target->getId(),
                      EquationStatus::Fail,
                      "feasible edge target has no final abstract state",
                      discriminator);
            continue;
        }
        const State replayed = replayNode(target, incoming);
        const bool included =
            replayed.isSubsetOf(targetFinal->second) == SVF::CheckResult::True;
        if (!included)
        {
            if (std::getenv("SVF_AE_TRACE_POST_FAILURE"))
            {
                std::cerr << "AE Post source node: " << source->toString()
                          << "\nAE Post target node: " << target->toString()
                          << '\n';
                for (const SVFStmt* statement : target->getSVFStmts())
                    std::cerr << "AE Post target statement: "
                              << statement->toString() << '\n';
            }
            traceFailure(kind + ":" + std::to_string(source->getId()) + ":" +
                         std::to_string(target->getId()),
                         replayed, targetFinal->second);
        }
        addRecord(kind, source->getId(), target->getId(),
                  included ? EquationStatus::Pass : EquationStatus::Fail,
                  included ? "replayed transfer is covered"
                  : "replayed transfer is not included in final state",
                  discriminator);
    }
    std::sort(records.begin(), records.end(),
              [](const EquationRecord& left, const EquationRecord& right)
    {
        return left.id < right.id;
    });
    traceWork();
    tracePhase("equations");
    writeReport(records);
    tracePhase("report");
    if (failed)
        throw std::runtime_error("AE Post check failed; see " +
                                 Options::AEPostCheckFile());
}

} // namespace SVF
