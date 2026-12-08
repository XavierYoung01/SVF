//===- NodeScalarReads.h -- The scalars a node's transfer reads ----------===//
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
// MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
// GNU Affero General Public License for more details.
//
// You should have received a copy of the GNU Affero General Public License
// along with this program.  If not, see <http://www.gnu.org/licenses/>.
//
//===----------------------------------------------------------------------===//
//
// One list of the scalar values an ICFG node's transfer functions and its
// predecessor merge read. The sparse component memo key
// (collectComponentScalarInputs) and the pre-scheduled runtime's read sets
// (preNodeSets) are both built from it, so the two cannot drift apart. Each read
// carries its kind, and a caller filters by kind: the key keeps only the
// activating site's actuals under the activating-site entry, and skips a
// callee's output its own component produces. Header-only, so the release
// interpreter and the pre-scheduled port include the same list.
//
//===----------------------------------------------------------------------===//

#ifndef SVF_AE_NODESCALARREADS_H
#define SVF_AE_NODESCALARREADS_H

#include "Graphs/ICFG.h"
#include "SVFValues/SVFStatements.h"

namespace SVF
{

/// Why a node reads a scalar.
enum class ScalarRead : unsigned char
{
    Operand,        ///< a source, an operand, a branch or select condition, a GEP offset
    EdgeCondition,  ///< a conditional incoming edge (phi feasibility, merge refinement): its condition,
                    ///< the compare's operands, the null-compared pointer, a backing load's pointer
    SiteActual,     ///< a CallPE actual, read through the call site passed with it
    CalleeOutput,   ///< a RetPE source: the callee's formal return
    StoreTarget,    ///< a store's pointer
    CallArgument,   ///< a call node's actual argument (external models read it)
    AllocationSize, ///< an AddrStmt's array-size factor
    ExitReturn,     ///< a function exit's formal return
    /// The EdgeCondition reads of a branch edge a memory route into the node
    /// starts from or passes (sparse routes: refineBranchMemory on the route's
    /// branch, isArmLive on each passed edge).
    RouteCondition,
    /// A library model's inputs beyond the operands. The hosted argv model at a
    /// load or GEP (hostedArgvContents, hostedArgvIndexBelowArgc): argc; for a
    /// load through a GEP, the GEP's base and offsets; for both, an offset's
    /// sign-extension source. The strlen bound at a strlen call: the base of
    /// the GEP that defines the string argument.
    ModelInput,
    CallTarget,     ///< an indirect call's function pointer (getCallee)
};

/// The pointer of the load behind a value, through one copy (as the branch
/// refinement's findBackingLoad), or null.
inline const SVFVar* scalarReadBackingLoadPointer(const SVFVar* var)
{
    if (!var || var->getInEdges().empty())
        return nullptr;
    const SVFStmt* definition = *var->getInEdges().begin();
    if (const auto* load = SVFUtil::dyn_cast<LoadStmt>(definition))
        return load->getRHSVar();
    if (const auto* copy = SVFUtil::dyn_cast<CopyStmt>(definition))
    {
        const SVFVar* source = copy->getRHSVar();
        if (!source->getInEdges().empty())
            if (const auto* load = SVFUtil::dyn_cast<LoadStmt>(*source->getInEdges().begin()))
                return load->getRHSVar();
    }
    return nullptr;
}

/// What testing and refining one conditional branch edge reads
/// (isBranchEdgeFeasibleAt, assumeBranch, collectBranchRefinement,
/// collectNullRefinement, collectSwitchRefinement): the condition, the
/// compare's operands, the null-compared pointer, and the pointer of the load
/// behind an operand or behind the condition (switch).
template <typename Hooks, typename Visit>
void forEachBranchEdgeRead(const IntraCFGEdge* edge, const Hooks& hooks, ScalarRead kind, Visit&& visit)
{
    const SVFVar* condition = edge ? edge->getCondition() : nullptr;
    if (!condition)
        return;
    visit(condition, kind, nullptr);
    if (const SVFVar* pointer = scalarReadBackingLoadPointer(condition))
        visit(pointer, kind, nullptr);
    if (condition->getInEdges().empty())
        return;
    const auto* cmp = SVFUtil::dyn_cast<CmpStmt>(*condition->getInEdges().begin());
    if (!cmp)
        return;
    for (u32_t index = 0; index < cmp->getOpVarNum(); ++index)
    {
        visit(cmp->getOpVar(index), kind, nullptr);
        if (const SVFVar* pointer = scalarReadBackingLoadPointer(cmp->getOpVar(index)))
            visit(pointer, kind, nullptr);
    }
    if (const SVFVar* pointer = hooks.nullCompared(*cmp))
        visit(pointer, kind, nullptr);
}

/// Calls visit(var, kind, site) for every scalar the node's transfer and its
/// predecessor merge read; site is the call node for SiteActual and null
/// otherwise. Hooks supplies what the list cannot see by itself:
///   hooks.nullCompared(cmp): the pointer a null comparison tests, or null
///     (AbstractInterpretation::nullComparisonOperand);
///   hooks.hostedArgc(): the hosted argv allocation's argc while that model is
///     on, else null;
///   hooks.forEachRouteBranchEdge(node, fn): fn(edge) for each branch edge a
///     memory route into node starts from or passes; nothing without routes.
template <typename Hooks, typename Visit>
void forEachScalarRead(ICFG& icfg, const ICFGNode* node, const Hooks& hooks, Visit&& visit)
{
    const SVFVar* argc = nullptr;
    bool argcAsked = false;
    // The hosted argv model at a load through a GEP, or at a GEP's detector.
    const auto modelInputs = [&](const GepStmt* gep, bool throughLoad)
    {
        if (!argcAsked)
        {
            argc = hooks.hostedArgc();
            argcAsked = true;
        }
        if (!argc)
            return;
        visit(argc, ScalarRead::ModelInput, nullptr);
        if (throughLoad)
            visit(gep->getRHSVar(), ScalarRead::ModelInput, nullptr);
        for (const auto& offset : gep->getOffsetVarAndGepTypePairVec())
        {
            if (!offset.first)
                continue;
            if (throughLoad)
                visit(offset.first, ScalarRead::ModelInput, nullptr);
            if (offset.first->getInEdges().size() == 1)
                if (const auto* cast = SVFUtil::dyn_cast<CopyStmt>(*offset.first->getInEdges().begin()))
                    if (cast->getCopyKind() == CopyStmt::SEXT)
                        visit(cast->getRHSVar(), ScalarRead::ModelInput, nullptr);
        }
    };
    for (const SVFStmt* statement : node->getSVFStmts())
    {
        if (const auto* branch = SVFUtil::dyn_cast<BranchStmt>(statement))
            visit(branch->getCondition(), ScalarRead::Operand, nullptr);
        else if (const auto* callPE = SVFUtil::dyn_cast<CallPE>(statement))
        {
            for (u32_t index = 0; index < callPE->getOpVarNum(); ++index)
                visit(callPE->getOpVar(index), ScalarRead::SiteActual, callPE->getOpCallICFGNode(index));
        }
        else if (const auto* multi = SVFUtil::dyn_cast<MultiOpndStmt>(statement))
        {
            for (u32_t index = 0; index < multi->getOpVarNum(); ++index)
                visit(multi->getOpVar(index), ScalarRead::Operand, nullptr);
            if (const auto* select = SVFUtil::dyn_cast<SelectStmt>(statement))
                visit(select->getCondition(), ScalarRead::Operand, nullptr);
            else if (const auto* phi = SVFUtil::dyn_cast<PhiStmt>(statement))
                // updateStateOnPhi drops an operand whose edge
                // isBranchEdgeFeasibleAt finds infeasible.
                for (u32_t index = 0; index < phi->getOpVarNum(); ++index)
                {
                    const ICFGEdge* edge = icfg.getICFGEdge(phi->getOpICFGNode(index), node, ICFGEdge::IntraCF);
                    forEachBranchEdgeRead(edge ? SVFUtil::dyn_cast<IntraCFGEdge>(edge) : nullptr, hooks,
                                          ScalarRead::EdgeCondition, visit);
                }
        }
        else if (SVFUtil::isa<RetPE>(statement))
            visit(statement->getSrcNode(), ScalarRead::CalleeOutput, nullptr);
        else
            visit(statement->getSrcNode(), ScalarRead::Operand, nullptr);

        if (const auto* store = SVFUtil::dyn_cast<StoreStmt>(statement))
            visit(store->getDstNode(), ScalarRead::StoreTarget, nullptr);
        if (const auto* gep = SVFUtil::dyn_cast<GepStmt>(statement))
        {
            for (const auto& offset : gep->getOffsetVarAndGepTypePairVec())
                visit(offset.first, ScalarRead::Operand, nullptr);
            modelInputs(gep, false);
        }
        if (const auto* load = SVFUtil::dyn_cast<LoadStmt>(statement))
        {
            const SVFVar* pointer = load->getRHSVar();
            if (pointer->getInEdges().size() == 1)
                if (const auto* gep = SVFUtil::dyn_cast<GepStmt>(*pointer->getInEdges().begin()))
                    modelInputs(gep, true);
        }
        if (const auto* address = SVFUtil::dyn_cast<AddrStmt>(statement))
            for (const auto* factor : address->getArrSize())
                visit(factor, ScalarRead::AllocationSize, nullptr);
    }
    // Merging into the node refines each conditional incoming edge, and with
    // sparse routes each branch edge a route into it starts from or passes
    // (Reviewer #3076 a).
    for (const ICFGEdge* edge : node->getInEdges())
        forEachBranchEdgeRead(SVFUtil::dyn_cast<IntraCFGEdge>(edge), hooks, ScalarRead::EdgeCondition, visit);
    hooks.forEachRouteBranchEdge(node, [&](const IntraCFGEdge* edge)
    {
        forEachBranchEdgeRead(edge, hooks, ScalarRead::RouteCondition, visit);
    });
    if (const auto* call = SVFUtil::dyn_cast<CallICFGNode>(node))
    {
        for (const SVFVar* argument : call->getActualParms())
            visit(argument, ScalarRead::CallArgument, nullptr);
        if (call->isIndirectCall() && call->getIndFunPtr())
            visit(call->getIndFunPtr(), ScalarRead::CallTarget, nullptr);
        // The strlen bound (checkedStrlenCap, in the strlen model and its
        // detector) reads the base of a GEP that defines the string argument.
        const FunObjVar* callee = call->getCalledFunction();
        if (callee && callee->getName() == "strlen" && call->arg_size() >= 1)
        {
            const SVFVar* string = call->getArgument(0);
            if (string && string->getInEdges().size() == 1)
                if (const auto* gep = SVFUtil::dyn_cast<GepStmt>(*string->getInEdges().begin()))
                    visit(gep->getRHSVar(), ScalarRead::ModelInput, nullptr);
        }
    }
    else if (const auto* exit = SVFUtil::dyn_cast<FunExitICFGNode>(node))
        if (exit->getFormalRet())
            visit(exit->getFormalRet(), ScalarRead::ExitReturn, nullptr);
}

} // namespace SVF

#endif // SVF_AE_NODESCALARREADS_H
