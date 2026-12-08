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
// One list of the scalar values an ICFG node's transfer functions read. The
// sparse component memo key (collectComponentScalarInputs) and the
// pre-scheduled runtime's read sets (preNodeSets) are both built from it, so
// the two cannot drift apart. Each read carries its kind, and a caller filters
// by kind: the key keeps only the activating site's actuals under the
// activating-site entry, and skips a callee's output its own component
// produces. Header-only, so the release interpreter can include it unchanged.
//
//===----------------------------------------------------------------------===//

#ifndef SVF_AE_NODESCALARREADS_H
#define SVF_AE_NODESCALARREADS_H

#include "Graphs/ICFG.h"
#include "SVFValues/SVFStatements.h"

namespace SVF
{

/// Why a node's transfer reads a scalar.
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
};

/// Calls visit(var, kind, site) for every scalar node's transfer reads; site is
/// the call node for SiteActual and null otherwise. nullCompared(cmp) names the
/// pointer a null comparison tests, or null (AbstractInterpretation::
/// nullComparisonOperand): a phi's edge test reads that pointer's addresses.
template <typename NullCompared, typename Visit>
void forEachScalarRead(ICFG& icfg, const ICFGNode* node, NullCompared&& nullCompared, Visit&& visit)
{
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
                    const auto* intra = edge ? SVFUtil::dyn_cast<IntraCFGEdge>(edge) : nullptr;
                    const SVFVar* condition = intra ? intra->getCondition() : nullptr;
                    if (!condition)
                        continue;
                    visit(condition, ScalarRead::EdgeCondition, nullptr);
                    if (!condition->getInEdges().empty())
                        if (const auto* cmp = SVFUtil::dyn_cast<CmpStmt>(*condition->getInEdges().begin()))
                            if (const SVFVar* pointer = nullCompared(*cmp))
                                visit(pointer, ScalarRead::EdgeCondition, nullptr);
                }
        }
        else if (SVFUtil::isa<RetPE>(statement))
            visit(statement->getSrcNode(), ScalarRead::CalleeOutput, nullptr);
        else
            visit(statement->getSrcNode(), ScalarRead::Operand, nullptr);

        if (const auto* store = SVFUtil::dyn_cast<StoreStmt>(statement))
            visit(store->getDstNode(), ScalarRead::StoreTarget, nullptr);
        if (const auto* gep = SVFUtil::dyn_cast<GepStmt>(statement))
            for (const auto& offset : gep->getOffsetVarAndGepTypePairVec())
                visit(offset.first, ScalarRead::Operand, nullptr);
        if (const auto* address = SVFUtil::dyn_cast<AddrStmt>(statement))
            for (const auto* factor : address->getArrSize())
                visit(factor, ScalarRead::AllocationSize, nullptr);
    }
    // Merging into the node refines each conditional incoming edge
    // (assumeBranch, collectBranchRefinement, collectNullRefinement): it reads
    // the condition, the compare's operands at the predecessor, the
    // null-compared pointer, and the pointer of the load behind an operand (one
    // copy hop) or behind the condition (switch). Reviewer #3076 (a).
    const auto backingLoadPointer = [](const SVFVar* var) -> const SVFVar*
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
    };
    for (const ICFGEdge* edge : node->getInEdges())
    {
        const auto* intra = SVFUtil::dyn_cast<IntraCFGEdge>(edge);
        const SVFVar* condition = intra ? intra->getCondition() : nullptr;
        if (!condition)
            continue;
        visit(condition, ScalarRead::EdgeCondition, nullptr);
        if (const SVFVar* pointer = backingLoadPointer(condition))
            visit(pointer, ScalarRead::EdgeCondition, nullptr);
        if (condition->getInEdges().empty())
            continue;
        const auto* cmp = SVFUtil::dyn_cast<CmpStmt>(*condition->getInEdges().begin());
        if (!cmp)
            continue;
        for (u32_t index = 0; index < cmp->getOpVarNum(); ++index)
        {
            visit(cmp->getOpVar(index), ScalarRead::EdgeCondition, nullptr);
            if (const SVFVar* pointer = backingLoadPointer(cmp->getOpVar(index)))
                visit(pointer, ScalarRead::EdgeCondition, nullptr);
        }
        if (const SVFVar* pointer = nullCompared(*cmp))
            visit(pointer, ScalarRead::EdgeCondition, nullptr);
    }
    if (const auto* call = SVFUtil::dyn_cast<CallICFGNode>(node))
        for (const SVFVar* argument : call->getActualParms())
            visit(argument, ScalarRead::CallArgument, nullptr);
    else if (const auto* exit = SVFUtil::dyn_cast<FunExitICFGNode>(node))
        if (exit->getFormalRet())
            visit(exit->getFormalRet(), ScalarRead::ExitReturn, nullptr);
}

} // namespace SVF

#endif // SVF_AE_NODESCALARREADS_H
