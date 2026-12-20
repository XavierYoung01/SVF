//===- DetStaticDump.cpp -- static id maps for the determinism check -------//
//
// See DetStaticDump.h. Sections (one header line "## <name>" each):
//   pag-nodes   id kind name function [base offset for field objects]
//   pag-edges   per node, out-edges as stored: edge-id kind flag src dst icfg
//   icfg-nodes  id kind function
//   icfg-edges  per node, out-edges as stored: kind flag src dst callsite
//   callgraph   nodes (id function), edges as stored, call-site id table,
//               indirect call map (call node -> callee ids, sorted)
//   cg-scc      function id -> representative
//   pts         pointer id -> points-to set (non-empty only)
//   svfg-nodes  id kind icfg value/stmt [MR id, version, pts]
//   svfg-edges  per node, out-edges as stored: kind flag src dst [csid] [pts]
//   wto         per function (sorted by id), the component tree by ICFG ids
//   routes      SparseObjGraph::toString, then per ICFG node its route
//               inputs in stored order: source node, source ICFG, bases,
//               and arrivals (direct and per passed branch edge, sorted)
//
//===----------------------------------------------------------------------===//

#include "AE/Svfexe/DetStaticDump.h"
#include "AE/Core/ICFGWTO.h"
#include "AE/Svfexe/AEWTO.h"
#include "Graphs/CallGraph.h"
#include "Graphs/ICFG.h"
#include "Graphs/PAG.h"
#include "Graphs/SVFG.h"
#include "Graphs/SparseObjGraph.h"
#include "WPA/Andersen.h"

#include <algorithm>
#include <fstream>
#include <vector>

using namespace SVF;

namespace
{
std::string funName(const FunObjVar* fun)
{
    return fun ? fun->getName() : std::string("-");
}

void writeBS(std::ofstream& out, const NodeBS& bs)
{
    out << '{';
    bool first = true;
    for (NodeID id : bs)
    {
        out << (first ? "" : ",") << id;
        first = false;
    }
    out << '}';
}

void writeWTO(std::ofstream& out, const ICFGWTOComp* comp, unsigned depth)
{
    if (const auto* single = SVFUtil::dyn_cast<ICFGSingletonWTO>(comp))
    {
        out << ' ' << single->getICFGNode()->getId();
        return;
    }
    const auto* cycle = SVFUtil::cast<ICFGCycleWTO>(comp);
    out << " (" << cycle->head()->getICFGNode()->getId();
    for (const ICFGWTOComp* inner : cycle->getWTOComponents())
        writeWTO(out, inner, depth + 1);
    out << ')';
}

const MRVer* mrVerOf(const VFGNode* node)
{
    if (const auto* n = SVFUtil::dyn_cast<FormalINSVFGNode>(node))
        return n->getMRVer();
    if (const auto* n = SVFUtil::dyn_cast<FormalOUTSVFGNode>(node))
        return n->getMRVer();
    if (const auto* n = SVFUtil::dyn_cast<ActualINSVFGNode>(node))
        return n->getMRVer();
    if (const auto* n = SVFUtil::dyn_cast<ActualOUTSVFGNode>(node))
        return n->getMRVer();
    if (const auto* n = SVFUtil::dyn_cast<MSSAPHISVFGNode>(node))
        return n->getResVer();
    return nullptr;
}
} // namespace

void SVF::detStaticDump(const std::string& file, PAG& pag, ICFG& icfg, AEWTO& pre,
                        const SVFG& svfg, const SparseObjGraph* routes)
{
    std::ofstream out(file);
    if (!out)
    {
        SVFUtil::errs() << "AE_DET_STATIC_DUMP error: cannot write " << file << '\n';
        return;
    }

    out << "## pag-nodes\n";
    for (const auto& [id, node] : pag)
    {
        out << id << ' ' << node->getNodeKind() << ' ' << node->getName() << " fun=" << funName(node->getFunction());
        if (const auto* gep = SVFUtil::dyn_cast<GepObjVar>(node))
            out << " base=" << gep->getBaseNode() << " off=" << gep->getConstantFieldIdx();
        out << '\n';
    }
    out << "## pag-edges\n";
    for (const auto& [id, node] : pag)
        for (const SVFStmt* edge : node->getOutEdges())
            out << edge->getEdgeID() << ' ' << edge->getEdgeKind() << ' ' << edge->getEdgeKindWithoutMask() << ' '
                << edge->getSrcID() << ' ' << edge->getDstID() << " icfg="
                << (edge->getICFGNode() ? std::to_string(edge->getICFGNode()->getId()) : std::string("-")) << '\n';

    // CallPE operands as a sorted set (formal, actual, call node): AE joins
    // over all of them, so only the set must be canonical.
    out << "## callpe\n";
    {
        std::vector<std::pair<NodeID, std::vector<std::pair<NodeID, NodeID>>>> pes;
        for (const SVFStmt* stmt : pag.getSVFStmtSet(SVFStmt::Call))
        {
            const auto* callPE = SVFUtil::cast<CallPE>(stmt);
            std::vector<std::pair<NodeID, NodeID>> ops;
            for (u32_t i = 0; i < callPE->getOpVarNum(); ++i)
                ops.emplace_back(callPE->getOpVar(i)->getId(), callPE->getOpCallICFGNode(i)->getId());
            std::sort(ops.begin(), ops.end());
            pes.emplace_back(callPE->getRes()->getId(), std::move(ops));
        }
        std::sort(pes.begin(), pes.end());
        for (const auto& [formal, ops] : pes)
        {
            out << formal << ':';
            for (const auto& [var, cs] : ops)
                out << ' ' << var << '@' << cs;
            out << '\n';
        }
    }
    out << "## icfg-nodes\n";
    // Each node's statement list in stored order (AE transfers walk it), as
    // kind:src>dst; a CallPE as kind:>dst, since its graph source is the
    // operand of whichever caller was added first.
    for (const auto& [id, node] : icfg)
    {
        out << id << ' ' << node->getNodeKind() << ' ' << funName(node->getFun()) << " stmts=";
        for (const SVFStmt* stmt : node->getSVFStmts())
        {
            out << stmt->getEdgeKind() << ':';
            if (!SVFUtil::isa<CallPE>(stmt))
                out << stmt->getSrcID();
            out << '>' << stmt->getDstID() << ',';
        }
        out << '\n';
    }
    out << "## icfg-edges\n";
    for (const auto& [id, node] : icfg)
        for (const ICFGEdge* edge : node->getOutEdges())
        {
            out << edge->getEdgeKind() << ' ' << edge->getEdgeKindWithoutMask() << ' ' << edge->getSrcID() << ' '
                << edge->getDstID();
            if (const auto* call = SVFUtil::dyn_cast<CallCFGEdge>(edge))
                out << " cs=" << call->getCallSite()->getId();
            else if (const auto* ret = SVFUtil::dyn_cast<RetCFGEdge>(edge))
                out << " cs=" << ret->getCallSite()->getId();
            out << '\n';
        }

    AndersenWaveDiff* pta = pre.getPointerAnalysis();
    CallGraph* cg = pta->getCallGraph();
    out << "## callgraph\n";
    for (const auto& [id, node] : *cg)
        out << "node " << id << ' ' << funName(node->getFunction()) << " fid=" << node->getFunction()->getId() << '\n';
    for (const auto& [id, node] : *cg)
        for (const CallGraphEdge* edge : node->getOutEdges())
        {
            out << "edge " << edge->getEdgeKindWithoutMask() << ' ' << edge->getSrcID() << ' ' << edge->getDstID()
                << " csid=" << edge->getCallSiteID();
            for (const auto* set : {&edge->getDirectCalls(), &edge->getIndirectCalls()})
            {
                std::vector<NodeID> ids;
                for (const CallICFGNode* call : *set)
                    ids.push_back(call->getId());
                std::sort(ids.begin(), ids.end());
                out << (set == &edge->getDirectCalls() ? " direct=" : " indirect=");
                for (NodeID c : ids)
                    out << c << ',';
            }
            out << '\n';
        }
    for (CallSiteID cs = 1; cs < cg->getTotalCallSiteNumber(); ++cs)
    {
        const auto& pair = cg->getCallSitePair(cs);
        out << "csid " << cs << ' ' << pair.first->getId() << ' ' << pair.second->getId() << '\n';
    }
    {
        std::vector<std::pair<NodeID, std::vector<NodeID>>> ind;
        for (const auto& [call, callees] : cg->getIndCallMap())
        {
            std::vector<NodeID> ids;
            for (const FunObjVar* f : callees)
                ids.push_back(f->getId());
            std::sort(ids.begin(), ids.end());
            ind.emplace_back(call->getId(), std::move(ids));
        }
        std::sort(ind.begin(), ind.end());
        for (const auto& [call, ids] : ind)
        {
            out << "indcall " << call;
            for (NodeID f : ids)
                out << ' ' << f;
            out << '\n';
        }
    }

    out << "## cg-scc\n";
    for (const auto& [id, node] : *cg)
        out << id << ' ' << pre.getCallGraphSCC()->repNode(id) << '\n';

    out << "## pts\n";
    for (const auto& [id, node] : pag)
    {
        const PointsTo& pts = pta->getPts(id);
        if (pts.empty())
            continue;
        out << id << " {";
        bool first = true;
        for (NodeID o : pts)
        {
            out << (first ? "" : ",") << o;
            first = false;
        }
        out << "}\n";
    }

    out << "## svfg-nodes\n";
    for (const auto& [id, node] : svfg)
    {
        out << id << ' ' << node->getNodeKind() << " icfg="
            << (node->getICFGNode() ? std::to_string(node->getICFGNode()->getId()) : std::string("-"));
        if (const auto* stmt = SVFUtil::dyn_cast<StmtVFGNode>(node))
            out << " stmt=" << stmt->getSVFStmt()->getEdgeID();
        else if (const SVFVar* value = node->getValue())
            out << " value=" << value->getId();
        if (const auto* mr = SVFUtil::dyn_cast<MRSVFGNode>(node))
        {
            if (const MRVer* ver = mrVerOf(node))
                out << " mr=" << ver->getMR()->getMRID() << " ver=" << ver->getSSAVersion();
            out << " pts=";
            writeBS(out, mr->getPointsTo());
        }
        out << '\n';
    }
    out << "## svfg-edges\n";
    for (const auto& [id, node] : svfg)
        for (const VFGEdge* edge : node->getOutEdges())
        {
            out << edge->getEdgeKind() << ' ' << edge->getEdgeKindWithoutMask() << ' ' << edge->getSrcID() << ' '
                << edge->getDstID();
            if (const auto* e = SVFUtil::dyn_cast<CallDirSVFGEdge>(edge))
                out << " cs=" << e->getCallSiteId();
            else if (const auto* e = SVFUtil::dyn_cast<RetDirSVFGEdge>(edge))
                out << " cs=" << e->getCallSiteId();
            else if (const auto* e = SVFUtil::dyn_cast<CallIndSVFGEdge>(edge))
                out << " cs=" << e->getCallSiteId();
            else if (const auto* e = SVFUtil::dyn_cast<RetIndSVFGEdge>(edge))
                out << " cs=" << e->getCallSiteId();
            if (const auto* ind = SVFUtil::dyn_cast<IndirectSVFGEdge>(edge))
            {
                out << " pts=";
                writeBS(out, ind->getPointsTo());
            }
            out << '\n';
        }

    out << "## wto\n";
    {
        std::vector<std::pair<NodeID, const ICFGWTO*>> wtos;
        for (const auto& [fun, wto] : pre.getFuncToWTO())
            wtos.emplace_back(fun->getId(), wto);
        std::sort(wtos.begin(), wtos.end(),
                  [](const auto& a, const auto& b)
        {
            return a.first < b.first;
        });
        for (const auto& [fid, wto] : wtos)
        {
            out << "fun " << fid << ':';
            for (const ICFGWTOComp* comp : wto->getWTOComponents())
                writeWTO(out, comp, 0);
            out << '\n';
        }
    }

    if (routes)
    {
        out << "## routes\n" << routes->toString() << '\n';
        out << "## route-inputs\n";
        for (const auto& [id, node] : icfg)
        {
            const auto& inputs = routes->getInputs(node);
            if (inputs.empty())
                continue;
            out << "at " << id << '\n';
            for (const SparseObjEdge* edge : inputs)
            {
                const SparseObjNode* src = edge->getSrcNode();
                out << "  from " << edge->getSrcID() << " icfg=" << src->getICFGNode()->getId();
                if (src->branch)
                    out << " branch=" << src->branch->getSrcID() << "->" << src->branch->getDstID();
                out << " bases=";
                writeBS(out, edge->getBases());
                if (const auto* arr = routes->getArrivals(edge))
                {
                    out << " direct=";
                    writeBS(out, arr->direct);
                    std::vector<std::pair<std::pair<NodeID, NodeID>, const NodeBS*>> passed;
                    for (const auto& [branch, bs] : arr->passed)
                        passed.push_back({{branch->getSrcID(), branch->getDstID()}, &bs});
                    std::sort(passed.begin(), passed.end(),
                              [](const auto& a, const auto& b)
                    {
                        return a.first < b.first;
                    });
                    for (const auto& [key, bs] : passed)
                    {
                        out << " passed" << key.first << "->" << key.second << '=';
                        writeBS(out, *bs);
                    }
                }
                out << '\n';
            }
        }
    }
    SVFUtil::errs() << "AE_DET_STATIC_DUMP wrote " << file << '\n';
}
