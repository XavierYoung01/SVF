//===- DuetPacking.cpp -- DUET dependency packing on the native IR --------===//
// SPDX-License-Identifier: AGPL-3.0-or-later
//
// DUET's inferFrames.ml:274–301 supplies the assignment, predicate and
// visibility rules. Events use native IR coordinates and Andersen points-to
// sets. Packs are grown in statement order when a finite width is requested.
#include "AE/Svfexe/DuetPacking.h"
#include "AE/Svfexe/SVFIRAdapter.h"
#include "AE/Svfexe/RelationalOptions.h"
#include "Graphs/ICFG.h"
#include "MemoryModel/PointerAnalysis.h"
#include "Graphs/PAG.h"
#include "Util/SVFUtil.h"

#include <algorithm>
#include <map>
#include <limits>
#include <numeric>
#include <set>
#include <vector>

using namespace SVF;

namespace
{
enum class Scope { Local, Global, Unknown };

struct Event
{
    std::map<Variable, Scope> variables;
    bool resolved = true;
    bool predicateTemporary = false;
};

bool isBoolean(const SVFVar* value)
{
    const auto* type = value && value->getType() ? SVFUtil::dyn_cast<SVFIntegerType>(value->getType()) : nullptr;
    return type && type->toString() == "i1";
}

const SVFStmt* uniqueDefinition(const SVFVar* value)
{
    if (!value || value->getInEdges().size() != 1)
        return nullptr;
    return *value->getInEdges().begin();
}

const SVFVar* extendedBoolean(const SVFVar* value)
{
    const auto* definition = uniqueDefinition(value);
    const auto* copy = definition ? SVFUtil::dyn_cast<CopyStmt>(definition) : nullptr;
    if (copy && (copy->isZext() || copy->isSext()) && isBoolean(copy->getRHSVar()))
        return copy->getRHSVar();
    return nullptr;
}

// Recover DUET's predicate uses (inferFrames.ml:287–299) from LLVM's
// integer encoding, including a zero test after inlining an assertion.
const SVFVar* predicate(const PAG& ir, const SVFVar* value)
{
    while (value && !ir.isSourceBoundValue(value->getId()))
    {
        if (const auto* operand = extendedBoolean(value))
        {
            value = operand;
            continue;
        }
        const auto* definition = uniqueDefinition(value);
        // translateCil.ml:288 negates Boolean predicates without changing
        // their variable sets or their And/Or split (core.ml:1066–1067).
        const auto* binary = definition ? SVFUtil::dyn_cast<BinaryOPStmt>(definition) : nullptr;
        if (binary && isBoolean(value) && binary->getOpcode() == BinaryOPStmt::Xor)
        {
            if (SVFUtil::isa<ConstIntValVar>(binary->getOpVar(0)))
            {
                value = binary->getOpVar(1);
                continue;
            }
            if (SVFUtil::isa<ConstIntValVar>(binary->getOpVar(1)))
            {
                value = binary->getOpVar(0);
                continue;
            }
        }
        const auto* cmp = definition ? SVFUtil::dyn_cast<CmpStmt>(definition) : nullptr;
        if (!cmp || (cmp->getPredicate() != CmpStmt::ICMP_EQ &&
                     cmp->getPredicate() != CmpStmt::ICMP_NE))
            break;
        const SVFVar* boolean = nullptr;
        for (unsigned index = 0; index < 2; ++index)
        {
            const auto* zero = SVFUtil::dyn_cast<ConstIntValVar>(cmp->getOpVar(index));
            if (!zero || !zero->getIntegerLiteral().fitsSigned64 || zero->getSExtValue() != 0)
                continue;
            const auto* other = cmp->getOpVar(1 - index);
            if (ir.isSourceBoundValue(other->getId()))
                return value;
            boolean = isBoolean(other) ? other : extendedBoolean(other);
            if (boolean)
                break;
        }
        if (!boolean)
            break;
        value = boolean;
    }
    return value;
}

// The address of a stack object stays inside its function.
bool isNonescapingStack(const BaseObjVar& base)
{
    std::vector<const SVFVar*> pending{&base};
    std::set<const SVFVar*> seen;
    while (!pending.empty())
    {
        const SVFVar* variable = pending.back();
        pending.pop_back();
        if (!seen.insert(variable).second)
            continue;
        for (const auto* use : variable->getOutEdges())
        {
            if (const auto* load = SVFUtil::dyn_cast<LoadStmt>(use))
                if (load->getRHSVar() == variable)
                    continue;
            if (const auto* store = SVFUtil::dyn_cast<StoreStmt>(use))
                if (store->getLHSVar() == variable && store->getRHSVar() != variable)
                    continue;
            if (const auto* assignment = SVFUtil::dyn_cast<AssignStmt>(use))
                if (assignment->getRHSVar() == variable && assignment->getLHSVar()->isPointer() &&
                        assignment->getLHSVar()->getFunction() == base.getFunction() &&
                        (SVFUtil::isa<AddrStmt>(use) || SVFUtil::isa<GepStmt>(use) ||
                         SVFUtil::isa<CopyStmt>(use)))
                {
                    pending.push_back(assignment->getLHSVar());
                    continue;
                }
            return false;
        }
    }
    return true;
}

class CappedUnion
{
public:
    explicit CappedUnion(std::size_t width) : width_(width) {}
    Variable find(Variable v)
    {
        auto it = parent_.find(v);
        if (it == parent_.end())
        {
            parent_.emplace(v, v);
            size_.emplace(v, 1);
            return v;
        }
        if (it->second == v)
            return v;
        const Variable root = find(it->second);
        parent_[v] = root;
        return root;
    }
    /// Merge unless the result would exceed the width; true if merged.
    bool merge(Variable a, Variable b, bool& refused)
    {
        Variable ra = find(a), rb = find(b);
        if (ra == rb)
            return false;
        if (size_[ra] + size_[rb] > width_)
        {
            refused = true;
            return false;
        }
        if (rb < ra)
            std::swap(ra, rb);
        parent_[rb] = ra;
        size_[ra] += size_[rb];
        return true;
    }
    RelationPacking packs()
    {
        std::map<Variable, std::vector<Variable>> groups;
        for (const auto& [v, p] : parent_)
        {
            (void)p;
            groups[find(v)].push_back(v);
        }
        RelationPacking result;
        for (auto& [root, members] : groups)
        {
            (void)root;
            if (members.size() < 2)
                continue;
            std::sort(members.begin(), members.end());
            result.push_back(std::move(members));
        }
        std::sort(result.begin(), result.end());
        return result;
    }

private:
    std::size_t width_;
    std::map<Variable, Variable> parent_;
    std::map<Variable, std::size_t> size_;
};
}

RelationPacking DuetPacking::pack(std::size_t width, bool closure) const
{
    statistics_ = {};
    CappedUnion packs(closure ? std::numeric_limits<std::size_t>::max() / 2 : std::max<std::size_t>(width, 1));
    std::map<const BaseObjVar*, Scope> objectScopes;
    const SVFStmt* current = nullptr;
    const auto addValue = [&](Event& event, const SVFVar* variable)
    {
        if (variable && SVFUtil::isa<ConstDataValVar>(variable))
            return;
        const auto* value = variable ? SVFUtil::dyn_cast<ValVar>(variable) : nullptr;
        // Closure relates numbers only; a comparison result (i1) links nothing.
        if (closure && value && isBoolean(value) && !RelationalOptions::ClosureBooleans())
            return;
        if (!value || value->isPointer() || !adapter_.contains(*value))
        {
            event.resolved = false;
            return;
        }
        event.variables.emplace(adapter_.variable(*value), value->getFunction() ? Scope::Local : Scope::Unknown);
    };
    const auto addContents = [&](Event& event, const ValVar* address)
    {
        const auto& targets = pointsTo_.getPts(address->getId());
        if (targets.empty() || targets.test(PAG::BlackHole))
            event.resolved = false;
        for (NodeID id : targets)
        {
            const auto* object = SVFUtil::dyn_cast<ObjVar>(ir_.getGNode(id));
            const auto* base = ir_.getBaseObject(id);
            if (!object || !base || id == PAG::BlackHole || object->isPointer() ||
                    base->isConstDataOrConstGlobal())
            {
                event.resolved = false;
                continue;
            }
            const auto [it, inserted] = objectScopes.try_emplace(base, Scope::Unknown);
            if (inserted)
            {
                if (base->isGlobalObj())
                    it->second = Scope::Global;
                else if (base->isStack() && isNonescapingStack(*base))
                    it->second = Scope::Local;
            }
            event.variables.emplace(adapter_.contentVariable(*object), it->second);
        }
    };
    const auto addGuardValue = [&](Event& event, const SVFVar* operand)
    {
        if (closure)
        {
            addValue(event, operand);
            return;
        }
        const auto* definition = uniqueDefinition(operand);
        const auto* load = definition ? SVFUtil::dyn_cast<LoadStmt>(definition) : nullptr;
        if (!load)
        {
            addValue(event, operand);
            if (definition && SVFUtil::isa<BinaryOPStmt>(definition) &&
                    !isBoolean(operand) && !ir_.isSourceBoundValue(operand->getId()))
                event.predicateTemporary = true;
            return;
        }

        // Keep the loaded SSA coordinate, using the target objects for its
        // visibility and points-to eligibility (inferFrames.ml:263–280).
        Event contents;
        addContents(contents, SVFUtil::cast<ValVar>(load->getRHSVar()));
        if (!contents.resolved || contents.variables.empty())
        {
            event.resolved = false;
            return;
        }
        const auto scope = contents.variables.begin()->second;
        if (!std::all_of(contents.variables.begin(), contents.variables.end(), [&](const auto& member)
        {
            return member.second == scope;
        }))
        {
            event.resolved = false;
            return;
        }
        const auto* value = SVFUtil::cast<ValVar>(operand);
        if (value->isPointer() || !adapter_.contains(*value))
        {
            event.resolved = false;
            return;
        }
        event.variables.emplace(adapter_.variable(*value), scope);
    };
    const auto submit = [&](const Event& event)
    {
        ++statistics_.events;
        const auto& variables = event.variables;
        // Closure: every dependency among known coordinates, whatever their scope.
        const bool eligible = closure ? variables.size() > 1 :
                              event.resolved && variables.size() > 1 &&
                              variables.size() == 2 &&
                              variables.begin()->second != Scope::Unknown &&
                              std::all_of(variables.begin(), variables.end(), [&](const auto& member)
        {
            return member.second == variables.begin()->second;
        });
        if (trace_ && variables.size() > 1)
        {
            TraceEvent record;
            record.statement = current;
            for (const auto& member : variables)
                record.variables.push_back(member.first);
            if (!eligible)
                record.reason = !event.resolved ? "unresolved" :
                                variables.size() > 2 ? "more-than-2-vars" :
                                variables.begin()->second == Scope::Unknown ? "unknown-scope" : "mixed-scope";
            trace_->push_back(std::move(record));
        }
        if (!eligible)
            return;
        ++statistics_.eligible;
        if (event.predicateTemporary)
            ++statistics_.predicateTemporaryEvents;
        bool refused = false;
        for (auto it = std::next(variables.begin()); it != variables.end(); ++it)
        {
            const bool merged = packs.merge(variables.begin()->first, it->first, refused);
            statistics_.merges += merged;
            if (event.predicateTemporary && merged)
                ++statistics_.predicateTemporaryMerges;
        }
        statistics_.refusedByWidth += refused;
    };
    const auto collectGuard = [&](const SVFVar* guard, bool directPredicate)
    {
        Event event;
        std::set<const SVFVar*> seen;
        std::vector<const SVFVar*> pending{guard};
        while (!pending.empty())
        {
            const SVFVar* value = directPredicate ? predicate(ir_, pending.back()) : pending.back();
            pending.pop_back();
            if (!value || !seen.insert(value).second)
                continue;
            if (!closure && ir_.isSourceBoundValue(value->getId()))
            {
                addGuardValue(event, value);
                continue;
            }
            bool expanded = false;
            for (const auto* definition : value->getInEdges())
            {
                if (const auto* cmp = SVFUtil::dyn_cast<CmpStmt>(definition))
                {
                    for (const auto* operand : cmp->getOpndVars())
                        addGuardValue(event, operand);
                    expanded = true;
                }
                if (const auto* binary = SVFUtil::dyn_cast<BinaryOPStmt>(definition))
                    if (isBoolean(value) && (binary->getOpcode() == BinaryOPStmt::And ||
                                             binary->getOpcode() == BinaryOPStmt::Or ||
                                             ((closure || directPredicate) &&
                                              binary->getOpcode() == BinaryOPStmt::Xor)))
                    {
                        for (const auto* operand : binary->getOpndVars())
                            pending.push_back(operand);
                        expanded = true;
                    }
            }
            if (!expanded)
                addGuardValue(event, value);
        }
        return event;
    };

    const auto submitGuard = [&](const SVFVar* guard, bool directPredicate)
    {
        std::vector<const SVFVar*> pending{guard};
        std::set<const SVFVar*> seen;
        while (!pending.empty())
        {
            const auto* value = directPredicate ? predicate(ir_, pending.back()) : pending.back();
            pending.pop_back();
            if (!seen.insert(value).second)
                continue;
            auto event = collectGuard(value, directPredicate);
            event.predicateTemporary &= directPredicate;
            // inferFrames.ml:287–295 first tries the whole predicate, then
            // descends into And/Or only when it exceeds the two-variable limit.
            if (!closure && event.variables.size() > 2 && isBoolean(value))
            {
                const auto* definition = uniqueDefinition(value);
                const auto* binary = definition ? SVFUtil::dyn_cast<BinaryOPStmt>(definition) : nullptr;
                if (binary && (binary->getOpcode() == BinaryOPStmt::And ||
                               binary->getOpcode() == BinaryOPStmt::Or))
                {
                    for (const auto* operand : binary->getOpndVars())
                        pending.push_back(operand);
                    continue;
                }
            }
            submit(event);
        }
    };

    std::vector<const SVFStmt*> statements;
    for (auto kind : {SVFStmt::BinaryOp, SVFStmt::UnaryOp, SVFStmt::Copy, SVFStmt::Phi,
                      SVFStmt::Select, SVFStmt::Call, SVFStmt::Ret, SVFStmt::Load,
                      SVFStmt::Store, SVFStmt::Branch, SVFStmt::Cmp})
    {
        if (kind == SVFStmt::Cmp && !closure)
            continue;
        const auto& group = const_cast<PAG&>(ir_).getSVFStmtSet(kind);
        statements.insert(statements.end(), group.begin(), group.end());
    }
    std::sort(statements.begin(), statements.end(), [](const auto* a, const auto* b)
    {
        return a->getEdgeID() < b->getEdgeID();
    });
    for (const auto* statement : statements)
    {
        current = statement;
        Event event;
        if (const auto* branch = SVFUtil::dyn_cast<BranchStmt>(statement))
        {
            if (branch->isConditional())
                submitGuard(branch->getCondition(), false);
            continue;
        }
        if (const auto* call = SVFUtil::dyn_cast<CallPE>(statement))
        {
            for (u32_t index = 0; index < call->getOpVarNum(); ++index)
            {
                Event binding;
                addValue(binding, call->getRes());
                addValue(binding, call->getOpVar(index));
                submit(binding);
            }
            continue;
        }
        if (const auto* phi = SVFUtil::dyn_cast<PhiStmt>(statement))
        {
            for (u32_t index = 0; index < phi->getOpVarNum(); ++index)
            {
                Event copy;
                addValue(copy, phi->getRes());
                addValue(copy, phi->getOpVar(index));
                submit(copy);
            }
            continue;
        }
        if (const auto* load = SVFUtil::dyn_cast<LoadStmt>(statement))
        {
            addValue(event, load->getLHSVar());
            addContents(event, SVFUtil::cast<ValVar>(load->getRHSVar()));
        }
        else if (const auto* store = SVFUtil::dyn_cast<StoreStmt>(statement))
        {
            addContents(event, SVFUtil::cast<ValVar>(store->getLHSVar()));
            const auto* rhs = store->getRHSVar();
            const auto& definitions = rhs->getInEdges();
            const auto* load = definitions.size() == 1 ? SVFUtil::dyn_cast<LoadStmt>(*definitions.begin()) : nullptr;
            const auto* loadNode = load ? load->getICFGNode() : nullptr;
            // An adjacent load-store pair is a content-to-content copy.
            if (loadNode && loadNode->getOutEdges().size() == 1 &&
                    (*loadNode->getOutEdges().begin())->getDstNode() == store->getICFGNode())
                addContents(event, SVFUtil::cast<ValVar>(load->getRHSVar()));
            else
                addValue(event, rhs);
        }
        else if (const auto* binary = closure ? SVFUtil::dyn_cast<BinaryOPStmt>(statement) : nullptr)
        {
            // D-036: only octagonal forms link, x = y +- c and x = y - z.
            const auto isConst = [](const SVFVar* v) { return SVFUtil::isa<ConstDataValVar>(v); };
            const auto* left = binary->getOpVar(0);
            const auto* right = binary->getOpVar(1);
            const auto op = binary->getOpcode();
            const bool octagonal = RelationalOptions::ClosureAllOps() ||
                                   (op == BinaryOPStmt::Add && (isConst(left) != isConst(right))) ||
                                   (op == BinaryOPStmt::Sub && !isConst(left));
            if (!octagonal)
                continue;
            addValue(event, binary->getRes());
            addValue(event, left);
            addValue(event, right);
        }
        else if (closure && !RelationalOptions::ClosureAllOps() && SVFUtil::isa<UnaryOPStmt>(statement))
            continue;
        else if (const auto* multi = SVFUtil::dyn_cast<MultiOpndStmt>(statement))
        {
            addValue(event, multi->getRes());
            for (const auto* operand : multi->getOpndVars())
                addValue(event, operand);
            if (const auto* select = SVFUtil::dyn_cast<SelectStmt>(statement))
                addValue(event, select->getCondition());
        }
        else if (const auto* unary = SVFUtil::dyn_cast<UnaryOPStmt>(statement))
        {
            addValue(event, unary->getRes());
            addValue(event, unary->getOpVar());
        }
        else if (const auto* assign = SVFUtil::dyn_cast<AssignStmt>(statement))
        {
            addValue(event, assign->getLHSVar());
            addValue(event, assign->getRHSVar());
        }
        submit(event);
    }
    current = nullptr;
    for (auto it = ir_.getICFG()->begin(); it != ir_.getICFG()->end(); ++it)
        if (const auto* call = SVFUtil::dyn_cast<CallICFGNode>(it->second))
            if (const auto* function = call->getCalledFunction(); function && call->arg_size() == 1)
            {
                const auto& name = function->getName();
                // translateCil.ml:427–439 maps these one-argument calls to
                // Assume/Assert, both handled by inferFrames.ml:297–299.
                if (name == "llvm.assume" || name == "__VERIFIER_assume" ||
                        (!closure && isDuetPredicateFunction(name)))
                    submitGuard(call->getArgument(0), !closure);
            }
    if (!closure)
        for (const auto id : ir_.getInlinedPredicateArguments())
            submitGuard(ir_.getValVar(id), true);
    return packs.packs();
}
