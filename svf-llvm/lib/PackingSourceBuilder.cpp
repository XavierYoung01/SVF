//===- PackingSourceBuilder.cpp -- Recover source events from LLVM --------===//
// SPDX-License-Identifier: AGPL-3.0-or-later
#include "SVF-LLVM/PackingSourceBuilder.h"
#include "SVF-LLVM/LLVMModule.h"
#include "AE/Svfexe/SVFIRAdapter.h"
#include "Graphs/ICFG.h"
#include "Graphs/PAG.h"
#include "MemoryModel/PointerAnalysis.h"
#include "Util/SVFUtil.h"
#include <llvm/IR/DebugInfo.h>
#include <llvm/IR/DebugInfoMetadata.h>
#include <llvm/IR/DebugProgramInstruction.h>
#include <llvm/IR/IntrinsicInst.h>
#include <llvm/IR/Instructions.h>

using namespace SVF;

namespace
{
struct Expression
{
    std::set<Variable> variables;
    std::optional<LinearExpression> linear;
    bool recovered = true;
};

class PackingSourceBuilder
{
public:
    PackingSourceBuilder(LLVMModuleSet& modules, PointerAnalysis& pointsTo)
        : modules_(modules), pointsTo_(pointsTo), adapter_(*PAG::getPAG()) {}

    PackingSource build()
    {
        for (u32_t i = 0; i < modules_.getModuleNum(); ++i)
            for (auto& global : modules_.getModule(i)->globals())
            {
                llvm::SmallVector<llvm::DIGlobalVariableExpression*, 1> metadata;
                global.getDebugInfo(metadata);
                if (metadata.size() == 1 && metadata.front()->getExpression()->getNumElements() == 0 &&
                        !metadata.front()->getVariable()->getName().empty())
                {
                    declare(global, metadata.front()->getVariable()->getName().str(),
                            global.getValueType(), !global.isThreadLocal());
                    if (const auto target = object(global))
                        if (const auto* value = llvm::dyn_cast_or_null<llvm::ConstantInt>(
                                                    global.hasInitializer() ? global.getInitializer() : nullptr))
                            source_.writes[PAG::getPAG()->getICFG()->getGlobalICFGNode()].push_back(
                        {{*target}, {}, integer(*value)});
                }
            }

        forEachInstruction([&](llvm::Instruction& instruction)
        {
            auto* object = llvm::dyn_cast<llvm::AllocaInst>(&instruction);
            if (!object)
                return;
            const auto declarations = llvm::findDVRDeclares(object);
            const auto intrinsics = llvm::findDbgDeclares(object);
            if (declarations.size() + intrinsics.size() != 1)
                return;
            const auto* variable = declarations.empty() ? intrinsics.front()->getVariable()
                                   : declarations.front()->getVariable();
            const auto* expression = declarations.empty() ? intrinsics.front()->getExpression()
                                     : declarations.front()->getExpression();
            if (expression->getNumElements() != 0 || variable->isArtificial())
                return;
            declare(*object, object->getFunction()->getName().str() + "::" + variable->getName().str(),
                    object->getAllocatedType(), false);
            if (variable->getArg())
                formals_.emplace(object, variable->getArg() - 1);
        });

        forEachInstruction([&](llvm::Instruction& instruction)
        {
            if (!modules_.hasICFGNode(&instruction))
                return;
            if (const auto* store = llvm::dyn_cast<llvm::StoreInst>(&instruction))
                assignment(*store);
            else if (const auto* branch = llvm::dyn_cast<llvm::BranchInst>(&instruction))
            {
                if (branch->isConditional())
                    assume(*branch, branch->getCondition());
            }
            else if (const auto* call = llvm::dyn_cast<llvm::CallBase>(&instruction))
                callEvent(*call);
            else if (const auto* gep = llvm::dyn_cast<llvm::GetElementPtrInst>(&instruction))
                bufferQuery(*gep);
            else if (llvm::isa<llvm::PHINode>(instruction))
                ++source_.omissions["phi_without_source_assignment"];
            else if (const auto* switchInst = llvm::dyn_cast<llvm::SwitchInst>(&instruction))
                assume(*switchInst, switchInst->getCondition());
        });
        finishBranchAssumes();
        return std::move(source_);
    }

private:
    template <class Visit>
    void forEachInstruction(Visit visit)
    {
        for (u32_t i = 0; i < modules_.getModuleNum(); ++i)
        {
            auto* module = modules_.getModule(i);
            for (auto& function : *module)
                for (auto& block : function)
                    for (auto& instruction : block)
                        visit(instruction);
        }
    }

    void declare(llvm::Value& address, std::string name, llvm::Type* type, bool global)
    {
        const auto id = modules_.objSyms().find(&address);
        if (id == modules_.objSyms().end())
            return;
        const auto* object = PAG::getPAG()->getObjVar(id->second);
        if (!object)
            return;
        const auto variable = adapter_.contentVariable(*object);
        objects_.emplace(&address, variable);
        sourceObjects_.emplace(id->second, variable);
        source_.symbols.emplace(variable, PackingSource::Symbol{std::move(name), global, type->isIntegerTy()});
    }

    std::optional<Variable> object(const llvm::Value& pointer) const
    {
        const auto it = objects_.find(pointer.stripPointerCasts());
        return it == objects_.end() ? std::nullopt : std::optional<Variable>(it->second);
    }

    std::optional<std::set<Variable>> targets(const llvm::Value& pointer)
    {
        if (const auto direct = object(pointer))
            return std::set<Variable> {*direct};
        if (!modules_.hasValueNode(&pointer))
            return std::nullopt;
        const auto& aliases = pointsTo_.getPts(modules_.getValueNode(&pointer));
        if (aliases.empty())
            return std::nullopt;
        std::set<Variable> result;
        for (NodeID id : aliases)
        {
            const auto source = sourceObjects_.find(id);
            if (source == sourceObjects_.end())
                return std::nullopt;
            result.insert(source->second);
        }
        return result;
    }

    static bool privateVolatileLoad(const llvm::LoadInst& read)
    {
        const auto* storage = llvm::dyn_cast<llvm::AllocaInst>(read.getPointerOperand());
        if (!storage)
            return false;
        for (const auto* user : storage->users())
        {
            if (const auto* load = llvm::dyn_cast<llvm::LoadInst>(user))
                if (load->getPointerOperand() == storage)
                    continue;
            if (const auto* store = llvm::dyn_cast<llvm::StoreInst>(user))
                if (store->getPointerOperand() == storage && store->getValueOperand() != storage)
                    continue;
            return false;
        }
        return true;
    }

    static bool unchanged(const llvm::Instruction& read, const llvm::Instruction& event)
    {
        if (read.getParent() != event.getParent() || !read.comesBefore(&event))
            return false;
        for (const auto* between = read.getNextNode(); between != &event; between = between->getNextNode())
            if (between->mayWriteToMemory())
                return false;
        return true;
    }

    Expression expression(const llvm::Value& value, const llvm::Instruction& event)
    {
        const auto found = expressions_.find(&value);
        if (found != expressions_.end())
            return found->second;
        auto result = expressionImpl(value, event);
        expressions_.emplace(&value, result);
        return result;
    }

    static LinearExpression integer(const llvm::ConstantInt& number)
    {
        llvm::SmallString<32> decimal;
        number.getValue().toStringSigned(decimal);
        return LinearExpression(Rational(decimal.str().str()));
    }

    Expression expressionImpl(const llvm::Value& value, const llvm::Instruction& event)
    {
        if (const auto* number = llvm::dyn_cast<llvm::ConstantInt>(&value))
            return {{}, integer(*number), true};
        if (llvm::isa<llvm::Constant>(value))
            return {};
        if (const auto* load = llvm::dyn_cast<llvm::LoadInst>(&value))
        {
            const auto variables = targets(*load->getPointerOperand());
            if (!variables)
                return {{}, std::nullopt, false};
            const Variable first = *variables->begin();
            return {*variables, variables->size() == 1 && source_.symbols.at(first).integer &&
                    (!load->isVolatile() || privateVolatileLoad(*load)) && unchanged(*load, event)
                    ? std::optional<LinearExpression>(first) : std::nullopt, true};
        }
        if (llvm::isa<llvm::Argument>(value))
            return {{}, std::nullopt, false};
        const auto* instruction = llvm::dyn_cast<llvm::Instruction>(&value);
        if (!instruction || llvm::isa<llvm::PHINode>(instruction) || llvm::isa<llvm::SelectInst>(instruction))
            return {{}, std::nullopt, false};
        if (llvm::isa<llvm::CallBase>(instruction))
            return {{}, std::nullopt, true}; // The call result is a fresh value at this assignment.
        Expression result;
        std::vector<Expression> operands;
        for (const llvm::Use& use : instruction->operands())
        {
            auto operand = expression(*use, event);
            result.variables.insert(operand.variables.begin(), operand.variables.end());
            result.recovered &= operand.recovered;
            operands.push_back(std::move(operand));
        }
        if (instruction->getOpcode() == llvm::Instruction::SExt && operands[0].linear)
            result.linear = operands[0].linear;
        const auto* binary = llvm::dyn_cast<llvm::BinaryOperator>(instruction);
        if (!binary || !operands[0].linear || !operands[1].linear)
            return result;
        const auto& lhs = *operands[0].linear;
        const auto& rhs = *operands[1].linear;
        // Relations across wrapping LLVM operations require an overflow proof.
        switch (binary->getOpcode())
        {
        case llvm::Instruction::Add:
            if (binary->hasNoSignedWrap())
                result.linear = lhs + rhs;
            break;
        case llvm::Instruction::Sub:
            if (binary->hasNoSignedWrap())
                result.linear = lhs - rhs;
            break;
        case llvm::Instruction::Mul:
            if (binary->hasNoSignedWrap() && lhs.terms().empty())
                result.linear = lhs.constant() * rhs;
            else if (binary->hasNoSignedWrap() && rhs.terms().empty())
                result.linear = rhs.constant() * lhs;
            break;
        default:
            break;
        }
        return result;
    }

    void assignment(const llvm::StoreInst& store)
    {
        const auto* pointer = store.getPointerOperand()->stripPointerCasts();
        const auto* argument = llvm::dyn_cast<llvm::Argument>(store.getValueOperand());
        const auto formal = formals_.find(pointer);
        if (argument && formal != formals_.end() && formal->second == argument->getArgNo() &&
                store.getParent() == &store.getFunction()->getEntryBlock() && !store.getDebugLoc())
        {
            ++source_.omissions["formal_entry_spill"];
            return;
        }
        const auto target = targets(*pointer);
        const auto* node = modules_.getICFGNode(&store);
        if (!store.getDebugLoc() || !target)
        {
            ++source_.omissions[target ? "store_without_location" : "store_without_source_target"];
            source_.unknownWrites.insert(node);
            return;
        }
        expressions_.clear();
        auto rhs = expression(*store.getValueOperand(), store);
        PackingSource::Assignment effect{*target, std::move(rhs.variables), std::move(rhs.linear),
                                         !object(*pointer)};
        if (rhs.recovered)
            source_.assignments.push_back(effect);
        else
            ++source_.omissions["store_without_source_rhs"];
        source_.writes[node].push_back(std::move(effect));
    }

    void comparisonBounds(const llvm::Value* condition, const llvm::Instruction& event, bool taken,
                          PackingSource::Guard& out)
    {
        if (const auto* cast = llvm::dyn_cast<llvm::CastInst>(condition))
        {
            if (cast->getOperand(0)->getType()->isIntegerTy(1) && cast->isIntegerCast())
                comparisonBounds(cast->getOperand(0), event, taken, out);
            return;
        }
        if (const auto* binary = llvm::dyn_cast<llvm::BinaryOperator>(condition))
        {
            if (!binary->getType()->isIntegerTy(1))
                return;
            const auto opcode = binary->getOpcode();
            if ((taken && opcode == llvm::Instruction::And) || (!taken && opcode == llvm::Instruction::Or))
            {
                comparisonBounds(binary->getOperand(0), event, taken, out);
                comparisonBounds(binary->getOperand(1), event, taken, out);
            }
            if (opcode == llvm::Instruction::Xor)
                if (const auto* bit = llvm::dyn_cast<llvm::ConstantInt>(binary->getOperand(1)))
                    comparisonBounds(binary->getOperand(0), event, bit->isZero() == taken, out);
            return;
        }
        const auto* cmp = llvm::dyn_cast<llvm::ICmpInst>(condition);
        if (!cmp)
            return;
        auto lhs = expression(*cmp->getOperand(0), event).linear;
        auto rhs = expression(*cmp->getOperand(1), event).linear;
        if (!lhs || !rhs)
            return;
        const LinearExpression one(Rational(1));
        switch (taken ? cmp->getPredicate() : cmp->getInversePredicate())
        {
        case llvm::CmpInst::ICMP_SLT:
            out.bounds.push_back(*lhs - *rhs + one);
            break;
        case llvm::CmpInst::ICMP_SLE:
            out.bounds.push_back(*lhs - *rhs);
            break;
        case llvm::CmpInst::ICMP_SGT:
            out.bounds.push_back(*rhs - *lhs + one);
            break;
        case llvm::CmpInst::ICMP_SGE:
            out.bounds.push_back(*rhs - *lhs);
            break;
        case llvm::CmpInst::ICMP_EQ:
            out.bounds.push_back(*lhs - *rhs);
            out.bounds.push_back(*rhs - *lhs);
            break;
        default:
            break;
        }
    }

    void assume(const llvm::Instruction& instruction, const llvm::Value* condition)
    {
        expressions_.clear();
        auto predicate = expression(*condition, instruction);
        if (!predicate.recovered || !instruction.getDebugLoc())
        {
            ++source_.omissions["assume_without_source_predicate"];
            return;
        }
        PackingSource::Guard guard{std::move(predicate.variables), {}};
        const auto* node = modules_.getICFGNode(&instruction);
        if (const auto* branch = llvm::dyn_cast<llvm::BranchInst>(&instruction))
        {
            branches_.emplace(branch, guard);
            for (const auto* successor : node->getOutEdges())
                if (const auto* edge = SVFUtil::dyn_cast<IntraCFGEdge>(successor))
                {
                    if (!edge->getCondition())
                        continue;
                    auto edgeGuard = guard;
                    comparisonBounds(branch->getCondition(), instruction, edge->getSuccessorCondValue() != 0,
                                     edgeGuard);
                    source_.edgeGuards.emplace(edge, std::move(edgeGuard));
                }
        }
        else if (const auto* switchInst = llvm::dyn_cast<llvm::SwitchInst>(&instruction))
        {
            source_.assumes.push_back(guard);
            if (!predicate.linear)
                return;
            std::map<const SVFBasicBlock*, const llvm::ConstantInt*> labels;
            labels.emplace(modules_.getSVFBasicBlock(switchInst->getDefaultDest()), nullptr);
            for (const auto& label : switchInst->cases())
            {
                const auto* block = modules_.getSVFBasicBlock(label.getCaseSuccessor());
                const auto [pos, first] = labels.emplace(block, label.getCaseValue());
                if (!first)
                    pos->second = nullptr;
            }
            for (const auto* successor : node->getOutEdges())
            {
                const auto label = labels.find(successor->getDstNode()->getBB());
                if (label == labels.end() || !label->second)
                    continue;
                auto edgeGuard = guard;
                edgeGuard.bounds.push_back(*predicate.linear - integer(*label->second));
                edgeGuard.bounds.push_back(integer(*label->second) - *predicate.linear);
                source_.edgeGuards.emplace(successor, std::move(edgeGuard));
            }
        }
        else
        {
            source_.assumes.push_back(guard);
            comparisonBounds(condition, instruction, true, guard);
            source_.nodeGuards.emplace(node, std::move(guard));
        }
    }

    void finishBranchAssumes()
    {
        // Clang gives the short-circuit branches rooted at one source
        // predicate the same location. Join only connected branches that
        // also have the same short-circuit exit.
        std::set<const llvm::BranchInst*> children;
        std::map<const llvm::BranchInst*, const llvm::BranchInst*> next;
        for (const auto& [branch, guard] : branches_)
            for (unsigned edge = 0; edge < 2; ++edge)
                if (const auto* child = llvm::dyn_cast<llvm::BranchInst>(branch->getSuccessor(edge)->getTerminator()))
                    if (branches_.count(child) && child->getDebugLoc() == branch->getDebugLoc() &&
                            child->getParent()->getSinglePredecessor() == branch->getParent() &&
                            (child->getSuccessor(0) == branch->getSuccessor(1 - edge) ||
                             child->getSuccessor(1) == branch->getSuccessor(1 - edge)))
                    {
                        next.emplace(branch, child);
                        children.insert(child);
                    }

        for (const auto& [branch, guard] : branches_)
            if (!children.count(branch))
            {
                auto recovered = guard;
                auto current = next.find(branch);
                std::set<const llvm::BranchInst*> seen{branch};
                while (current != next.end() && seen.insert(current->second).second)
                {
                    const auto& child = branches_.at(current->second).referenced;
                    recovered.referenced.insert(child.begin(), child.end());
                    current = next.find(current->second);
                }
                source_.assumes.push_back(std::move(recovered));
            }
    }

    void callEvent(const llvm::CallBase& call)
    {
        const auto* function = call.getCalledFunction();
        if (!function || call.arg_size() != 1)
            return;
        const auto name = function->getName();
        if (name == "__VERIFIER_assume" || name == "llvm.assume")
            assume(call, call.getArgOperand(0));
        else if (name == "svf_assert" || name == "__VERIFIER_assert")
        {
            expressions_.clear();
            PackingSource::Guard predicate;
            comparisonBounds(call.getArgOperand(0), call, true, predicate);
            if (predicate.bounds.empty())
                ++source_.omissions["assertion_without_octagonal_predicate"];
            for (auto& bound : predicate.bounds)
                source_.queries.push_back({modules_.getICFGNode(&call), std::move(bound)});
        }
    }

    void bufferQuery(const llvm::GetElementPtrInst& gep)
    {
        if (!gep.getDebugLoc() || gep.getNumIndices() == 0)
        {
            ++source_.omissions["gep_without_scalar_source_bound"];
            return;
        }
        expressions_.clear();
        const auto* base = gep.getPointerOperand()->stripPointerCasts();
        const auto* allocation = llvm::dyn_cast<llvm::AllocaInst>(base);
        const auto* global = llvm::dyn_cast<llvm::GlobalVariable>(base);
        std::optional<LinearExpression> length;
        const llvm::Value* index = nullptr;
        const auto indices = gep.idx_begin();
        if (gep.getNumIndices() == 1 && allocation && allocation->getAllocatedType() == gep.getSourceElementType())
        {
            index = *indices;
            length = expression(*allocation->getArraySize(), gep).linear;
        }
        else if ((allocation || global) && gep.getNumIndices() == 2)
            if (const auto* array = llvm::dyn_cast<llvm::ArrayType>(gep.getSourceElementType()))
                if (const auto* root = llvm::dyn_cast<llvm::ConstantInt>(*indices); root && root->isZero())
                {
                    index = *std::next(indices);
                    std::uint64_t size = array->getNumElements();
                    length = LinearExpression(Rational::fromIntegerBits(&size, 64, false));
                }
        const auto subscript = index ? expression(*index, gep).linear : std::nullopt;
        if (!length || !subscript)
        {
            ++source_.omissions["gep_without_scalar_source_bound"];
            return;
        }
        source_.queries.push_back(
        {modules_.getICFGNode(&gep), *subscript - *length + LinearExpression(Rational(1))});
    }

    LLVMModuleSet& modules_;
    PointerAnalysis& pointsTo_;
    SVFIRAdapter adapter_;
    PackingSource source_;
    std::map<const llvm::Value*, Variable> objects_;
    std::map<NodeID, Variable> sourceObjects_;
    std::map<const llvm::Value*, unsigned> formals_;
    std::map<const llvm::BranchInst*, PackingSource::Guard> branches_;
    std::map<const llvm::Value*, Expression> expressions_;
};
}

PackingSource SVF::buildPackingSource(LLVMModuleSet& modules, PointerAnalysis& pointsTo)
{
    return PackingSourceBuilder(modules, pointsTo).build();
}
