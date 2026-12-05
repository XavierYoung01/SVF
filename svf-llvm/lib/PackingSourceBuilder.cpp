//===- PackingSourceBuilder.cpp -- Recover source events from LLVM --------===//
// SPDX-License-Identifier: AGPL-3.0-or-later
#include "SVF-LLVM/PackingSourceBuilder.h"
#include "SVF-LLVM/LLVMModule.h"
#include "AE/Svfexe/SVFIRAdapter.h"
#include "AE/Svfexe/RelationalOptions.h"
#include "Graphs/ICFG.h"
#include "Graphs/PAG.h"
#include "MemoryModel/PointerAnalysis.h"
#include "Util/SVFUtil.h"
#include "Util/Options.h"
#include <llvm/ADT/MapVector.h>
#include <llvm/IR/DebugInfo.h>
#include <llvm/IR/Dominators.h>
#include <llvm/Support/MD5.h>
#include <llvm/Support/ModRef.h>
#include <llvm/Support/Path.h>
#include <cctype>
#include <cstdlib>
#include <llvm/Support/MemoryBuffer.h>
#include <limits>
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
        : modules_(modules), pointsTo_(pointsTo), adapter_(*PAG::getPAG()),
          duet_(RelationalOptions::Packing() == RelationalPackingPolicy::Duet),
          traceRecovery_(duet_ && std::getenv("AE_DUET_TRACE_RECOVERY"))
    {
        for (const auto& [id, object] : *PAG::getPAG())
            nextSourceID_ = std::max(nextSourceID_, std::uint64_t(id) + 1);
    }

    PackingSource build()
    {
        for (u32_t i = 0; i < modules_.getModuleNum(); ++i)
            for (auto& global : modules_.getModule(i)->globals())
            {
                llvm::SmallVector<llvm::DIGlobalVariableExpression*, 1> metadata;
                global.getDebugInfo(metadata);
                if (duet_ && !metadata.empty() &&
                        (metadata.size() != 1 || metadata.front()->getExpression()->getNumElements() != 0))
                    recordOmission("global_without_whole_source_identity", &global, nullptr, {},
                                   global.getValueType()->isIntegerTy());
                if (metadata.size() == 1 && metadata.front()->getExpression()->getNumElements() == 0 &&
                        !metadata.front()->getVariable()->getName().empty())
                {
                    declare(global, metadata.front()->getVariable()->getName().str(),
                            global.getValueType(), !global.isThreadLocal(),
                            metadata.front()->getVariable()->getType());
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
            {
                if (duet_ && (!declarations.empty() || !intrinsics.empty()))
                    recordOmission("stack_slot_without_unique_source_identity", object, object, {},
                                   object->getAllocatedType()->isIntegerTy());
                return;
            }
            const auto* variable = declarations.empty() ? intrinsics.front()->getVariable()
                                   : declarations.front()->getVariable();
            const auto* expression = declarations.empty() ? intrinsics.front()->getExpression()
                                     : declarations.front()->getExpression();
            if (variable->isArtificial())
                return;
            const auto location = declarations.empty() ? intrinsics.front()->getDebugLoc()
                                  : declarations.front()->getDebugLoc();
            const auto* inlined = location ? location->getInlinedAt() : nullptr;
            const auto* subprogram = variable->getScope()->getSubprogram();
            if (inlined && subprogram && isAssertion(subprogram->getName()))
                return;
            if (expression->getNumElements() != 0)
            {
                const auto identity = rememberVariable(*variable, inlined, *object->getFunction(),
                                      object->getAllocatedType());
                recordOmission("fragmented_address_declaration", object, object, {identity},
                               object->getAllocatedType()->isIntegerTy());
                return;
            }
            const auto scope = subprogram ? subprogram->getName() : object->getFunction()->getName();
            declare(*object, scope.str() + "::" + variable->getName().str(),
                    object->getAllocatedType(), false, variable->getType());
            if (const auto parameter = this->object(*object))
            {
                logicalNames_.emplace(DebugKey{variable, inlined}, *parameter);
                if (variable->getArg() && !inlined)
                {
                    formals_.emplace(object, variable->getArg() - 1);
                    const auto* entry = modules_.getFunEntryICFGNode(object->getFunction());
                    parameters_[entry].emplace(variable->getArg() - 1, *parameter);
                }
            }
        });

        if (duet_)
            forEachInstruction([&](llvm::Instruction& instruction)
            {
                if (const auto* gep = llvm::dyn_cast<llvm::GetElementPtrInst>(&instruction))
                    recoverField(*gep);
            });

        forEachInstruction([&](llvm::Instruction& anchor)
        {
            for (const auto& record : anchor.getDbgRecordRange())
                if (const auto* value = llvm::dyn_cast<llvm::DbgVariableRecord>(&record))
                {
                    if (value->isDbgValue())
                        rememberDebugValue(anchor, *value);
                    if (duet_ && value->isDbgAssign())
                        rememberAssignment(*value);
                }
            if (const auto* value = llvm::dyn_cast<llvm::DbgValueInst>(&anchor))
                if (const auto* next = anchor.getNextNonDebugInstruction())
                    rememberDebugValue(*next, *value);
            if (duet_)
                if (const auto* assign = llvm::dyn_cast<llvm::DbgAssignIntrinsic>(&anchor))
                    rememberAssignment(*assign);
        });
        forEachInstruction([&](llvm::Instruction& anchor)
        {
            if (const auto values = debugValues_.find(&anchor); values != debugValues_.end())
                recoverDebugValues(anchor, values->second);
        });

        forEachInstruction([&](llvm::Instruction& instruction)
        {
            if (!modules_.hasICFGNode(&instruction))
                return;
            if (const auto* result = llvm::dyn_cast<llvm::ReturnInst>(&instruction))
                recoverReturnStorage(*result);
            if (const auto* call = llvm::dyn_cast<llvm::CallBase>(&instruction))
                recoverCallBindings(*call);
        });

        for (const auto& [function, variables] : debugBindings_)
            for (const auto& binding : variables)
                debugAssignment(binding);

        for (const auto& [callSite, recovered] : inlinedAssertions_)
            assertion(*recovered.first, recovered.second);

        forEachInstruction([&](llvm::Instruction& instruction)
        {
            if (!modules_.hasICFGNode(&instruction))
                return;
            if (RelationalOptions::Packing() == RelationalPackingPolicy::Impact && RelationalOptions::AllocSize())
                recoverAllocationSize(instruction);
            if (const auto* store = llvm::dyn_cast<llvm::StoreInst>(&instruction))
                assignment(*store);
            else if (const auto* branch = llvm::dyn_cast<llvm::BranchInst>(&instruction))
            {
                if (branch->isConditional())
                    assume(*branch, branch->getCondition());
            }
            else if (const auto* call = llvm::dyn_cast<llvm::CallBase>(&instruction))
                callEvent(*call);
            else if (const auto* ret = llvm::dyn_cast<llvm::ReturnInst>(&instruction))
                assignReturn(*ret);
            else if (const auto* gep = llvm::dyn_cast<llvm::GetElementPtrInst>(&instruction))
                bufferQuery(*gep);
            else if (const auto* phi = llvm::dyn_cast<llvm::PHINode>(&instruction); phi && !recoveredPhis_.count(phi))
            {
                if (duet_ && !phi->isUsedByMetadata())
                    ++source_.omissions["phi_only_flow"];
                else
                    recordOmission("phi_without_source_assignment", phi, phi, {}, phi->getType()->isIntegerTy());
            }
            else if (const auto* switchInst = llvm::dyn_cast<llvm::SwitchInst>(&instruction))
                assume(*switchInst, switchInst->getCondition());
        });
        finishBranchAssumes();
        if (traceRecovery_)
            dumpRecoveryDependencies();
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

    using DebugKey = std::pair<const llvm::DILocalVariable*, const llvm::DILocation*>;

    std::string traceValue(const llvm::Value* value) const
    {
        if (!value || !modules_.hasValueNode(value) || llvm::isa<llvm::ConstantInt>(value) ||
                llvm::isa<llvm::ConstantFP>(value))
            return {};
        return "v" + std::to_string(modules_.getValueNode(value));
    }

    void recordOmission(const char* reason, const llvm::Value* value, const llvm::Instruction* event,
                        const std::set<Variable>& identities = {}, std::optional<bool> integer = std::nullopt)
    {
        ++source_.omissions[reason];
        if (!traceRecovery_)
            return;

        const auto* node = event && modules_.hasICFGNode(event) ? modules_.getICFGNode(event) : nullptr;
        const auto location = event ? event->getDebugLoc() : llvm::DebugLoc();
        auto& out = SVFUtil::outs();
        out << "AE_DUET_MISS\t" << reason << '\t' << (node ? node->getId() : 0)
            << '\t' << (integer ? (*integer ? "integer" : "other") : "unknown")
            << '\t' << traceValue(value) << '\t';
        for (const auto variable : identities)
            out << "s" << variable.id() << " ";
        out << '\t' << (location ? location->getFilename().str() : std::string())
            << '\t' << (location ? location.getLine() : 0) << '\t' << (location ? location.getCol() : 0)
            << '\t';
        std::string rendered;
        llvm::raw_string_ostream buffer(rendered);
        if (event)
            event->print(buffer);
        else if (value)
            value->printAsOperand(buffer, true);
        std::replace(rendered.begin(), rendered.end(), '\t', ' ');
        std::replace(rendered.begin(), rendered.end(), '\n', ' ');
        out << rendered << '\n';
    }

    void dumpRecoveryDependencies()
    {
        auto& out = SVFUtil::outs();
        const auto* pag = PAG::getPAG();
        for (const auto& [variable, symbol] : source_.symbols)
        {
            out << "AE_DUET_SYMBOL\ts" << variable.id() << '\t' << (symbol.integer ? "integer" : "other")
                << '\t' << (symbol.global ? "global" : "local") << '\t' << symbol.name << '\t';
            if (const auto promoted = source_.promotedCoordinates.find(variable);
                    promoted != source_.promotedCoordinates.end())
                for (Variable coordinate : promoted->second)
                    out << (coordinate.role() == Variable::Role::ObjectContent ? "o" : "v") << coordinate.id() << ' ';
            if (variable.role() == Variable::Role::ObjectContent)
                out << "o" << variable.id();
            out << '\n';
        }
        forEachInstruction([&](llvm::Instruction& instruction)
        {
            const auto output = traceValue(&instruction);
            std::set<std::string> operands;
            for (const auto& operand : instruction.operands())
                if (const auto name = traceValue(operand.get()); !name.empty())
                {
                    operands.insert(name);
                    if (operand->getType()->isIntegerTy() && !llvm::isa<llvm::CmpInst>(operand.get()))
                        out << "AE_DUET_SCALAR\t" << name << '\n';
                }
            const auto dependencies = [&](const std::string& destination, const std::set<std::string>& sources)
            {
                if (destination.empty() || sources.empty())
                    return;
                out << "AE_DUET_DEP\t" << destination << '\t';
                for (const auto& source : sources)
                    out << source << ' ';
                out << '\n';
            };
            const auto memory = [&](const llvm::Value* pointer)
            {
                std::set<std::string> objects;
                if (!modules_.hasValueNode(pointer))
                    return objects;
                const auto& pointsTo = pointsTo_.getPts(modules_.getValueNode(pointer));
                for (NodeID id : pointsTo)
                    if (pag->isNullOrBlkObj(id))
                        objects.insert("*");
                    else if (const auto* base = pag->getBaseObject(id))
                    {
                        objects.insert("o" + std::to_string(id));
                        objects.insert("o" + std::to_string(base->getId()));
                    }
                if (objects.empty())
                    objects.insert("*");
                return objects;
            };
            std::set<std::string> writes;
            if (const auto* load = llvm::dyn_cast<llvm::LoadInst>(&instruction))
            {
                const auto objects = memory(load->getPointerOperand());
                operands.insert(objects.begin(), objects.end());
            }
            else if (const auto* store = llvm::dyn_cast<llvm::StoreInst>(&instruction))
            {
                writes = memory(store->getPointerOperand());
                for (const auto& target : writes)
                    dependencies(target, operands);
            }
            dependencies(output, operands);
            if (!modules_.hasICFGNode(&instruction))
                return;
            const auto* node = modules_.getICFGNode(&instruction);
            out << "AE_DUET_SITE\t" << node->getId() << '\t' << instruction.getFunction()->getName().str() << '\t';
            for (const auto& operand : operands)
                out << operand << ' ';
            out << '\t';
            for (const auto& destination : writes)
                out << destination << ' ';
            out << '\n';
            if (llvm::isa<llvm::BranchInst>(instruction) || llvm::isa<llvm::SwitchInst>(instruction))
            {
                out << "AE_DUET_CONTROL\t" << instruction.getFunction()->getName().str() << '\t';
                for (const auto& operand : operands)
                    out << operand << ' ';
                out << '\n';
            }
            if (const auto* call = SVFUtil::dyn_cast<CallICFGNode>(node))
            {
                if (const auto* callee = call->getCalledFunction())
                    out << "AE_DUET_CALL\t" << call->getId() << '\t' << callee->getName() << '\n';
                for (const auto* outgoing : node->getOutEdges())
                    if (const auto* edge = SVFUtil::dyn_cast<CallCFGEdge>(outgoing))
                    {
                        out << "AE_DUET_CALL\t" << call->getId() << '\t'
                            << edge->getDstNode()->getFun()->getName() << '\n';
                        for (const auto* binding : edge->getCallPEs())
                        {
                            std::set<std::string> actuals;
                            for (const auto* actual : binding->getOpndVars())
                                actuals.insert("v" + std::to_string(actual->getId()));
                            dependencies("v" + std::to_string(binding->getRes()->getId()), actuals);
                        }
                    }
                if (const auto* continuation = call->getRetICFGNode())
                    for (const auto* incoming : continuation->getInEdges())
                        if (const auto* edge = SVFUtil::dyn_cast<RetCFGEdge>(incoming))
                            if (const auto* binding = edge->getRetPE())
                                dependencies("v" + std::to_string(binding->getLHSVarID()),
                                             {"v" + std::to_string(binding->getRHSVarID())});
            }
        });
    }

    struct DebugBinding
    {
        const llvm::Instruction* anchor;
        const llvm::Value* value;
        Variable variable;
        bool complete;
        bool parameter;
        const llvm::DILocalVariable* declaration;
        llvm::DebugLoc location;
    };

    struct DebugValue
    {
        const llvm::DILocalVariable* variable;
        const llvm::DIExpression* expression;
        const llvm::Value* operand;
        llvm::DebugLoc location;
    };

    template <class Marker>
    void rememberDebugValue(const llvm::Instruction& anchor, const Marker& marker)
    {
        const auto count = marker.getNumVariableLocationOps();
        if (count != 1)
        {
            if (duet_ && !marker.getVariable()->isArtificial())
            {
                const auto& location = marker.getDebugLoc();
                const auto identity = rememberVariable(*marker.getVariable(), location ? location->getInlinedAt() : nullptr,
                                      *anchor.getFunction(), nullptr);
                recordOmission("debug_value_without_single_source_operand", nullptr, &anchor, {identity},
                               isDebugInteger(marker.getVariable()->getType()));
            }
            return;
        }
        debugValues_[&anchor].push_back({marker.getVariable(), marker.getExpression(),
                                        marker.getVariableLocationOp(0), marker.getDebugLoc()});
    }

    template <class Marker>
    void rememberAssignment(const Marker& marker)
    {
        if (marker.getExpression()->getNumElements() != 0)
            return;
        const auto& location = marker.getDebugLoc();
        const DebugKey key{marker.getVariable(), location ? location->getInlinedAt() : nullptr};
        const auto variable = logicalNames_.find(key);
        if (variable == logicalNames_.end())
            return;
        for (const auto* instruction : llvm::at::getAssignmentInsts(&marker))
            if (const auto* store = llvm::dyn_cast<llvm::StoreInst>(instruction))
                assignedVariables_[store].insert(variable->second);
    }

    static const llvm::Value* assembleFragments(const llvm::Instruction& anchor,
            const std::map<std::uint64_t, const DebugValue*>& pieces, unsigned width)
    {
        const llvm::Value* origin = nullptr;
        llvm::APInt constant(width, 0);
        bool allConstant = true;
        bool sameOrigin = true;
        std::uint64_t end = 0;
        for (const auto& [offset, piece] : pieces)
        {
            const auto fragment = *piece->expression->getFragmentInfo();
            const auto* value = piece->operand;
            if (offset != end || fragment.SizeInBits > width - end || !value ||
                    !value->getType()->isIntegerTy() ||
                    value->getType()->getIntegerBitWidth() < fragment.SizeInBits ||
                    llvm::isa<llvm::UndefValue>(value))
                return nullptr;
            end += fragment.SizeInBits;
            if (const auto* literal = llvm::dyn_cast<llvm::ConstantInt>(value))
                constant |= literal->getValue().trunc(fragment.SizeInBits).zext(width).shl(offset);
            else
                allConstant = false;

            if (const auto* trunc = llvm::dyn_cast<llvm::TruncInst>(value))
                value = trunc->getOperand(0);
            std::uint64_t shift = 0;
            if (const auto* op = llvm::dyn_cast<llvm::BinaryOperator>(value); op && op->getOpcode() == llvm::Instruction::LShr)
                if (const auto* count = llvm::dyn_cast<llvm::ConstantInt>(op->getOperand(1)))
                {
                    shift = count->getValue().getLimitedValue();
                    value = op->getOperand(0);
                }
            if (!origin)
                origin = value;
            sameOrigin &= origin == value && shift == offset && value->getType()->isIntegerTy(width);
        }
        if (end != width)
            return nullptr;
        if (allConstant)
            return llvm::ConstantInt::get(anchor.getContext(), constant);
        return sameOrigin ? origin : nullptr;
    }

    void recoverDebugValues(const llvm::Instruction& anchor, const std::vector<DebugValue>& values)
    {
        std::set<DebugKey> assembled;
        for (const auto& value : values)
        {
            const auto* inlined = value.location ? value.location->getInlinedAt() : nullptr;
            const DebugKey key{value.variable, inlined};
            if (assembled.count(key))
                continue;
            const auto width = value.variable->getSizeInBits();
            if (value.expression->getFragmentInfo() && width && *width <= llvm::IntegerType::MAX_INT_BITS)
            {
                std::map<std::uint64_t, const DebugValue*> pieces;
                bool compatible = true;
                for (const auto& piece : values)
                    if (piece.variable == value.variable &&
                            (piece.location ? piece.location->getInlinedAt() : nullptr) == inlined)
                    {
                        const auto fragment = piece.expression->getFragmentInfo();
                        if (!fragment || piece.expression->getNumElements() != 3 ||
                                !pieces.emplace(fragment->OffsetInBits, &piece).second)
                            compatible = false;
                    }
                if (compatible && pieces.size() > 1)
                    if (const auto* original = assembleFragments(anchor, pieces, *width))
                    {
                        addDebugBinding(anchor, *value.variable, *llvm::DIExpression::get(anchor.getContext(), {}),
                                        original, value.location);
                        assembled.insert(key);
                        ++source_.recoveredFragments;
                        continue;
                    }
            }
            addDebugBinding(anchor, *value.variable, *value.expression, value.operand, value.location);
        }
    }

    static bool isAssertion(llvm::StringRef name)
    {
        return name == "svf_assert" || name == "__VERIFIER_assert";
    }

    Variable rememberVariable(const llvm::DILocalVariable& declaration, const llvm::DILocation* inlined,
                              const llvm::Function& function, const llvm::Type* type)
    {
        const DebugKey key{&declaration, inlined};
        const auto existing = logicalNames_.find(key);
        if (existing != logicalNames_.end())
            return existing->second;
        assert(nextSourceID_ <= std::numeric_limits<NodeID>::max() && "source identity does not fit a NodeID");
        const Variable variable(static_cast<NodeID>(nextSourceID_++));
        logicalNames_.emplace(key, variable);
        const auto* subprogram = declaration.getScope()->getSubprogram();
        const auto scope = subprogram ? subprogram->getName() : function.getName();
        source_.symbols.emplace(variable, PackingSource::Symbol
        {
            scope.str() + "::" + declaration.getName().str(), false,
            type ? type->isIntegerTy() : isDebugInteger(declaration.getType()), isUnsigned(declaration.getType())});
        source_.promotedCoordinates[variable];
        return variable;
    }

    void addDebugBinding(const llvm::Instruction& anchor, const llvm::DILocalVariable& declaration,
                         const llvm::DIExpression& diExpression, const llvm::Value* value,
                         const llvm::DebugLoc& location)
    {
        if (declaration.isArtificial() || !modules_.hasICFGNode(&anchor))
            return;
        const auto* inlined = location ? location->getInlinedAt() : nullptr;
        const auto* subprogram = declaration.getScope()->getSubprogram();
        if (inlined && subprogram && isAssertion(subprogram->getName()))
        {
            if (declaration.getArg() == 1 && value && diExpression.getNumElements() == 0 &&
                    !llvm::isa<llvm::UndefValue>(value))
                inlinedAssertions_.emplace(inlined, std::pair{&anchor, value});
            return;
        }
        const Variable variable = rememberVariable(declaration, inlined, *anchor.getFunction(),
            value ? value->getType() : nullptr);
        const auto fragment = diExpression.getFragmentInfo();
        const auto bits = declaration.getSizeInBits();
        const bool wholeFragment = fragment && bits && fragment->OffsetInBits == 0 &&
                                   fragment->SizeInBits == *bits;
        const bool complete = value && !llvm::isa<llvm::UndefValue>(value) &&
                              (diExpression.getNumElements() == 0 || wholeFragment);
        const auto* argument = llvm::dyn_cast_or_null<llvm::Argument>(value);
        const bool parameter = argument && declaration.getArg() == argument->getArgNo() + 1 &&
                               anchor.getParent() == &anchor.getFunction()->getEntryBlock() && !inlined;
        debugBindings_[anchor.getFunction()].push_back({&anchor, value, variable, complete, parameter,
                                                        &declaration, location});
        if (!complete)
            recordOmission("partial_or_computed_debug_value", value, &anchor, {variable},
                           isDebugInteger(declaration.getType()));
        if (parameter)
            parameters_[modules_.getFunEntryICFGNode(anchor.getFunction())].emplace(argument->getArgNo(), variable);
        if (complete && modules_.hasValueNode(value))
            if (const auto* native = PAG::getPAG()->getValVar(modules_.getValueNode(value)))
                if (adapter_.contains(*native) && !native->isPointer())
                    source_.promotedCoordinates[variable].insert(adapter_.variable(*native));
    }

    std::optional<Expression> promotedRead(const llvm::Value& value, const llvm::Instruction& event)
    {
        const auto entries = debugBindings_.find(event.getFunction());
        if (entries == debugBindings_.end())
            return std::nullopt;
        auto& dom = modules_.getDomTree(event.getFunction());
        std::map<Variable, const DebugBinding*> current;
        for (const auto& binding : entries->second)
        {
            if ((activeAssignment_ && binding.anchor == activeAssignment_->anchor &&
                    &binding >= activeAssignment_) ||
                    (binding.anchor != &event && !dom.dominates(binding.anchor, &event)))
                continue;
            const auto previous = current.find(binding.variable);
            if (previous == current.end() || previous->second->anchor == binding.anchor ||
                    dom.dominates(previous->second->anchor, binding.anchor))
                current[binding.variable] = &binding;
        }
        std::set<Variable> matching;
        for (const auto& [variable, binding] : current)
            if (binding->value == &value && binding->complete)
                matching.insert(variable);
        if (matching.empty())
            return std::nullopt;
        const auto candidates = traceRecovery_ ? matching : std::set<Variable>{};
        const auto location = activeAssignment_ ? activeAssignment_->location : event.getDebugLoc();
        if (duet_ && matching.size() > 1 && location)
        {
            std::set<Variable> visible;
            for (const auto candidate : matching)
            {
                const auto* binding = current.at(candidate);
                const auto* inlined = binding->location ? binding->location->getInlinedAt() : nullptr;
                if (inlined != location->getInlinedAt())
                    continue;
                for (const llvm::DILocalScope* lexical = location->getScope(); lexical;)
                {
                    if (lexical == binding->declaration->getScope())
                    {
                        visible.insert(candidate);
                        break;
                    }
                    const auto* block = llvm::dyn_cast<llvm::DILexicalBlockBase>(lexical);
                    lexical = block ? block->getScope() : nullptr;
                }
            }
            if (!visible.empty())
                matching = std::move(visible);
        }
        if (matching.size() > 1)
        {
            for (auto it = matching.begin(); it != matching.end();)
            {
                const auto& name = source_.symbols.at(*it).name;
                if (&value == preferredOperand_ && preferredSpellings_.count(name.substr(name.rfind("::") + 2)))
                    ++it;
                else
                    it = matching.erase(it);
            }
        }
        if (matching.size() == 1)
            return Expression{matching, LinearExpression(*matching.begin()), true};
        recordOmission("ambiguous_promoted_operand", &value, &event, candidates,
                       value.getType()->isIntegerTy());
        return Expression{{}, std::nullopt, false};
    }

    void debugAssignment(const DebugBinding& binding)
    {
        if (binding.parameter)
            return;
        const auto* node = modules_.getICFGNode(binding.anchor);
        auto mayAlias = [](const llvm::Value* value)
        {
            return value && !llvm::isa<llvm::UndefValue>(value);
        };
        // A source value recorded at an internal phi is recovered through its
        // entering edges. Its old value must not be forgotten at the location record.
        if (binding.complete)
            if (const auto* phi = llvm::dyn_cast_or_null<llvm::PHINode>(binding.value))
                if (assignPhi(binding.variable, *phi))
                    return;
        expressions_.clear();
        activeAssignment_ = &binding;
        auto rhs = mayAlias(binding.value) ? expression(*binding.value, *binding.anchor) : Expression{};
        activeAssignment_ = nullptr;
        PackingSource::Assignment assignment{{binding.variable}, std::move(rhs.variables),
            binding.complete ? std::move(rhs.linear) : std::nullopt};
        if (binding.complete)
            if (const auto* select = llvm::dyn_cast_or_null<llvm::SelectInst>(binding.value))
                lowerSelect(*select, *binding.anchor, assignment);
        source_.beforeWrites[node].push_back(assignment);
        if (binding.complete && rhs.recovered)
            source_.assignments.push_back(std::move(assignment));
        else if (duet_ && binding.complete)
            recordOmission("promoted_assignment_without_source_rhs", binding.value, binding.anchor, {binding.variable},
                           source_.symbols.at(binding.variable).integer);
    }

    bool assignPhi(Variable target, const llvm::PHINode& phi)
    {
        const auto& first = phi.getParent()->front();
        if (!modules_.hasICFGNode(&first))
            return false;
        const auto* node = modules_.getICFGNode(&first);
        bool found = false;
        for (unsigned i = 0; i < phi.getNumIncomingValues(); ++i)
        {
            const auto* terminator = phi.getIncomingBlock(i)->getTerminator();
            const auto* pred = modules_.hasICFGNode(terminator) ? modules_.getICFGNode(terminator) : nullptr;
            if (!pred)
                continue;
            expressions_.clear();
            // Read the source identity current at the predecessor, including
            // self-updates whose destination is already named there.
            auto rhs = expression(*phi.getIncomingValue(i), *terminator);
            for (const auto* edge : node->getInEdges())
                if (edge->getSrcNode() == pred)
                {
                    source_.edgeWrites[edge].push_back({{target}, rhs.variables, rhs.linear});
                    found = true;
                }
        }
        if (found)
            recoveredPhis_.insert(&phi);
        return found;
    }

    static bool isUnsigned(const llvm::DIType* type)
    {
        while (const auto* derived = llvm::dyn_cast_or_null<llvm::DIDerivedType>(type))
            type = derived->getBaseType();
        if (const auto* basic = llvm::dyn_cast_or_null<llvm::DIBasicType>(type))
            return basic->getEncoding() == llvm::dwarf::DW_ATE_unsigned ||
                   basic->getEncoding() == llvm::dwarf::DW_ATE_unsigned_char ||
                   basic->getEncoding() == llvm::dwarf::DW_ATE_boolean;
        return false;
    }

    static bool isDebugInteger(const llvm::DIType* type)
    {
        while (const auto* derived = llvm::dyn_cast_or_null<llvm::DIDerivedType>(type))
        {
            if (derived->getTag() == llvm::dwarf::DW_TAG_pointer_type ||
                    derived->getTag() == llvm::dwarf::DW_TAG_reference_type ||
                    derived->getTag() == llvm::dwarf::DW_TAG_rvalue_reference_type)
                return false;
            type = derived->getBaseType();
        }
        if (const auto* primitive = llvm::dyn_cast_or_null<llvm::DIBasicType>(type))
            switch (primitive->getEncoding())
            {
            case llvm::dwarf::DW_ATE_boolean:
            case llvm::dwarf::DW_ATE_signed:
            case llvm::dwarf::DW_ATE_signed_char:
            case llvm::dwarf::DW_ATE_unsigned:
            case llvm::dwarf::DW_ATE_unsigned_char:
                return true;
            }
        return false;
    }

    void declare(llvm::Value& address, std::string name, llvm::Type* type, bool global, const llvm::DIType* debugType)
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
        source_.symbols.emplace(variable, PackingSource::Symbol{name, global, type->isIntegerTy(), isUnsigned(debugType)});
        if (duet_ && type->isStructTy())
            declareFields(address, std::move(name), global, debugType, 0);
    }

    struct SourceField
    {
        Variable variable;
        std::uint64_t bits;
    };

    void declareFields(const llvm::Value& address, const std::string& name, bool global,
                       const llvm::DIType* type, std::uint64_t bitOffset)
    {
        while (const auto* derived = llvm::dyn_cast_or_null<llvm::DIDerivedType>(type))
        {
            if (derived->getTag() == llvm::dwarf::DW_TAG_pointer_type ||
                    derived->getTag() == llvm::dwarf::DW_TAG_reference_type)
                return;
            type = derived->getBaseType();
        }
        const auto* structure = llvm::dyn_cast_or_null<llvm::DICompositeType>(type);
        if (!structure || (structure->getTag() != llvm::dwarf::DW_TAG_structure_type &&
                           structure->getTag() != llvm::dwarf::DW_TAG_class_type))
            return;
        for (const auto* element : structure->getElements())
        {
            const auto* member = llvm::dyn_cast<llvm::DIDerivedType>(element);
            if (!member || member->getTag() != llvm::dwarf::DW_TAG_member || member->getName().empty())
                continue;
            const auto* memberType = member->getBaseType();
            if (!memberType || member->getFlags() & llvm::DINode::FlagStaticMember)
                continue;
            const auto memberName = name + "." + member->getName().str();
            const auto offset = bitOffset + member->getOffsetInBits();
            if (member->isBitField() || offset % 8 || !member->getSizeInBits())
            {
                recordOmission("field_without_byte_identity", &address,
                               llvm::dyn_cast<llvm::Instruction>(&address), {}, isDebugInteger(memberType));
                continue;
            }
            const auto* leaf = memberType;
            while (const auto* derived = llvm::dyn_cast<llvm::DIDerivedType>(leaf))
            {
                if (derived->getTag() == llvm::dwarf::DW_TAG_pointer_type ||
                        derived->getTag() == llvm::dwarf::DW_TAG_reference_type)
                    break;
                leaf = derived->getBaseType();
            }
            if (llvm::isa_and_nonnull<llvm::DICompositeType>(leaf))
            {
                declareFields(address, memberName, global, leaf, offset);
                continue;
            }
            assert(nextSourceID_ <= std::numeric_limits<NodeID>::max() && "source identity does not fit a NodeID");
            const Variable variable(static_cast<NodeID>(nextSourceID_++));
            const bool numeric = isDebugInteger(leaf);
            source_.symbols.emplace(variable, PackingSource::Symbol{memberName, global, numeric, isUnsigned(memberType)});
            source_.promotedCoordinates[variable];
            fields_[&address].emplace(offset, SourceField{variable, member->getSizeInBits()});
        }
    }

    void recoverField(const llvm::GetElementPtrInst& gep)
    {
        const auto& layout = gep.getModule()->getDataLayout();
        llvm::APInt offset(layout.getIndexTypeSizeInBits(gep.getPointerOperandType()), 0);
        const auto* base = gep.stripAndAccumulateConstantOffsets(layout, offset, true);
        const auto fields = fields_.find(base);
        if (fields == fields_.end() || offset.isNegative() || offset.getActiveBits() > 60)
            return;
        const auto found = fields->second.find(offset.getZExtValue() * 8);
        if (found == fields->second.end() || !modules_.hasValueNode(&gep) ||
                !gep.getResultElementType()->isSized() ||
                layout.getTypeSizeInBits(gep.getResultElementType()).getKnownMinValue() != found->second.bits)
            return;
        const auto variable = found->second.variable;
        objects_.emplace(&gep, variable);
        const auto& aliases = pointsTo_.getPts(modules_.getValueNode(&gep));
        if (aliases.count() != 1)
        {
            recordOmission("field_without_unique_native_coordinate", &gep, &gep, {variable},
                           source_.symbols.at(variable).integer);
            return;
        }
        for (NodeID id : aliases)
            if (const auto* storage = PAG::getPAG()->getObjVar(id); storage && !PAG::getPAG()->isNullOrBlkObj(id))
            {
                source_.promotedCoordinates[variable].insert(adapter_.contentVariable(*storage));
                nativeFieldSources_[id].insert(variable);
            }
    }

    std::optional<Variable> object(const llvm::Value& pointer) const
    {
        auto it = objects_.find(&pointer);
        if (it == objects_.end())
            it = objects_.find(pointer.stripPointerCasts());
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
            if (const auto fields = nativeFieldSources_.find(id); fields != nativeFieldSources_.end())
            {
                result.insert(fields->second.begin(), fields->second.end());
                continue;
            }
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
        if (const auto promoted = promotedRead(value, event))
            return *promoted;
        if (const auto* comparison = llvm::dyn_cast<llvm::ICmpInst>(&value))
        {
            auto left = comparisonOperand(*comparison, 0, event);
            auto right = comparisonOperand(*comparison, 1, event);
            left.variables.insert(right.variables.begin(), right.variables.end());
            return {std::move(left.variables), std::nullopt, left.recovered && right.recovered};
        }
        if (const auto* load = llvm::dyn_cast<llvm::LoadInst>(&value))
        {
            const auto result = returnStorage_.find(load->getPointerOperand()->stripPointerCasts());
            if (result != returnStorage_.end())
                return {{}, LinearExpression(result->second), true};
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
        if (const auto* call = llvm::dyn_cast<llvm::CallBase>(instruction))
        {
            Expression result;
            if (duet_)
            {
                for (const auto& argument : call->args())
                {
                    const auto operand = expression(*argument, event);
                    result.variables.insert(operand.variables.begin(), operand.variables.end());
                    result.recovered &= operand.recovered;
                }
                if (!call->getCalledFunction())
                {
                    const auto target = expression(*call->getCalledOperand(), event);
                    result.variables.insert(target.variables.begin(), target.variables.end());
                    result.recovered &= target.recovered;
                }
            }
            const auto returned = returnValues_.find(instruction);
            if (returned != returnValues_.end())
                result.linear = LinearExpression(returned->second);
            return result;
        }
        Expression result;
        std::vector<Expression> operands;
        const auto* binary = llvm::dyn_cast<llvm::BinaryOperator>(instruction);
        char arithmetic = 0;
        if (duet_ && binary && debugBindings_.count(event.getFunction()))
            switch (binary->getOpcode())
            {
            case llvm::Instruction::Add: arithmetic = '+'; break;
            case llvm::Instruction::Sub: arithmetic = '-'; break;
            case llvm::Instruction::Mul: arithmetic = '*'; break;
            default: break;
            }
        for (unsigned index = 0; index < instruction->getNumOperands(); ++index)
        {
            const auto* value = instruction->getOperand(index);
            auto spellings = arithmetic ? operandSpellings(instruction->getDebugLoc(), index, arithmetic) :
                             std::set<std::string>();
            auto operand = spellings.empty() ? expression(*value, event) :
                           evaluateOperand(*value, event, std::move(spellings));
            result.variables.insert(operand.variables.begin(), operand.variables.end());
            result.recovered &= operand.recovered;
            operands.push_back(std::move(operand));
        }
        if (instruction->getOpcode() == llvm::Instruction::SExt && operands[0].linear)
            result.linear = operands[0].linear;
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

    void lowerSelect(const llvm::SelectInst& select, const llvm::Instruction& event,
                     PackingSource::Assignment& assignment)
    {
        expressions_.clear();
        auto condition = expression(*select.getCondition(), event);
        if (condition.recovered)
            source_.assumes.push_back({std::move(condition.variables), {}});
        for (const auto* arm :
                {
                    select.getTrueValue(), select.getFalseValue()
                })
        {
            auto expressionValue = expression(*arm, event);
            assignment.alternatives.push_back(expressionValue.linear);
            if (expressionValue.recovered)
                source_.assignments.push_back({assignment.modified, std::move(expressionValue.variables),
                                               expressionValue.linear, assignment.weak});
        }
    }

    void assignment(const llvm::StoreInst& store)
    {
        const auto* pointer = duet_ ? store.getPointerOperand() : store.getPointerOperand()->stripPointerCasts();
        if (duet_ && llvm::isa<llvm::UndefValue>(pointer))
        {
            ++source_.omissions["undefined_store_target"];
            return;
        }
        const auto result = returnStorage_.find(pointer);
        if (result != returnStorage_.end())
        {
            expressions_.clear();
            auto rhs = expression(*store.getValueOperand(), store);
            source_.writes[modules_.getICFGNode(&store)].push_back(
            {{result->second}, std::move(rhs.variables), std::move(rhs.linear)});
            return;
        }
        const auto* argument = llvm::dyn_cast<llvm::Argument>(store.getValueOperand());
        const auto formal = formals_.find(pointer);
        if (argument && formal != formals_.end() && formal->second == argument->getArgNo() &&
                store.getParent() == &store.getFunction()->getEntryBlock() && !store.getDebugLoc())
        {
            ++source_.omissions["formal_entry_spill"];
            return;
        }
        auto target = targets(*pointer);
        if (const auto marker = assignedVariables_.find(&store);
                marker != assignedVariables_.end() && marker->second.size() == 1)
            target = marker->second;
        const auto* node = modules_.getICFGNode(&store);
        if (!target || (!duet_ && !store.getDebugLoc()))
        {
            const auto* slot = llvm::dyn_cast<llvm::AllocaInst>(pointer);
            if (duet_ && !store.getDebugLoc() && slot && !store.isVolatile() &&
                    llvm::all_of(slot->users(), [&](const llvm::User* user)
            {
                const auto* write = llvm::dyn_cast<llvm::StoreInst>(user);
                return write && !write->isVolatile() && write->getPointerOperand() == slot &&
                       write->getValueOperand() != slot && !write->getDebugLoc();
            }))
            {
                ++source_.omissions["unobserved_compiler_storage"];
                return;
            }
            recordOmission(target ? "store_without_location" : "store_without_source_target",
                           store.getValueOperand(), &store, target.value_or(std::set<Variable>{}),
                           store.getValueOperand()->getType()->isIntegerTy());
            source_.unknownWrites.insert(node);
            return;
        }
        expressions_.clear();
        auto rhs = expression(*store.getValueOperand(), store);
        PackingSource::Assignment effect{*target, std::move(rhs.variables), std::move(rhs.linear),
                                         !object(*pointer)};
        if (const auto* select = llvm::dyn_cast<llvm::SelectInst>(store.getValueOperand()))
            lowerSelect(*select, store, effect);
        else if (rhs.recovered)
            source_.assignments.push_back(effect);
        else
            recordOmission("store_without_source_rhs", store.getValueOperand(), &store, *target,
                           store.getValueOperand()->getType()->isIntegerTy());
        source_.writes[node].push_back(std::move(effect));
    }

    std::optional<std::string> sourceText(const llvm::DIFile& file)
    {
        if (const auto embedded = file.getSource())
            return embedded->str();
        const auto checksum = file.getChecksum();
        if (!checksum || checksum->Kind != llvm::DIFile::CSK_MD5)
            return std::nullopt;
        const auto verified = [&](llvm::StringRef path) -> std::optional<std::string>
        {
            const auto buffer = llvm::MemoryBuffer::getFile(path);
            if (!buffer)
                return std::nullopt;
            llvm::MD5 digest;
            digest.update((*buffer)->getBuffer());
            llvm::MD5::MD5Result result;
            digest.final(result);
            llvm::SmallString<32> hex;
            llvm::MD5::stringifyResult(result, hex);
            if (hex != checksum->Value)
                return std::nullopt;
            return (*buffer)->getBuffer().str();
        };
        llvm::SmallString<256> filename(file.getFilename());
        if (!llvm::sys::path::is_absolute(filename))
        {
            filename = file.getDirectory();
            llvm::sys::path::append(filename, file.getFilename());
        }
        if (auto original = verified(filename))
            return original;
        if (duet_ && checksum->Value.size() == 32 &&
                llvm::all_of(checksum->Value, [](unsigned char ch) { return std::isxdigit(ch); }))
            if (const auto* archive = std::getenv("AE_DUET_SOURCE_DIR"))
            {
                llvm::SmallString<256> archived(archive);
                llvm::sys::path::append(archived, checksum->Value);
                return verified(archived);
            }
        return std::nullopt;
    }

    llvm::StringRef sourceContents(const llvm::DIFile* file)
    {
        if (!file)
            return {};
        auto cached = sourceTexts_.find(file);
        if (cached == sourceTexts_.end())
            cached = sourceTexts_.emplace(file, sourceText(*file)).first;
        return cached->second ? llvm::StringRef(*cached->second) : llvm::StringRef();
    }

    std::vector<llvm::StringRef> sourceLines(const llvm::DebugLoc& location)
    {
        if (!location || !location.getLine())
            return {};
        if (auto direct = sourceContents(location->getFile()); !direct.empty())
        {
            for (unsigned i = 1; i < location.getLine(); ++i)
                direct = direct.split('\n').second;
            return {direct.split('\n').first};
        }
        if (!duet_)
            return {};
        const auto* subprogram = location->getScope()->getSubprogram();
        const auto* unit = subprogram ? subprogram->getUnit() : nullptr;
        const auto* file = unit ? unit->getFile() : nullptr;
        auto source = sourceContents(file);
        if (source.empty())
            return {};
        auto [mapping, fresh] = remappedLines_.try_emplace(file);
        if (fresh)
        {
            unsigned number = 1;
            std::string name = file->getFilename().str();
            while (!source.empty())
            {
                const auto [line, remaining] = source.split('\n');
                source = remaining;
                auto directive = line.ltrim();
                if (directive.consume_front("#"))
                {
                    directive = directive.ltrim();
                    if (directive.consume_front("line"))
                        directive = directive.ltrim();
                    unsigned logicalLine = 0;
                    if (!directive.consumeInteger(10, logicalLine) && logicalLine)
                    {
                        number = logicalLine;
                        directive = directive.ltrim();
                        if (directive.consume_front("\"") && directive.contains('"'))
                            name = directive.split('"').first.str();
                        continue;
                    }
                }
                mapping->second[{name, number++}].push_back(line);
            }
        }
        const auto lines = mapping->second.find({location->getFilename().str(), location.getLine()});
        return lines == mapping->second.end() ? std::vector<llvm::StringRef>{} : lines->second;
    }

    std::set<std::string> operandSpellings(const llvm::DebugLoc& location, unsigned operand, char operation)
    {
        if (!location || !location.getCol())
            return {};
        const unsigned column = location.getCol() - 1;
        std::set<std::string> names;
        for (const auto line : sourceLines(location))
            if (column < line.size() && line[column] == operation)
                if (auto name = identifierAtOperand(line, column, operand); !name.empty())
                    names.insert(std::move(name));
        return names;
    }

    std::set<std::string> comparisonOperandSpellings(const llvm::ICmpInst& cmp, unsigned operand)
    {
        char direction = 0;
        switch (cmp.getPredicate())
        {
        case llvm::CmpInst::ICMP_SLT:
        case llvm::CmpInst::ICMP_SLE:
        case llvm::CmpInst::ICMP_ULT:
        case llvm::CmpInst::ICMP_ULE:
            direction = '<';
            break;
        case llvm::CmpInst::ICMP_SGT:
        case llvm::CmpInst::ICMP_SGE:
        case llvm::CmpInst::ICMP_UGT:
        case llvm::CmpInst::ICMP_UGE:
            direction = '>';
            break;
        case llvm::CmpInst::ICMP_EQ:
            direction = '=';
            break;
        case llvm::CmpInst::ICMP_NE:
            direction = '!';
            break;
        default:
            return {};
        }
        return operandSpellings(cmp.getDebugLoc(), operand, direction);
    }

    std::string identifierAtOperand(llvm::StringRef line, unsigned column, unsigned operand) const
    {
        const auto identifier = [](char ch)
        {
            return std::isalnum(static_cast<unsigned char>(ch)) || ch == '_';
        };
        if (operand == 0)
        {
            const auto left = line.take_front(column).rtrim();
            auto boundary = left.size();
            while (boundary && identifier(left[boundary - 1]))
                --boundary;
            // A bare identifier can be disambiguated at the comparison.
            const auto before = left.take_front(boundary).rtrim();
            const bool startsClause = !before.empty() && duet_ &&
                                      (before.back() == ',' || before.back() == '=' ||
                                       before.ends_with("&&") || before.ends_with("||"));
            if (!before.empty() && before.back() != '(' && before.back() != ';' && !startsClause)
                return {};
            return left.drop_front(boundary).str();
        }
        const auto opcode = line[column];
        const auto suffix = line.drop_front(column + 1);
        const auto right = !duet_ ? line.drop_front(column).ltrim("<>=!").ltrim() :
                           (llvm::StringRef("<>=!").contains(opcode) && suffix.starts_with("=") ?
                            suffix.drop_front() : suffix).ltrim();
        std::size_t end = 0;
        while (end < right.size() && identifier(right[end]))
            ++end;
        const auto after = right.drop_front(end).ltrim();
        const bool endsClause = !after.empty() && duet_ &&
                                (after.front() == ',' || after.starts_with("&&") || after.starts_with("||"));
        if (!after.empty() && after.front() != ')' && after.front() != ';' && !endsClause)
            return {};
        return right.take_front(end).str();
    }

    Expression comparisonOperand(const llvm::ICmpInst& cmp, unsigned index,
                                 const llvm::Instruction& event)
    {
        return evaluateOperand(*cmp.getOperand(index), event, debugBindings_.count(event.getFunction()) ?
                               comparisonOperandSpellings(cmp, index) : std::set<std::string>());
    }

    Expression evaluateOperand(const llvm::Value& operand, const llvm::Instruction& event, std::set<std::string> spellings)
    {
        const auto* outer = preferredOperand_;
        auto outerSpellings = std::move(preferredSpellings_);
        preferredOperand_ = &operand;
        preferredSpellings_ = std::move(spellings);
        expressions_.clear();
        auto result = expression(*preferredOperand_, event);
        preferredOperand_ = outer;
        preferredSpellings_ = std::move(outerSpellings);
        return result;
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
        if (const auto* constant = llvm::dyn_cast<llvm::ConstantInt>(cmp->getOperand(1)))
            if (const auto* extended = llvm::dyn_cast<llvm::ZExtInst>(cmp->getOperand(0)))
                if (constant->isZero() && extended->getOperand(0)->getType()->isIntegerTy(1) &&
                        (cmp->getPredicate() == llvm::CmpInst::ICMP_NE ||
                         cmp->getPredicate() == llvm::CmpInst::ICMP_EQ))
                {
                    comparisonBounds(extended->getOperand(0), event,
                                     taken == (cmp->getPredicate() == llvm::CmpInst::ICMP_NE), out);
                    return;
                }
        const auto lhs = comparisonOperand(*cmp, 0, event).linear;
        const auto rhs = comparisonOperand(*cmp, 1, event).linear;
        if (!lhs || !rhs)
            return;
        const LinearExpression one(Rational(1));
        auto predicate = taken ? cmp->getPredicate() : cmp->getInversePredicate();
        if (llvm::ICmpInst::isUnsigned(predicate))
        {
            const auto knownUnsigned = [&](const LinearExpression& expression)
            {
                return std::all_of(expression.terms().begin(), expression.terms().end(), [&](const auto& term)
                {
                    const auto found = source_.symbols.find(term.first);
                    return found != source_.symbols.end() && found->second.unsignedInteger;
                });
            };
            if (!knownUnsigned(*lhs) || !knownUnsigned(*rhs))
                return;
            switch (predicate)
            {
            case llvm::CmpInst::ICMP_ULT:
                out.unsignedBounds.push_back(*lhs - *rhs + one);
                break;
            case llvm::CmpInst::ICMP_ULE:
                out.unsignedBounds.push_back(*lhs - *rhs);
                break;
            case llvm::CmpInst::ICMP_UGT:
                out.unsignedBounds.push_back(*rhs - *lhs + one);
                break;
            case llvm::CmpInst::ICMP_UGE:
                out.unsignedBounds.push_back(*rhs - *lhs);
                break;
            default:
                break;
            }
            return;
        }
        switch (predicate)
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
        if (duet_ && !instruction.getDebugLoc() && !instruction.getFunction()->getSubprogram() &&
                isAssertion(instruction.getFunction()->getName()))
        {
            ++source_.omissions["runtime_assertion_check"];
            return;
        }
        expressions_.clear();
        auto predicate = expression(*condition, instruction);
        auto location = instruction.getDebugLoc();
        if (duet_ && !location)
            if (const auto* definition = llvm::dyn_cast<llvm::Instruction>(condition))
                location = definition->getDebugLoc();
        if (!predicate.recovered || !location)
        {
            recordOmission("assume_without_source_predicate", condition, &instruction, predicate.variables);
            return;
        }
        PackingSource::Guard guard{std::move(predicate.variables), {}};
        const auto* node = modules_.getICFGNode(&instruction);
        if (const auto* branch = llvm::dyn_cast<llvm::BranchInst>(&instruction))
        {
            const auto* scope = location->getScope()->getSubprogram();
            if (!location->getInlinedAt() || !scope || !isAssertion(scope->getName()))
                branches_.emplace(branch, BranchEvent{guard, location});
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
        // Require a shared exit and a single incoming edge to the RHS. Clang
        // either shares a location or locates the controlling branch at the
        // connective and the terminal branch at the whole expression.
        std::set<const llvm::BranchInst*> children;
        std::map<const llvm::BranchInst*, const llvm::BranchInst*> next;
        for (const auto& [branch, event] : branches_)
            for (unsigned edge = 0; edge < 2; ++edge)
                if (const auto* child = llvm::dyn_cast<llvm::BranchInst>(branch->getSuccessor(edge)->getTerminator()))
                    if (branches_.count(child) &&
                            child->getParent()->getSinglePredecessor() == branch->getParent() &&
                            (child->getSuccessor(0) == branch->getSuccessor(1 - edge) ||
                             child->getSuccessor(1) == branch->getSuccessor(1 - edge)))
                    {
                        const auto& childLocation = branches_.at(child).location;
                        if (childLocation != event.location)
                        {
                            const auto& lhs = event.location;
                            const auto& rhs = childLocation;
                            const auto lines = sourceLines(lhs);
                            const auto column = lhs.getCol();
                            const bool sourcePredicate = !lines.empty() && llvm::all_of(lines, [&](llvm::StringRef line)
                            {
                                const auto token = column && column <= line.size() ?
                                                   line.drop_front(column - 1).take_front(2) : llvm::StringRef();
                                return token == "&&" || token == "||";
                            });
                            const bool sameScope = lhs->getScope() == rhs->getScope() &&
                                                   lhs->getInlinedAt() == rhs->getInlinedAt();
                            const bool lexicalPredicate = duet_ && lines.empty() &&
                                    llvm::isa<llvm::DILexicalBlock>(lhs->getScope());
                            if (!sameScope || (!lexicalPredicate && !sourcePredicate))
                            {
                                recordOmission("short_circuit_event_without_provenance", branch->getCondition(), branch,
                                               event.guard.referenced);
                                continue;
                            }
                        }
                        next.emplace(branch, child);
                        children.insert(child);
                    }

        for (const auto& [branch, event] : branches_)
            if (!children.count(branch))
            {
                auto recovered = event.guard;
                auto current = next.find(branch);
                std::set<const llvm::BranchInst*> seen{branch};
                while (current != next.end() && seen.insert(current->second).second)
                {
                    const auto& child = branches_.at(current->second).guard.referenced;
                    recovered.referenced.insert(child.begin(), child.end());
                    current = next.find(current->second);
                }
                source_.assumes.push_back(std::move(recovered));
            }
    }

    std::optional<Variable> callValue(const SVFVar* value)
    {
        const auto* v = value ? SVFUtil::dyn_cast<ValVar>(value) : nullptr;
        if (!v || (!SVFUtil::isa<SVFIntegerType>(v->getType()) && !SVFUtil::isa<RetValPN>(v)) || !adapter_.contains(*v))
            return std::nullopt;
        const Variable coordinate = adapter_.variable(*v);
        source_.callValues.insert(coordinate);
        return coordinate;
    }

    void recoverCallBindings(const llvm::CallBase& call)
    {
        const auto* node = SVFUtil::dyn_cast<CallICFGNode>(modules_.getICFGNode(&call));
        if (!node)
            return;
        expressions_.clear();
        for (const auto* edge : node->getOutEdges())
            if (edge->isCallCFGEdge())
            {
                const auto* entry = SVFUtil::cast<FunEntryICFGNode>(edge->getDstNode());
                const auto parameters = parameters_.find(entry);
                if (parameters == parameters_.end())
                    continue;
                for (const auto& [index, parameter] : parameters->second)
                    if (index < call.arg_size() && source_.symbols.at(parameter).integer)
                    {
                        auto actual = expression(*call.getArgOperand(index), call);
                        source_.callBindings[edge].push_back(
                        {{parameter}, std::move(actual.variables), std::move(actual.linear)});
                    }
            }

        const auto* ret = node->getRetICFGNode();
        if (!ret)
            return;
        for (const auto* incoming : ret->getInEdges())
            if (incoming->isRetCFGEdge())
            {
                const auto* exit = SVFUtil::cast<FunExitICFGNode>(incoming->getSrcNode());
                const auto formal = callValue(exit->getFormalRet());
                const auto actual = callValue(ret->getActualRet());
                if (actual && formal)
                {
                    returnValues_.emplace(&call, *actual);
                    source_.callBindings[incoming].push_back({{*actual}, {}, LinearExpression(*formal)});
                }
            }
    }

    void recoverReturnStorage(const llvm::ReturnInst& ret)
    {
        const auto* load = llvm::dyn_cast_or_null<llvm::LoadInst>(ret.getReturnValue());
        if (!load)
            return;
        const auto* slot = load->getPointerOperand()->stripPointerCasts();
        if (!llvm::isa<llvm::AllocaInst>(slot) || object(*slot))
            return;
        const auto* exit = modules_.getFunExitICFGNode(ret.getFunction());
        if (const auto result = callValue(exit->getFormalRet()))
            returnStorage_.emplace(slot, *result);
    }

    void assignReturn(const llvm::ReturnInst& ret)
    {
        if (!ret.getReturnValue())
            return;
        const auto* exit = modules_.getFunExitICFGNode(ret.getFunction());
        if (const auto result = callValue(exit->getFormalRet()))
        {
            expressions_.clear();
            auto rhs = expression(*ret.getReturnValue(), ret);
            source_.writes[modules_.getICFGNode(&ret)].push_back(
            {{*result}, std::move(rhs.variables), std::move(rhs.linear)});
        }
    }

    void callEvent(const llvm::CallBase& call)
    {
        const auto* node = SVFUtil::dyn_cast<CallICFGNode>(modules_.getICFGNode(&call));
        const auto* target = node ? node->getCalledFunction() : nullptr;
        const auto* llvmFunction = call.getCalledFunction();
        if (node && call.mayWriteToMemory() && (!target || SVFUtil::isExtCall(target)))
            recoverExternalWrite(call, *node, llvmFunction);
        if (RelationalOptions::Packing() == RelationalPackingPolicy::Impact && RelationalOptions::AllocSize())
            recoverCallCounts(call);
        const auto* function = call.getCalledFunction();
        if (!function || call.arg_size() != 1)
            return;
        const auto name = function->getName();
        if (name == "__VERIFIER_assume" || name == "assume" || name == "llvm.assume")
            assume(call, call.getArgOperand(0));
        else if (isAssertion(name))
            assertion(call, call.getArgOperand(0));
    }

    void recoverExternalWrite(const llvm::CallBase& call, const CallICFGNode& node, const llvm::Function* callee)
    {
        const auto name = callee ? callee->getName() : llvm::StringRef();
        if (name == "assume" || name == "__VERIFIER_assume" || isAssertion(name) ||
                name == "svf_assert_eq" || name.starts_with("__VERIFIER_nondet_"))
            return;

        PackingSource::ExternalWrite effects;
        const auto addArgument = [&](unsigned index)
        {
            if (index < node.arg_size() && node.getArgument(index)->isPointer())
                effects.pointers.push_back(node.getArgument(index));
            else
                effects.unknown = true;
        };
        if (callee && (modules_.hasExtFuncAnnotation(callee, "MEMCPY") ||
                       modules_.hasExtFuncAnnotation(callee, "MEMSET") ||
                       modules_.hasExtFuncAnnotation(callee, "STRCPY") ||
                       modules_.hasExtFuncAnnotation(callee, "STRCAT")))
        {
            if (name == "iconv")
            {
                for (unsigned index : {1u, 2u, 3u, 4u})
                    addArgument(index);
                effects.followPointees = true;
            }
            else
                addArgument(name == "bcopy" ? 1 : 0);
        }
        else if (SVFUtil::isHeapAllocExtCallViaRet(&node))
            return; // Allocation introduces a new site, with no source scalar write.
        else if (SVFUtil::isHeapAllocExtCallViaArg(&node))
            addArgument(SVFUtil::getHeapAllocHoldingArgPosition(node.getCalledFunction()));
        else
        {
            const auto memory = call.getMemoryEffects();
            using Location = llvm::MemoryEffects::Location;
            if (llvm::isModSet(memory.getModRef(Location::Other)))
                effects.unknown = true;
            else if (llvm::isModSet(memory.getModRef(Location::ArgMem)))
            {
                effects.followPointees = true;
                for (unsigned index = 0; index < call.arg_size(); ++index)
                    if (call.getArgOperand(index)->getType()->isPointerTy() &&
                            !call.paramHasAttr(index, llvm::Attribute::ReadOnly) &&
                            !call.paramHasAttr(index, llvm::Attribute::ReadNone) &&
                            !call.isByValArgument(index))
                        addArgument(index);
            }
        }
        if (effects.unknown || !effects.pointers.empty())
            source_.externalWrites.emplace(&node, std::move(effects));
    }

    void assertion(const llvm::Instruction& event, const llvm::Value* condition)
    {
        if (RelationalOptions::Packing() != RelationalPackingPolicy::Impact)
            return;
        expressions_.clear();
        PackingSource::Guard predicate;
        comparisonBounds(condition, event, true, predicate);
        if (predicate.bounds.empty() && predicate.unsignedBounds.empty())
            ++source_.omissions["assertion_without_octagonal_predicate"];
        const auto* node = modules_.getICFGNode(&event);
        for (auto& bound : predicate.bounds)
            source_.queries.push_back({node, std::move(bound)});
        for (auto& bound : predicate.unsignedBounds)
            source_.queries.push_back({node, std::move(bound)});
    }

    void recoverCallCounts(const llvm::CallBase& call)
    {
        const auto* node = SVFUtil::dyn_cast<CallICFGNode>(modules_.getICFGNode(&call));
        if (!node)
            return;
        expressions_.clear();
        for (unsigned index = 0; index < call.arg_size() && index < node->arg_size(); ++index)
        {
            const auto* operand = call.getArgOperand(index);
            if (operand->getType()->isIntegerTy())
            {
                if (const auto value = expression(*operand, call).linear)
                    source_.callCounts[node].emplace(node->getArgument(index), *value);
            }
            else if (operand->getType()->isPointerTy())
            {
                std::set<const llvm::Value*> seen;
                if (auto offsets = pointerOffsets(*operand, call, seen))
                    source_.baseOffsets[node].emplace(node->getArgument(index), std::move(*offsets));
            }
        }
    }

    void recoverAllocationSize(const llvm::Instruction& instruction)
    {
        const auto* original = modules_.getICFGNode(&instruction);
        std::vector<const ICFGNode*> nodes{original};
        if (const auto* call = SVFUtil::dyn_cast<CallICFGNode>(original))
            if (call->getRetICFGNode())
                nodes.push_back(call->getRetICFGNode());
        for (const auto* node : nodes)
            for (const auto* stmt : node->getSVFStmts())
                if (const auto* address = SVFUtil::dyn_cast<AddrStmt>(stmt))
                {
                    const auto& factors = address->getArrSize();
                    // The native Size(o) prototype uses the allocation's single
                    // size operand. Multiple nonconstant factors are nonlinear.
                    if (factors.size() != 1)
                        continue;
                    const auto* operand = SVFUtil::dyn_cast<ValVar>(factors.front());
                    if (!operand || !adapter_.contains(*operand) || !modules_.hasLLVMValue(operand))
                        continue;
                    const auto* value = modules_.getLLVMValue(operand);
                    if (!value->getType()->isIntegerTy())
                        continue;
                    expressions_.clear();
                    const Variable size = adapter_.variable(*operand);
                    const NodeID site = address->getRHSVar()->getId();
                    source_.symbols.try_emplace(size, PackingSource::Symbol
                    {
                        "Size(o" + std::to_string(site) + ")", false, true});
                    source_.extents.emplace(address, size);
                    const auto rhs = expression(*value, instruction).linear;
                    source_.writes[node].push_back({{size}, {}, rhs});
                }
    }

    static Rational integer(const llvm::APInt& value)
    {
        llvm::SmallString<32> decimal;
        value.toStringSigned(decimal);
        return Rational(decimal.str().str());
    }

    std::optional<LinearExpression> gepByteOffset(const llvm::GetElementPtrInst& gep,
            const llvm::Instruction& event)
    {
        const auto& layout = gep.getModule()->getDataLayout();
        const auto width = layout.getIndexTypeSizeInBits(gep.getPointerOperandType());
        llvm::SmallMapVector<llvm::Value*, llvm::APInt, 4> terms;
        llvm::APInt constant(width, 0);
        if (!gep.collectOffset(layout, width, terms, constant))
            return std::nullopt;
        expressions_.clear();
        LinearExpression offset(integer(constant));
        for (const auto& [operand, stride] : terms)
        {
            const auto value = expression(*operand, event).linear;
            if (!value)
                return std::nullopt;
            offset += integer(stride) * *value;
        }
        return offset;
    }

    const llvm::Value* spilledPointer(const llvm::LoadInst& load)
    {
        const auto* slot = llvm::dyn_cast<llvm::AllocaInst>(load.getPointerOperand());
        if (!slot)
            return nullptr;
        const llvm::StoreInst* definition = nullptr;
        for (const auto* user : slot->users())
        {
            if (const auto* store = llvm::dyn_cast<llvm::StoreInst>(user);
                    store && store->getPointerOperand() == slot && store->getValueOperand() != slot &&
                    !store->isVolatile() && !definition)
                definition = store;
            else if (const auto* read = llvm::dyn_cast<llvm::LoadInst>(user); !read || read->getPointerOperand() != slot)
                return nullptr;
        }
        return definition && modules_.getDomTree(load.getFunction()).dominates(definition, &load) ?
               definition->getValueOperand() : nullptr;
    }

    using Offsets = std::vector<PackingSource::OffsetAlternative>;

    std::optional<Offsets> pointerOffsets(const llvm::Value& value, const llvm::Instruction& event,
            std::set<const llvm::Value*> seen)
    {
        const auto* pointer = value.stripPointerCasts();
        if (!seen.insert(pointer).second)
            return std::nullopt;
        if (const auto site = modules_.objSyms().find(pointer); site != modules_.objSyms().end())
            return Offsets{{site->second, LinearExpression(Rational(0))}};
        if (const auto* gep = llvm::dyn_cast<llvm::GetElementPtrInst>(pointer))
        {
            const auto offset = gepByteOffset(*gep, event);
            auto base = pointerOffsets(*gep->getPointerOperand(), event, std::move(seen));
            if (!base || !offset)
                return std::nullopt;
            for (auto& alternative : *base)
                alternative.offset += *offset;
            return base;
        }
        if (const auto* load = llvm::dyn_cast<llvm::LoadInst>(pointer))
        {
            if (const auto* original = spilledPointer(*load))
                return pointerOffsets(*original, event, std::move(seen));
            return std::nullopt;
        }
        llvm::SmallVector<const llvm::Value*, 4> incoming;
        if (const auto* choice = llvm::dyn_cast<llvm::SelectInst>(pointer))
        {
            incoming.push_back(choice->getTrueValue());
            incoming.push_back(choice->getFalseValue());
        }
        else if (const auto* phi = llvm::dyn_cast<llvm::PHINode>(pointer))
            for (const llvm::Use& input : phi->incoming_values())
                incoming.push_back(input.get());
        else
            return std::nullopt;
        Offsets offsets;
        for (const auto* candidate : incoming)
        {
            const auto recovered = pointerOffsets(*candidate, event, seen);
            if (!recovered)
                return std::nullopt;
            offsets.insert(offsets.end(), recovered->begin(), recovered->end());
        }
        return offsets;
    }

    void recoverByteOffset(const llvm::GetElementPtrInst& gep)
    {
        const auto offset = gepByteOffset(gep, gep);
        std::set<const llvm::Value*> seen;
        const auto bases = pointerOffsets(*gep.getPointerOperand(), gep, seen);
        const auto* node = modules_.getICFGNode(&gep);
        for (const auto* stmt : node->getSVFStmts())
            if (const auto* indexed = SVFUtil::dyn_cast<GepStmt>(stmt))
            {
                if (offset)
                    source_.byteOffsets.emplace(indexed, *offset);
                if (bases)
                    source_.baseOffsets[node].emplace(indexed->getRHSVar(), *bases);
            }
    }

    void bufferQuery(const llvm::GetElementPtrInst& gep)
    {
        if (RelationalOptions::Packing() != RelationalPackingPolicy::Impact)
            return;
        if (!Options::BufferOverflowCheck())
            return;
        if (RelationalOptions::AllocSize())
        {
            recoverByteOffset(gep);
            return;
        }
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
    const bool duet_;
    const bool traceRecovery_;
    PackingSource source_;
    std::map<const llvm::Value*, Variable> objects_;
    std::map<const llvm::Value*, std::map<std::uint64_t, SourceField>> fields_;
    std::map<NodeID, std::set<Variable>> nativeFieldSources_;
    std::map<const llvm::StoreInst*, std::set<Variable>> assignedVariables_;
    std::map<NodeID, Variable> sourceObjects_;
    std::map<const llvm::Value*, unsigned> formals_;
    std::map<const FunEntryICFGNode*, std::map<unsigned, Variable>> parameters_;
    std::map<const llvm::Value*, Variable> returnValues_;
    std::map<const llvm::Value*, Variable> returnStorage_;
    std::map<DebugKey, Variable> logicalNames_;
    std::map<const llvm::Instruction*, std::vector<DebugValue>> debugValues_;
    std::map<const llvm::Function*, std::vector<DebugBinding>> debugBindings_;
    std::set<const llvm::PHINode*> recoveredPhis_;
    std::map<const llvm::DILocation*, std::pair<const llvm::Instruction*, const llvm::Value*>> inlinedAssertions_;
    std::uint64_t nextSourceID_ = 0;
    const DebugBinding* activeAssignment_ = nullptr;
    const llvm::Value* preferredOperand_ = nullptr;
    std::set<std::string> preferredSpellings_;
    std::map<const llvm::DIFile*, std::optional<std::string>> sourceTexts_;
    std::map<const llvm::DIFile*, std::map<std::pair<std::string, unsigned>, std::vector<llvm::StringRef>>> remappedLines_;
    struct BranchEvent
    {
        PackingSource::Guard guard;
        llvm::DebugLoc location;
    };
    std::map<const llvm::BranchInst*, BranchEvent> branches_;
    std::map<const llvm::Value*, Expression> expressions_;
};
}

PackingSource SVF::buildPackingSource(LLVMModuleSet& modules, PointerAnalysis& pointsTo)
{
    return PackingSourceBuilder(modules, pointsTo).build();
}
