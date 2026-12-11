//===- ae.cpp -- Abstract Execution -------------------------------------//
//
//                     SVF: Static Value-Flow Analysis
//
// Copyright (C) <2013-2017>  <Yulei Sui>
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
//===-----------------------------------------------------------------------===//

/*
 // Abstract Execution
 //
 // Author: Jiawei Wang, Xiao Cheng, Jiawei Yang, Jiawei Ren, Yulei Sui
 */
#include "AETestDriver.h"

#include "SVF-LLVM/PAGBuilder.h"
#include "SVF-LLVM/PackingSourceBuilder.h"
#include "WPA/WPAPass.h"
#include "Util/CommandLine.h"
#include "Util/Options.h"
#include "WPA/Andersen.h"

#include "AE/Svfexe/AbstractInterpretation.h"
#include "AE/Svfexe/QueryLedger.h"
#include "AE/Svfexe/RelationalOptions.h"
#include "Graphs/ICFG.h"
#include "AE/Core/AbstractDomain.h"

#include <cassert>
#include "llvm/IR/Constants.h"
#include "llvm/IR/LLVMContext.h"
#include "llvm/IR/Module.h"
#include "llvm/IRReader/IRReader.h"
#include "llvm/Support/SourceMgr.h"

using namespace SVF;
using namespace SVFUtil;

/// Annotations in an ExtAPI module file (llvm.global.annotations entries),
/// read in a separate context; 0 when the file does not parse.
static std::size_t countExtApiAnnotations(const std::string& path)
{
    llvm::LLVMContext context;
    llvm::SMDiagnostic error;
    std::unique_ptr<llvm::Module> module = llvm::parseIRFile(path, error, context);
    if (!module)
        return 0;
    const llvm::GlobalVariable* global = module->getGlobalVariable("llvm.global.annotations");
    if (!global || !global->hasInitializer())
        return 0;
    if (const auto* array = llvm::dyn_cast<llvm::ConstantArray>(global->getInitializer()))
        return array->getNumOperands();
    return 0;
}

int main(int argc, char** argv)
{
    int arg_num = 0;
    int extraArgc = 3;
    char **arg_value = new char *[argc + extraArgc];
    // Room #5006: -model-arrays stays true by default but may be set on the command line.
    bool userModelArrays = false;
    for (; arg_num < argc; ++arg_num)
    {
        arg_value[arg_num] = argv[arg_num];
        const std::string arg = argv[arg_num];
        userModelArrays |= arg == "-model-arrays" || arg.rfind("-model-arrays=", 0) == 0;
    }
    // add extra options
    arg_value[arg_num++] = (char*) "-model-consts=true";
    if (!userModelArrays)
        arg_value[arg_num++] = (char*) "-model-arrays=true";
    arg_value[arg_num++] = (char*) "-pre-field-sensitive=false";
    assert(arg_num <= (argc + extraArgc) && "more extra arguments? Change the value of extraArgc");

    std::vector<std::string> moduleNameVec;
    moduleNameVec = OptionBase::parseOptions(
                        arg_num, arg_value, "Static Symbolic Execution", "[options] <input-bitcode...>"
                    );
    delete[] arg_value;
    if (runAEDomainTests())
        return 0;

    // ExtAPI load check (Room #2242): a missing -extapi file used to fall back
    // silently to other candidates, or to no models at all.
    const std::string extApiPath = Options::ExtAPIPath();
    if (!extApiPath.empty() && !SVFUtil::fileExists(extApiPath))
    {
        SVFUtil::errs() << "AE_EXTAPI error: -extapi=" << extApiPath << " does not exist\n";
        return 2;
    }
    LLVMModuleSet::getLLVMModuleSet()->buildSVFModule(moduleNameVec);
    PAGBuilder builder;
    PAG* pag = builder.build();
    {
        const std::string loaded = ExtAPI::getExtAPI()->getExtBcPath();
        const std::size_t annotated = loaded.empty() ? 0 : countExtApiAnnotations(loaded);
        SVFUtil::outs() << "AE_EXTAPI path=" << (loaded.empty() ? "<none>" : loaded)
                        << " annotations=" << annotated << " used_functions="
                        << LLVMModuleSet::getLLVMModuleSet()->extApiAnnotatedFunctions() << "\n";
        if (extApiPath.empty())
            SVFUtil::errs() << "AE_EXTAPI warning: no -extapi given; models come from "
                            << (loaded.empty() ? "<none>" : loaded) << "\n";
        else if (loaded != extApiPath)
        {
            SVFUtil::errs() << "AE_EXTAPI error: -extapi=" << extApiPath << " given, but " << loaded
                            << " was loaded\n";
            return 2;
        }
        if (annotated == 0)
        {
            SVFUtil::errs() << "AE_EXTAPI error: the ExtAPI module has no annotations\n";
            return 2;
        }
    }
    // Run Andersen's to resolve indirect calls, then update PAG with resolved targets.
    // The Andersen singleton will be reused inside AbstractInterpretation::runOnModule().
    AndersenWaveDiff* ander = AndersenWaveDiff::createAndersenWaveDiff(pag);
    builder.updateCallGraph(ander->getCallGraph());
    // v2.4.3 census (Boss #4106, Reviewer #4119): every external call node with
    // the detectors' classes, plus indirect sites whose targets include external
    // functions (detect() sees only direct callees). Exits after printing.
    if (std::getenv("AE_EXTCALL_CENSUS"))
    {
        std::size_t indirect = 0, indirectExt = 0, indirectUnresolved = 0;
        for (auto it = pag->getICFG()->begin(); it != pag->getICFG()->end(); ++it)
        {
            const auto* call = SVFUtil::dyn_cast<CallICFGNode>(it->second);
            if (!call)
                continue;
            if (call->isIndirectCall())
            {
                ++indirect;
                // getIndCSCallees reads end() at a site with no resolved target
                // (its assert is compiled out): count those sites instead (#4136.2).
                if (!ander->getCallGraph()->hasIndCSCallees(call))
                {
                    ++indirectUnresolved;
                    continue;
                }
                std::string ext;
                for (const FunObjVar* callee : ander->getCallGraph()->getIndCSCallees(call))
                    if (SVFUtil::isExtCall(callee))
                        ext += (ext.empty() ? "" : ",") + callee->getName();
                if (!ext.empty())
                {
                    ++indirectExt;
                    SVFUtil::outs() << "AE_EXTCALL_INDIRECT loc=" << call->getSourceLoc() << " ext=" << ext << '\n';
                }
                continue;
            }
            const FunObjVar* callee = call->getCalledFunction();
            if (!callee || !SVFUtil::isExtCall(callee))
                continue;
            bool pointer = false;
            for (u32_t i = 0; i < call->arg_size(); ++i)
                if (call->getArgument(i) && call->getArgument(i)->isPointer())
                    pointer = true;
            SVFUtil::outs() << "AE_EXTCALL callee=" << callee->getName() << " args=" << call->arg_size()
                            << " pointer=" << pointer << " memtype=" << AEDetector::memoryApiType(call)
                            << " bo=" << AEDetector::extCallClassName(AEDetector::classifyExtCall(call, AEDetector::BUF_OVERFLOW))
                            << " nd=" << AEDetector::extCallClassName(AEDetector::classifyExtCall(call, AEDetector::NULL_DEREF))
                            << " node=" << call->getId() << " loc=" << call->getSourceLoc() << '\n';
        }
        SVFUtil::outs() << "AE_EXTCALL_INDIRECT_SITES total=" << indirect << " unresolved=" << indirectUnresolved
                        << " with_external=" << indirectExt << '\n';
        return 0;
    }
    AbstractInterpretation& ae = AbstractInterpretation::getAEInstance();
    if (Options::BufferOverflowCheck())
        ae.addDetector(std::make_unique<BufOverflowDetector>());
    if (Options::NullDerefCheck())
        ae.addDetector(std::make_unique<NullptrDerefDetector>());
    PackingSource packingSource;
    if (RelationalOptions::Enabled() && RelationalOptions::usesPublishedPacking())
    {
        packingSource = buildPackingSource(*LLVMModuleSet::getLLVMModuleSet(), *ander);
        ae.setPackingSource(packingSource);
    }
    ae.runOnModule();
    // Under overlays the engine records the alarms during the analysis (they
    // accumulate over activations); this loop still visits every error call,
    // so an unreached one gets its Safe row, and reads no state.
    if (RelationalOptions::ReachErrorQueries())
    {
        // SV-COMP style assertions: a call to an error function is an "assert"
        // query, Safe when the analysis gives the call no reachable state.
        for (auto it = pag->getICFG()->begin(); it != pag->getICFG()->end(); ++it)
            if (const auto* call = SVFUtil::dyn_cast<CallICFGNode>(it->second))
                if (const auto* callee = call->getCalledFunction())
                {
                    const std::string& name = callee->getName();
                    if (name != "reach_error" && name != "__VERIFIER_error" && name != "__assert_fail")
                        continue;
                    QueryLedger::instance().visit(call, nullptr, "assert");
                    if (!ae.ovlRecordsReachError() && ae.hasAbsState(call) && !ae.getAbstractState(call).isBottom())
                        QueryLedger::instance().alarm(call, nullptr, "assert");
                }
    }
    if (Options::BufferOverflowCheck())
        SVFUtil::outs() << "AE_MEMRULE_UNRESOLVED n=" << BufOverflowDetector::unresolvedMemRules() << "\n";
    QueryLedger::instance().write();

    AndersenWaveDiff::releaseAndersenWaveDiff();
    LLVMModuleSet::releaseLLVMModuleSet();

    return 0;
}
