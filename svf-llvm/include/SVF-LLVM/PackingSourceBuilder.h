//===- PackingSourceBuilder.h -- Recover source events from LLVM ---------===//
// SPDX-License-Identifier: AGPL-3.0-or-later
#ifndef SVF_LLVM_PACKING_SOURCE_BUILDER_H
#define SVF_LLVM_PACKING_SOURCE_BUILDER_H

#include "AE/Svfexe/PublishedPacking.h"

namespace SVF
{
class LLVMModuleSet;
class PointerAnalysis;
PackingSource buildPackingSource(LLVMModuleSet& modules, PointerAnalysis& pointsTo);
}
#endif
