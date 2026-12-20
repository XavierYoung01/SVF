//===- DetStaticDump.h -- static id maps for the determinism check ---------//
//
// DET.md §3 "Static ids to verify" (Boss #6301, Reviewer #6345): build the
// SVFIR, Andersen, the call graph, the ICFG, the SVFG and the sparse routes
// twice with ASLR on, write every id map as text, and diff the files.
// Diagnostic only: AE_DET_STATIC_DUMP=<file> enables it; with the variable
// unset nothing is computed.
//
//===----------------------------------------------------------------------===//

#ifndef INCLUDE_AE_SVFEXE_DETSTATICDUMP_H_
#define INCLUDE_AE_SVFEXE_DETSTATICDUMP_H_

#include "Util/GeneralType.h"

namespace SVF
{
class PAG;
class ICFG;
class SVFG;
class SparseObjGraph;
class AEWTO;

/// Write the id maps to `file`. Every section lists entities in id order;
/// where a container's own order is the thing being checked (route inputs,
/// out-edge sets) it is printed as stored.
void detStaticDump(const std::string& file, PAG& pag, ICFG& icfg, AEWTO& pre,
                   const SVFG& svfg, const SparseObjGraph* routes);

} // namespace SVF

#endif
