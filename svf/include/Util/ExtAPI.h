//===- ExtAPI.h -- External functions -----------------------------------------//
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
//===----------------------------------------------------------------------===//

/*
 * ExtAPI.h
 *
 *  Created on: July 1, 2022
 *      Author: Shuangxiang Kan
 */

#ifndef __ExtAPI_H
#define __ExtAPI_H

#include "Util/GeneralType.h"

#include <map>
#include <string>
#include <vector>

/// For a more detailed explanation of how External APIs are handled in SVF, please refer to the SVF Wiki: https://github.com/SVF-tools/SVF/wiki/Handling-External-APIs-with-extapi.c

namespace SVF
{

class FunObjVar;
class CallICFGNode;

/// How an external call writes one pointer argument (Room #2253/#2260).
struct ExternalArgWrite
{
    enum Rule : u8_t
    {
        Whole,            ///< every cell of the objects the argument points to
        Bounded,          ///< bytes [offset, offset + size * count) of those objects
        Nested,           ///< every object reachable from the argument (Andersen closure)
        AliasOut,         ///< a pointer slot set to the interior of argument `size`
        ExemptAnnotation, ///< an ExtAPI annotation models the write
        ExemptReadOnly,   ///< LLVM readonly/readnone/byval parameter
        ExemptList,       ///< reviewed read-only or separately modelled function
    };
    u32_t arg = 0;
    Rule rule = Whole;
    s32_t size = -1;  ///< argument holding the byte size (Bounded)
    s32_t count = -1; ///< argument holding an element count (fread); AliasOut flags
    enum AliasFlags : s32_t { MayBeNew = 1, MayBeNull = 2, Self = 4, WritesSource = 8 };
    s32_t aliasFlags() const
    {
        return rule == AliasOut && count > 0 ? count : 0;
    }
    bool writesSlotPointees() const
    {
        return (aliasFlags() & WritesSource) && (aliasFlags() & Self);
    }
};

class ExtAPI
{
    friend class LLVMModuleSet;
    friend class PAGBuilder;
    friend class GraphDBClient;

private:

    static ExtAPI *extOp;

    // Map SVFFunction to its annotations
    Map<const FunObjVar*, std::vector<std::string>> funObjVar2Annotations;

    Map<const CallICFGNode*, u64_t> readOnlyArgs;

    // extapi.bc file path
    static std::string extBcPath;

    ExtAPI() = default;

public:

    static ExtAPI *getExtAPI();

    static void destory();

    // Set extapi.bc file path
    static bool setExtBcPath(const std::string& path);

    // Get extapi.bc file path
    std::string getExtBcPath();

    // Get the annotation of (F)
    std::string getExtFuncAnnotation(const FunObjVar* fun, const std::string&funcAnnotation);

    const std::vector<std::string>& getExtFuncAnnotations(const FunObjVar*fun);

    // Does (F) have some annotation?
    bool hasExtFuncAnnotation(const FunObjVar* fun, const std::string&funcAnnotation);

public:

    // Does (F) have a static var X (unavailable to us) that its return points to?
    bool has_static(const FunObjVar *F);

    // Does (F) have a memcpy_like operation?
    bool is_memcpy(const FunObjVar *F);

    // Does (F) have a memset_like operation?
    bool is_memset(const FunObjVar *F);

    // Does (F) allocate a new object and return it?
    bool is_alloc(const FunObjVar *F);

    // Does (F) allocate a new object and assign it to one of its arguments?
    bool is_arg_alloc(const FunObjVar *F);

    // Does (F) allocate a new stack object and return it?
    bool is_alloc_stack_ret(const FunObjVar *F);

    // Get the position of argument which holds the new object
    s32_t get_alloc_arg_pos(const FunObjVar *F);

    // Does (F) reallocate a new object?
    bool is_realloc(const FunObjVar *F);

    bool is_ext(const FunObjVar* funObjVar);

    /// Unannotated external writes (Room #2253). Kind of callee: 0 none,
    /// 1 declaration, 2 extapi.c body without a write model.
    enum ExternalWriteKind : u8_t { NoExternalWrite = 0, ExternalDeclaration = 1, ExternalBody = 2 };
    ExternalWriteKind externalWriteKind(const FunObjVar* callee);
    /// Pointer arguments of a direct call and how the call writes them.
    /// Empty when the callee is not an external without a write model.
    std::vector<ExternalArgWrite> externalArgWrites(const CallICFGNode* call);
    /// Globals the callee writes (getopt: optind, optarg, optopt).
    const std::vector<std::string>& externalGlobalWrites(const FunObjVar* callee);
    /// The callee writes library-owned globals this model leaves out (census).
    bool writesUnmodelledGlobals(const FunObjVar* callee);
    /// LLVM parameter attributes recorded by the PAG builder.
    void setReadOnlyArgs(const CallICFGNode* call, u64_t mask)
    {
        readOnlyArgs[call] = mask;
    }
    static std::string externalBaseName(const std::string& name);
    /// The pointer return may be a new object unknown to the program (realpath).
    bool returnsUnknownObject(const FunObjVar* callee);
    /// Declaration-only global objects, owned by the library (Room #2773).
    void addExternalGlobal(NodeID object, const std::string& name)
    {
        externalGlobals_[object] = name;
    }
    bool isExternalGlobal(NodeID object) const
    {
        return externalGlobals_.count(object) != 0;
    }
    const std::map<NodeID, std::string>& externalGlobals() const
    {
        return externalGlobals_;
    }

private:
    std::map<NodeID, std::string> externalGlobals_;
    // Set the annotation of (F)
    void setExtFuncAnnotations(const FunObjVar* fun, const std::vector<std::string>&funcAnnotations);
};
} // End namespace SVF

#endif
