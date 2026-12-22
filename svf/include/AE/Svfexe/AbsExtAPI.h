//===- AbsExtAPI.h -- Abstract Interpretation External API handler-----//
//
//                     SVF: Static Value-Flow Analysis
//
// Copyright (C) <2013->  <Yulei Sui>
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


//  Created on: Sep 9, 2024
//      Author: Xiao Cheng, Jiawei Wang
//
#pragma once

#include <cstdint>
#include <functional>
#include <optional>

#include "AE/Core/AddressDomain.h"
#include "AE/Core/NumericalDomain.h"
#include "AE/Svfexe/SummaryCache.h"
#include "Graphs/PAG.h"
#include "Util/GeneralType.h"

namespace SVF
{

/// Walk-model timer (Room #5006): with AE_WALK_TIME set, inclusive wall time and calls per model are
/// accumulated and printed to stderr at exit as AE_WALK_TIME lines. Off: one cached getenv test per call.
enum class WalkTimer : unsigned { Strlen, StringCopy, Memcpy, Memset, WeakenByteCopy, Count };
class WalkTimerScope
{
public:
    explicit WalkTimerScope(WalkTimer which);
    ~WalkTimerScope();
    WalkTimerScope(const WalkTimerScope&) = delete;
    WalkTimerScope& operator=(const WalkTimerScope&) = delete;
private:
    WalkTimer which_;
    std::int64_t start_ = -1;
};

class AbstractInterpretation;
class CallICFGNode;
class ICFGNode;
class LoadStmt;

/**
 * @class AbsExtAPI
 * @brief Handles external API calls and manages abstract states.
 */
class AbsExtAPI
{
public:
    /**
     * @enum ExtAPIType
     * @brief Enumeration of external API types.
     */
    enum ExtAPIType
    {
        UNCLASSIFIED,
        MEMCPY,
        MEMSET,
        STRCPY,
        STRCAT
    };

    // Only AbstractInterpretation may construct the single owned AbsExtAPI
    // instance (reachable through its private getUtils()). Keeping the
    // constructor private prevents external callers from creating their own
    // AbsExtAPI and invoking handleExtAPI()/handleMemcpy()/... directly.
    friend class AbstractInterpretation;

private:
    /**
     * @brief Constructor for AbsExtAPI.
     * @param ae Reference to the AbstractInterpretation instance.
     */
    AbsExtAPI(AbstractInterpretation* ae);

public:
    /**
     * @brief Initializes the external function map.
     */
    void initExtFunMap();

    /**
     * @brief Reads a string from the abstract state.
     * @param as Reference to the abstract state.
     * @param rhs Pointer to the SVF variable representing the string.
     * @return The string value.
     */
    std::string strRead(const ValVar* rhs, const ICFGNode* node);

    std::optional<SVF::AddressSet> hostedArgvContents(const LoadStmt* load);

    /**
     * @brief Handles an external API call.
     * @param call Pointer to the call ICFG node.
     */
    void handleExtAPI(const CallICFGNode* call);
    /// Writes of an external call without a write model (Room #2253).
    void applyExternalWrites(const CallICFGNode* call);
    /// AliasOut slots and unknown pointer returns, after the call returns.
    void applyExternalAliasOutputs(const RetICFGNode* ret);
    void refinePointerReturn(const FunObjVar* fun, AddressSet& addresses) const;
    static ExtAPIType classifyMemoryTransfer(const FunObjVar* fun);

    // --- Shared primitives used by string/memory handlers ---

    /// Return a capacity bound after checking the entire read.
    std::optional<s64_t> checkedStrlenCap(const ValVar* value, const ICFGNode* node,
                                         const SVF::Interval& scannedLength);

    /// Raw scan from the transfer immediately preceding this detector visit.
    SVF::Interval strlenReadLength(const CallICFGNode* call);

    /// Calculate the length of a null-terminated string in abstract state.
    /// Coarse strlen result value (Room #5006): [0, max allocation size - 1] or [0, +inf), no walk.
    SVF::Interval coarseStrlenValue(const ValVar* var, const ICFGNode* node);
    SVF::Interval getStrlen(const ValVar* strValue,
                            const ICFGNode* node);

    Interval getStringLastByte(const CallICFGNode* call, const Interval& length);

    // --- String/memory operation handlers ---

    void handleStrcpy(const CallICFGNode* call);
    void handleStrcat(const CallICFGNode* call);
    void handleStrncat(const CallICFGNode* call);
    void handleMemcpy(const ValVar* dst, const ValVar* src,
                      const SVF::Interval& len, u32_t start_idx,
                      const ICFGNode* node);
    void handleMemset(const ValVar* dst,
                      const SVF::Interval& element,
                      const SVF::Interval& len,
                      const ICFGNode* node);

    /**
     * @brief Gets the range limit from a type.
     * @param type Pointer to the SVF type.
     * @return The interval value representing the range limit.
     */
    SVF::Interval getRangeLimitFromType(const SVFType* type);

    void collectCheckPoint();
    void checkPointAllSet();

    /// For CI check (journaled for the summary cache).
    summary::JournaledSet<Set<const CallICFGNode*>> checkpoints{"checkpoints", 35};

private:
    // The transfer and detector have no intervening writes to the inspected
    // Box memory, argument value, or object lifetimes. Reset on every call.
    std::optional<std::pair<const CallICFGNode*, Interval>>& lastStrlenRead();
    u32_t getStringElementSize(const ValVar* var, const ICFGNode* node);
    Location getStringField(const ObjVar& object, u32_t index);
    Interval getStrncatLength(const CallICFGNode* call);
    void handleStringCopy(const CallICFGNode* call, const Interval& length,
                          const Interval& start);
    /// I-011 hole A: a free of `any` may free every heap base the argument may point to (Andersen), or every heap
    /// base when that set holds the black hole, an external result (dummy object), or no argument is given.
    void freeAnyHeap(const CallICFGNode* call, const SVFVar* argument);

protected:
    AbstractInterpretation*
    ae;       ///< Owning AbstractInterpretation; provides state access.
    PAG* svfir; ///< Pointer to the SVF intermediate representation.
    ICFG* icfg;   ///< Pointer to the interprocedural control flow graph.
    Map<std::string, std::function<void(const CallICFGNode*)>>
    func_map; ///< Map of function names to handlers.
};

} // namespace SVF
