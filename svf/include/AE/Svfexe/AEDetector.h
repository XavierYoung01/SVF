//===- AEDetector.h -- Vulnerability Detectors---------------------------------//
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


//
//  Created on: May 1, 2025
//      Author: Xiao Cheng, Jiawei Wang, Mingxiu Wang
//
#pragma once
#include <mutex>
#include "AE/Core/HotCounters.h"
#include <optional>
#include "AE/Svfexe/QueryLedger.h"
#include "AE/Svfexe/SummaryCache.h"
#include <functional>
#include <atomic>
#include <Graphs/PAG.h>
#include "AE/Core/AddressDomain.h"
#include "AE/Core/NumericalDomain.h"
#include <limits>
#include "Util/SVFBugReport.h"

namespace SVF
{
/// Bug reports and ledger alarms from tasks of the pre-scheduled runtime.
inline std::recursive_mutex& detectorReportMutex()
{
    static std::recursive_mutex mutex;
    return mutex;
}

/// The GEP-offset table is keyed by field object, which the task DAG does not
/// order; under the pre-scheduled runtime every access holds this lock, and a
/// value is copied out under it.
struct GepOffsetLock
{
    std::unique_lock<std::recursive_mutex> lock;
    GepOffsetLock()
    {
        static std::recursive_mutex mutex;
        if (pre::inPhase())
            lock = std::unique_lock<std::recursive_mutex>(mutex);
    }
};


class AbstractInterpretation;

/**
 * @class AEDetector
 * @brief Base class for all detectors.
 */
class AEDetector
{
public:
    /**
     * @enum DetectorKind
     * @brief Enumerates the types of detectors available.
     */
    enum DetectorKind
    {
        BUF_OVERFLOW,   ///< Detector for buffer overflow issues.
        NULL_DEREF,  ///< Detector for nullptr dereference issues.
        UNKNOWN,    ///< Default type if the kind is not specified.
    };

    /// v2.4.3 (Boss #4106): how a detector treats an external call. Checked:
    /// the detector's check runs (Safe or May). UncheckedPointer: a pointer is
    /// passed but nothing checks it (Unknown). NoPointer: no query, no row.
    enum class ExtCallClass
    {
        Checked,
        UncheckedPointer,
        NoPointer,
        NoAccess,  ///< named intrinsic that never reads or writes through its pointer (Boss #4136.1): no row
    };
    /// The detector's class for an external call; the census uses the same test.
    static ExtCallClass classifyExtCall(const CallICFGNode* call, DetectorKind kind);
    /// MEMCPY, MEMSET, STRCPY, STRCAT or UNCLASSIFIED (AbsExtAPI::ExtAPIType),
    /// from the ExtAPI annotations and, for LLVM's memory intrinsics, the name.
    static int memoryApiType(const CallICFGNode* call);
    static const char* extCallClassName(ExtCallClass c);

    /**
     * @brief Constructor initializes the detector kind to UNKNOWN.
     */
    AEDetector(): kind(UNKNOWN) {}

    /**
     * @brief Virtual destructor for safe polymorphic use.
     */
    virtual ~AEDetector() = default;

    /**
     * @brief Check if the detector is of the UNKNOWN kind.
     * @param detector Pointer to the detector.
     * @return True if the detector is of type UNKNOWN, false otherwise.
     */
    static bool classof(const AEDetector* detector)
    {
        return detector->getKind() == AEDetector::UNKNOWN;
    }

    /**
     * @brief Pure virtual function for detecting issues within a node.
     * @param as Reference to the abstract state.
     * @param node Pointer to the ICFG node.
     */
    virtual void detect(const ICFGNode* node) = 0;

    /**
     * @brief Pure virtual function for handling stub external API calls. (e.g. UNSAFE_BUFACCESS)
     * @param call Pointer to the ext call ICFG node.
     */
    virtual void handleStubFunctions(const CallICFGNode* call) = 0;

    /**
     * @brief Pure virtual function to report detected bugs.
     */
    virtual void reportBug() = 0;

    /// Keep detector transfer effects in a preliminary solve without emitting alarms.
    void silenceFindings() { reportFindings_ = false; }

    /**
     * @brief Get the kind of the detector.
     * @return The kind of the detector.
     */
    DetectorKind getKind() const
    {
        return kind;
    }

protected:
    DetectorKind kind;
    bool reportFindings_ = true; ///< The kind of the detector.
};

/**
 * @class BufOverflowDetector
 * @brief Detector for identifying buffer overflow issues.
 */
class BufOverflowDetector : public AEDetector
{
    friend class AbstractInterpretation;
public:
    struct BufferOverflowInfo
    {
        Interval bufferSize = Interval::singleton(Rational(0));
        Interval accessOffset = Interval::singleton(Rational(0));
    };

    struct RangeObservation
    {
        const ICFGNode* node;
        const GepStmt* gep;
        const SVFVar* pointer;
        const SVFVar* count;
        const BaseObjVar* allocation;
        const AddrStmt* address;
        Interval baseOffset;
        Interval relativeLastByte;
        const ObjVar* target = nullptr;
    };
    using RangeObserver = std::function<void(const RangeObservation&)>;
    /// v2.4.3: MEMCPY/MEMSET calls left unchecked (no rule, or a rule index past
    /// the call's arguments). Each records May in a ledger detector.
    static std::size_t unresolvedMemRules() { return unresolvedMemRules_.load(); }
    BufOverflowDetector(AbstractInterpretation& analysis, RangeObserver observer)
        : BufOverflowDetector()
    {
        analysis_ = &analysis;
        observer_ = std::move(observer);
    }

    /**
     * @brief Constructor initializes the detector kind to BUF_OVERFLOW and sets up external API buffer overflow rules.
     */
    BufOverflowDetector()
    {
        kind = BUF_OVERFLOW;
        initExtAPIBufOverflowCheckRules();
    }

    /**
     * @brief Destructor.
     */
    ~BufOverflowDetector() = default;

    /**
     * @brief Check if the detector is of the BUF_OVERFLOW kind.
     * @param detector Pointer to the detector.
     * @return True if the detector is of type BUF_OVERFLOW, false otherwise.
     */
    static bool classof(const AEDetector* detector)
    {
        return detector->getKind() == AEDetector::BUF_OVERFLOW;
    }

    /**
     * @brief Updates the offset of a GEP object from its base.
     * @param as Reference to the abstract state.
     * @param gepAddrs Address value for GEP.
     * @param objAddrs Address value for the object.
     * @param offset The interval value of the offset.
     */
    void updateGepObjOffsetFromBase(const ICFGNode* node,
                                    const AddressSet& gepAddrs,
                                    const AddressSet& objAddrs,
                                    const Interval& offset);

    /**
     * @brief Detect buffer overflow issues within a node.
     * @param as Reference to the abstract state.
     * @param node Pointer to the ICFG node.
     */
    void detect(const ICFGNode*) override;

    /**
     * @brief Handles external API calls related to buffer overflow detection.
     * @param call Pointer to the call ICFG node.
     */
    void handleStubFunctions(const CallICFGNode*) override;

    /**
     * @brief Adds an offset to a GEP object.
     * @param obj Pointer to the GEP object.
     * @param offset The interval value of the offset.
     */
    void addToGepObjOffsetFromBase(const GepObjVar* obj, const Interval& offset)
    {
        GepOffsetLock lock;
        const auto& offsets = std::as_const(gepObjOffsetFromBase);
        const auto old = offsets.find(obj);
        if (old != offsets.end() && old->second == offset)
            return;
        gepObjOffsetFromBase.insert_or_assign(obj, offset);
        gepOffsetRevision_ = static_cast<std::uint64_t>(gepOffsetRevision_) + 1;
    }

    std::uint64_t gepOffsetRevision() const
    {
        // Memo checks read the revision while other tasks add offsets.
        GepOffsetLock lock;
        return gepOffsetRevision_;
    }

    /**
     * @brief Checks if a GEP object has an associated offset.
     * @param obj Pointer to the GEP object.
     * @return True if the GEP object has an offset, false otherwise.
     */
    bool hasGepObjOffsetFromBase(const GepObjVar* obj) const
    {
        GepOffsetLock lock;
        return gepObjOffsetFromBase.find(obj) != gepObjOffsetFromBase.end();
    }

    /**
     * @brief Retrieves the offset of a GEP object from its base.
     * @param obj Pointer to the GEP object.
     * @return The interval value of the offset.
     */
    Interval getGepObjOffsetFromBase(const GepObjVar* obj) const;

    /**
     * @brief Retrieves the access offset for a given object and GEP statement.
     * @param as Reference to the abstract state.
     * @param objId The ID of the object.
     * @param gep Pointer to the GEP statement.
     * @return The interval value of the access offset.
     */
    Interval getAccessOffset(NodeID objId, const GepStmt* gep);

    /**
     * @brief Reports a bug and formats its description for new locations.
     * @param node Pointer to the ICFG node where the bug was detected.
     */
    void addBugToReporter(const ICFGNode* node, const SVFStmt* stmt = nullptr)
    {
        addBugToReporter(node, BufferOverflowInfo{}, stmt);
    }

    /// Report an OOB alarm with the buffer size and offset from its check.
    void addBugToReporter(const ICFGNode* node, const BufferOverflowInfo& info,
                          const SVFStmt* stmt = nullptr)
    {
        if (observer_ || !reportFindings_)
            return;
        hot::CountedLock<std::recursive_mutex> reportLock(detectorReportMutex(), hot::LockDetector);
        // A summary-cache effect; the ledger alarm below is part of it.
        summary::Journal::effect([this, node, info, stmt]
        {
            addBugToReporter(node, info, stmt);
        }, [&]
        {
            return static_cast<std::uint64_t>(std::hash<std::string>{}(
                                                  "bug-overflow|" + std::to_string(node->getId()) + "|" +
                                                  std::to_string(stmt ? stmt->getEdgeID() : 0) + "|" +
                                                  info.bufferSize.toString() + "|" + info.accessOffset.toString()));
        });
        summary::Journal::Quiet quiet;
        QueryLedger::instance().alarm(node, stmt, "buffer-overflow");

        GenericBug::EventStack eventStack;
        SVFBugEvent sourceInstEvent(SVFBugEvent::EventType::SourceInst, node);
        eventStack.push_back(sourceInstEvent); // Add the source instruction event to the event stack

        if (eventStack.empty())
        {
            return; // If the event stack is empty, return early
        }

        std::string loc = eventStack.back().getEventLoc(); // Get the location of the last event in the stack

        // Check if the bug at this location has already been reported
        if (bugLoc.find(loc) != bugLoc.end())
        {
            return; // If the bug location is already reported, return early
        }
        else
        {
            bugLoc.insert(loc); // Otherwise, mark this location as reported
        }

        recoder.addAbsExecBug(GenericBug::FULLBUFOVERFLOW, eventStack,
                              info.bufferSize, info.accessOffset);
        nodeToBugInfo[node] = stmt ? stmt->toString() : node->toString();
    }

    /**
     * @brief Reports all detected buffer overflow bugs.
     */
    void reportBug() override
    {
        if (!nodeToBugInfo.empty())
        {
            std::cerr << "######################Buffer Overflow (" + std::to_string(nodeToBugInfo.size())
                      + " found)######################\n";
            std::cerr << "---------------------------------------------\n";
            for (const auto& it : nodeToBugInfo)
            {
                std::cerr << it.second << "\n---------------------------------------------\n";
            }
        }
    }

    /**
     * @brief Initializes external API buffer overflow check rules.
     */
    void initExtAPIBufOverflowCheckRules();

    /**
     * @brief Handles external API calls related to buffer overflow detection.
     * @param as Reference to the abstract state.
     * @param call Pointer to the call ICFG node.
     */
    void detectExtAPI(const CallICFGNode *call);

    /**
     * @brief Checks if memory can be safely accessed.
     * @param value Pointer to the SVF var.
     * @param len The interval value representing the length of the memory access.
     * @param node The ICFG node providing context.
     * @return True if the memory access is safe, false otherwise.
     */
    bool canSafelyAccessMemory(const ValVar *value, const Interval &len,
                               const ICFGNode* node, BufferOverflowInfo* info = nullptr,
                               const SVFVar* count = nullptr);

private:
    static inline std::atomic<std::size_t> unresolvedMemRules_{0};
    /**
     * @brief Detects buffer overflow in 'strcat' function calls.
     * @param call Pointer to the call ICFG node.
     * @return True if a buffer overflow is detected, false otherwise.
     */
    bool detectStrcat(const CallICFGNode *call, BufferOverflowInfo& info);

    /**
     * @brief Detects buffer overflow in 'strcpy' function calls.
     * @param call Pointer to the call ICFG node.
     * @return True if a buffer overflow is detected, false otherwise.
     */
    bool detectStrcpy(const CallICFGNode *call, BufferOverflowInfo& info);

private:
    AbstractInterpretation& analysis() const;
    void joinGepOffsets(const ICFGNode* node, const SVF::AddressSet& objAddrs,
                        const Interval& offset);
    AbstractInterpretation* analysis_ = nullptr;
    RangeObserver observer_;
    summary::JournaledMap<Map<const GepObjVar*, Interval>> gepObjOffsetFromBase{"gep-offsets", 25};
    summary::JournaledMap<Map<const GepObjVar*, u32_t>> gepOffsetGrowth{"gep-offset-growth", 25};
    summary::JournaledValue<std::uint64_t> gepOffsetRevision_{"gep-offset-revision", 0, 24};
    Map<std::string, std::vector<std::pair<u32_t, u32_t>>> extAPIBufOverflowCheckRules; ///< Rules for checking buffer overflows in external APIs.
    Set<std::string> bugLoc; ///< Set of locations where bugs have been reported.
    SVFBugReport recoder; ///< Recorder for abstract execution bugs.
    Map<const ICFGNode*, std::string> nodeToBugInfo; ///< Maps ICFG nodes to bug information.
};
class NullptrDerefDetector : public AEDetector
{
    friend class AbstractInterpretation;
public:
    NullptrDerefDetector()
    {
        kind = NULL_DEREF;
    }

    ~NullptrDerefDetector() = default;

    static bool classof(const AEDetector* detector)
    {
        return detector->getKind() == AEDetector::NULL_DEREF;
    }

    /**
     * @brief Detects nullptr dereferences issues within a node.
     * @param as Reference to the abstract state.
     * @param node Pointer to the ICFG node.
     */
    void detect(const ICFGNode* node) override;

    /**
     * @brief Handles external API calls related to nullptr dereferences.
     * @param call Pointer to the call ICFG node.
     */
    void handleStubFunctions(const CallICFGNode* call) override;

    /**
    * @brief Reports a bug and formats its description for new locations.
    * @param node Pointer to the ICFG node where the bug was detected.
    */
    void addBugToReporter(const ICFGNode* node, const SVFStmt* stmt = nullptr)
    {
        if (!reportFindings_)
            return;
        hot::CountedLock<std::recursive_mutex> reportLock(detectorReportMutex(), hot::LockDetector);
        summary::Journal::effect([this, node, stmt]
        {
            addBugToReporter(node, stmt);
        }, [&]
        {
            return static_cast<std::uint64_t>(std::hash<std::string>{}(
                                                  "bug-null|" + std::to_string(node->getId()) + "|" +
                                                  std::to_string(stmt ? stmt->getEdgeID() : 0)));
        });
        summary::Journal::Quiet quiet;
        QueryLedger::instance().alarm(node, stmt, "null-dereference");
        GenericBug::EventStack eventStack;
        SVFBugEvent sourceInstEvent(SVFBugEvent::EventType::SourceInst, node);
        eventStack.push_back(sourceInstEvent); // Add the source instruction event to the event stack

        if (eventStack.empty())
        {
            return; // If the event stack is empty, return early
        }
        std::string loc = eventStack.back().getEventLoc(); // Get the location of the last event in the stack

        // Check if the bug at this location has already been reported
        if (bugLoc.find(loc) != bugLoc.end())
        {
            return; // If the bug location is already reported, return early
        }
        else
        {
            bugLoc.insert(loc); // Otherwise, mark this location as reported
        }
        recoder.addAbsExecBug(GenericBug::FULLNULLPTRDEREFERENCE, eventStack);
        nodeToBugInfo[node] = stmt ? stmt->toString() : node->toString();
    }

    /**
     * @brief Reports all detected nullptr dereference bugs.
     */
    void reportBug() override
    {
        if (!nodeToBugInfo.empty())
        {
            std::cerr << "###################### Nullptr Dereference (" + std::to_string(nodeToBugInfo.size())
                      + " found)######################\n";
            std::cerr << "---------------------------------------------\n";
            for (const auto& it : nodeToBugInfo)
            {
                std::cerr << it.second << "\n---------------------------------------------\n";
            }
        }
    }

    /**
     * @brief Handle external API calls related to nullptr dereferences.
     * @param as Reference to the abstract state.
     * @param call Pointer to the call ICFG node.
     */
    void detectExtAPI(const CallICFGNode* call);

    bool canSafelyDerefPtr(const ValVar* ptr, const ICFGNode* node);

private:
    Set<std::string> bugLoc; ///< Set of locations where bugs have been reported.
    SVFBugReport recoder; ///< Recorder for abstract execution bugs.
    Map<const ICFGNode*, std::string> nodeToBugInfo; ///< Maps ICFG nodes to bug information.
};
}
