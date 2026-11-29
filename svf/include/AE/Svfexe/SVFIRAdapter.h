//===- SVFIRAdapter.h -- PAG to abstract-domain symbols ----*- C++ -*-===//
//
//                     SVF: Static Value-Flow Analysis
//
// Copyright (C) <2013->  <Yulei Sui>
//
// This program is free software: you can redistribute it and/or modify
// it under the terms of the GNU Affero General Public License as published by
// the Free Software Foundation, either version 3 of the License, or
// (at your option) any later version.
//
// This program is distributed in the hope that it will be useful,
// but WITHOUT ANY WARRANTY; without even the implied warranty of
// MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE. See the
// GNU Affero General Public License for more details.
//
// You should have received a copy of the GNU Affero General Public License
// along with this program. If not, see <http://www.gnu.org/licenses/>.
//
// Contributors: Jiawei Yang
//
//===----------------------------------------------------------------------===//

#ifndef SVF_AE_SVFIR_ADAPTER_H
#define SVF_AE_SVFIR_ADAPTER_H

#include "AE/Core/BoxAddressDomain.h"

#include <cstdint>
#include <functional>
#include <utility>
#include <map>
#include <set>
#include <unordered_map>
#include <vector>

namespace SVF
{

class FunObjVar;
class ObjVar;
class PAG;
class ValVar;
class SVFVar;
class LoadStmt;
class ICFGNode;

/// Owns the IR-specific identity mapping. Abstract-domain states only see
/// Variable and Location; they never depend on SVF NodeID or PAG classes.
class SVFIRAdapter
{
public:
    explicit SVFIRAdapter(const PAG& svfir);

    /// PAG's double projection can overflow for extended FP constants.
    /// Such values have no rational singleton; retain an unconstrained number.
    static SVF::Interval floatingConstant(double value);

    /// Strip truth-preserving Boolean casts and complements. The polarity
    /// describes the value required of the returned condition.
    static const SVFVar* booleanCondition(const SVFVar* value, bool& taken);

    /// Whether the load's memory is unchanged along the intra-block chain.
    static bool loadedMemoryStillCurrent(const LoadStmt* load, const ICFGNode* node);

    bool contains(const ValVar& value) const;
    bool contains(const ObjVar& object) const;

    SVF::Variable variable(const ValVar& value) const;
    const ValVar* value(SVF::Variable variable) const;
    SVF::Location location(const ObjVar& object) const;
    SVF::Variable contentVariable(const ObjVar& object) const;
    const ObjVar* contentObject(SVF::Variable variable) const;
    bool isPointer(SVF::Variable variable) const;
    const ObjVar& object(SVF::Location location) const;
    /// Allocate an analysis-internal numerical coordinate with no PAG
    /// counterpart. MemorySSA content versions use ObjectContent storage;
    /// allocation sizes and pointer offsets use Value storage.
    SVF::Variable syntheticVariable(
        const SVF::NumericType& type,
        SVF::Variable::Role role = SVF::Variable::Role::Value) const;
    bool isSynthetic(SVF::Variable variable) const
    {
        return syntheticVariables_.count(variable.id()) != 0;
    }
    /// Sparrow's Size(a): element count of the latest allocation of a base
    /// object (synthetic integer coordinate, created on first request).
    SVF::Variable sizeVariable(const ObjVar& base) const;
    const ObjVar* sizeObject(SVF::Variable variable) const;
    /// Objects whose content coordinate was created after `frontier`.
    std::vector<const ObjVar*> objectsRegisteredAfter(SVF::Variable frontier) const;
    SVF::Variable firstObjectContentVariable() const
    {
        return SVF::Variable(firstObjectContentVariableId_,
                             SVF::NumericType::integer(),
                             SVF::Variable::Role::ObjectContent);
    }

    const SVF::MemoryLayout& memoryLayout() const
    {
        return memoryLayout_;
    }

    void setObjectRegistration(std::function<void(const ObjVar&, SVF::Variable)> registration)
    {
        objectRegistration_ = std::move(registration);
    }

    /// D-005 item 3: after V is frozen, a field object first seen by the main
    /// analysis whose base is not constant data shares one summary coordinate
    /// S(o) of its base, updated weakly only.
    void freezeRuntimeFields() const
    {
        runtimeFieldsFrozen_ = true;
    }
    bool isRuntimeFieldSummary(const ObjVar& object) const
    {
        return summarizedFields_.count(&object) != 0;
    }
    std::size_t summarizedFieldCount() const
    {
        return summarizedFields_.size();
    }
    std::size_t summaryCount() const
    {
        return runtimeFieldSummaries_.size();
    }

private:
    struct ObjectBinding
    {
        SVF::Location location;
        SVF::Variable content;
    };

    const ObjectBinding& registerObject(const ObjVar& object) const;

    std::map<const ValVar*, SVF::Variable> variables_;
    std::vector<const ValVar*> valuesByVariableId_;
    mutable std::unordered_map<const ObjVar*, ObjectBinding> objectBindings_;
    // Location zero is reserved for null. All other IDs are assigned in
    // insertion order, including fields that share a content variable.
    mutable std::vector<const ObjVar*> objectsByLocationId_{nullptr};
    mutable std::vector<const ObjVar*> contentObjectsByVariableId_;
    mutable SVF::MemoryLayout memoryLayout_;
    mutable std::uint64_t nextVariableId_ = 1;
    mutable std::set<std::uint32_t> syntheticVariables_;
    mutable std::map<const ObjVar*, SVF::Variable> sizeVariables_;
    mutable std::map<std::uint32_t, const ObjVar*> sizeObjects_;
    mutable bool runtimeFieldsFrozen_ = false;
    mutable std::map<const ObjVar*, SVF::Variable> runtimeFieldSummaries_;
    mutable std::set<const ObjVar*> summarizedFields_;
    std::function<void(const ObjVar&, SVF::Variable)> objectRegistration_;
    std::uint32_t firstObjectContentVariableId_ = 1;
};

} // namespace SVF

#endif // SVF_AE_SVFIR_ADAPTER_H
