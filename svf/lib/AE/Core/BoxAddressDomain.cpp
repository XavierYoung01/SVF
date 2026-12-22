//===- BoxAddressDomain.cpp -- Box/address reduced product -------------===//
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
// Contributors: Xiao Cheng, Jiawei Wang, Jiawei Yang
//
//===----------------------------------------------------------------------===//

#include "AE/Core/BoxAddressDomain.h"

#include <cstdlib>
#include <cassert>
#include <algorithm>
#include <iterator>
#include <sstream>
#include "Util/SparseBitVector.h"

namespace SVF
{

namespace
{

std::unique_ptr<NumericalDomain> cloneNumerical(
    const NumericalDomain& numerical)
{
    std::unique_ptr<AbstractDomain> clone = numerical.clone();
    return std::unique_ptr<NumericalDomain>(
               static_cast<NumericalDomain*>(clone.release()));
}

} // namespace

BoxAddressDomain::BoxAddressDomain(
    std::unique_ptr<NumericalDomain> numerical, MemoryLayout memoryLayout,
    bool trackInitialization, AddressSetStorage addressStorage)
    : numerical_(std::move(numerical)),
      memoryLayout_(std::move(memoryLayout)),
      addresses_(AddressDomain::top(addressStorage)), lifetimes_(LifetimeDomain::bottom()),
      trackInitialization_(trackInitialization)
{
    if (!numerical_)
    {
        assert(false && "product requires a numerical domain");
        std::abort();
    }
}

BoxAddressDomain::BoxAddressDomain(
    std::unique_ptr<NumericalDomain> numerical, MemoryLayout memoryLayout,
    AddressDomain addresses, LifetimeDomain lifetimes)
    : numerical_(std::move(numerical)),
      memoryLayout_(std::move(memoryLayout)),
      addresses_(std::move(addresses)), lifetimes_(std::move(lifetimes))
{
    if (!numerical_)
    {
        assert(false && "product requires a numerical domain");
        std::abort();
    }
}

BoxAddressDomain::BoxAddressDomain(const BoxAddressDomain& other)
    : numerical_(cloneNumerical(*other.numerical_)),
      memoryLayout_(other.memoryLayout_), addresses_(other.addresses_),
      lifetimes_(other.lifetimes_), chainShadow_(other.chainShadow_),
      allocationSizes_(other.allocationSizes_), walkMarkers_(other.walkMarkers_),
      trackInitialization_(other.trackInitialization_),
      numericalInitialization_(other.numericalInitialization_),
      addressInitialization_(other.addressInitialization_)
{
}

BoxAddressDomain& BoxAddressDomain::operator=(const BoxAddressDomain& other)
{
    if (this == &other)
        return *this;
    numerical_ = cloneNumerical(*other.numerical_);
    memoryLayout_ = other.memoryLayout_;
    addresses_ = other.addresses_;
    lifetimes_ = other.lifetimes_;
    chainShadow_ = other.chainShadow_;
    allocationSizes_ = other.allocationSizes_;
    walkMarkers_ = other.walkMarkers_;
    trackInitialization_ = other.trackInitialization_;
    numericalInitialization_ = other.numericalInitialization_;
    addressInitialization_ = other.addressInitialization_;
    return *this;
}

static bool mayBeInitialized(InitializationState state)
{
    return (static_cast<unsigned>(state) &
            static_cast<unsigned>(InitializationState::Initialized)) != 0;
}

static bool mayBeUninitialized(InitializationState state)
{
    return (static_cast<unsigned>(state) &
            static_cast<unsigned>(InitializationState::Uninitialized)) != 0;
}

static InitializationState joinInitialization(InitializationState lhs,
        InitializationState rhs)
{
    return static_cast<InitializationState>(static_cast<unsigned>(lhs) |
                                            static_cast<unsigned>(rhs));
}

static std::vector<Variable> mergedVariables(
    const std::vector<Variable>& lhs, const std::vector<Variable>& rhs)
{
    std::vector<Variable> result;
    result.reserve(lhs.size() + rhs.size());
    std::set_union(lhs.begin(), lhs.end(), rhs.begin(), rhs.end(),
                   std::back_inserter(result));
    return result;
}

Interval BoxAddressDomain::interval(Variable variable) const
{
    if (isBottomDomain() || (trackInitialization_ &&
                             !mayBeInitialized(numericalInitialization_.value(variable))))
        return Interval::bottom();
    return numerical_->bound(variable);
}

bool BoxAddressDomain::numericalMayBeUninitialized(Variable variable) const
{
    return trackInitialization_ &&
           mayBeUninitialized(numericalInitialization_.value(variable));
}

void BoxAddressDomain::addUninitializedNumericalAlternative(Variable variable)
{
    if (!trackInitialization_ || isBottomDomain())
        return;
    numericalInitialization_.assign(
        variable,
        joinInitialization(numericalInitialization_.value(variable),
                           InitializationState::Uninitialized));
}

void BoxAddressDomain::addUninitializedAddressAlternative(Variable variable)
{
    if (!trackInitialization_ || isBottomDomain())
        return;
    addressInitialization_.assign(variable,
        joinInitialization(addressInitialization_.value(variable),
                           InitializationState::Uninitialized));
}

AddressSet BoxAddressDomain::addressSet(Variable variable) const
{
    if (isBottomDomain() || (trackInitialization_ &&
                             !mayBeInitialized(addressInitialization_.value(variable))))
        return AddressSet::bottom();
    return addresses_.addressSet(variable);
}

bool BoxAddressDomain::hasValue(Variable variable) const
{
    if (isBottomDomain())
        return false;
    if (trackInitialization_)
        return mayBeInitialized(numericalInitialization_.value(variable)) ||
               mayBeInitialized(addressInitialization_.value(variable));
    return !numerical_->bound(variable).isTop() ||
           !addresses_.addressSet(variable).isTop();
}

const Interval& BoxAddressDomain::boxInterval(Variable variable) const
{
    static const Interval bottom = Interval::bottom();
    if (isBottomDomain() || (trackInitialization_ &&
                             !mayBeInitialized(numericalInitialization_.value(variable))))
        return bottom;
    return static_cast<const BoxDomain&>(*numerical_).boundAt(variable);
}

bool BoxAddressDomain::hasSameValue(Variable variable,
                                    const BoxAddressDomain& other) const
{
    if (numerical_->kind() != DomainKind::Box ||
            other.numerical_->kind() != DomainKind::Box)
        return interval(variable) == other.interval(variable) &&
               addressSet(variable) == other.addressSet(variable);
    const Interval& left = boxInterval(variable);
    const Interval& right = other.boxInterval(variable);
    return (&left == &right || left == right) &&
           addressSet(variable) == other.addressSet(variable);
}

const Interval* BoxAddressDomain::allocationSize(std::uint32_t base) const
{
    if (!allocationSizes_)
        return nullptr;
    const auto found = allocationSizes_->find(base);
    return found == allocationSizes_->end() ? nullptr : &found->second;
}

void BoxAddressDomain::observeAllocationSize(std::uint32_t base, const Interval& size)
{
    const auto* previous = allocationSize(base);
    if (previous && size.isSubsetOf(*previous))
        return;
    if (!allocationSizes_)
        allocationSizes_ = std::make_shared<AllocationSizes>();
    else if (!allocationSizes_.unique())
        allocationSizes_ = std::make_shared<AllocationSizes>(*allocationSizes_);
    auto [entry, inserted] = allocationSizes_->try_emplace(base, size);
    if (!inserted)
        entry->second.joinWith(size);
}

bool BoxAddressDomain::allocationSizesCoveredBy(const BoxAddressDomain& other) const
{
    if (!allocationSizes_ || allocationSizes_ == other.allocationSizes_)
        return true;
    for (const auto& [base, size] : *allocationSizes_)
    {
        const auto* bound = other.allocationSize(base);
        if (!bound || !size.isSubsetOf(*bound))
            return false;
    }
    return true;
}

bool BoxAddressDomain::sameAllocationSizes(const BoxAddressDomain& other) const
{
    if (allocationSizes_ == other.allocationSizes_)
        return true;
    return allocationSizes_ && other.allocationSizes_ &&
           *allocationSizes_ == *other.allocationSizes_;
}

void BoxAddressDomain::combineAllocationSizes(const BoxAddressDomain& other, Combination operation)
{
    if (allocationSizes_ == other.allocationSizes_)
        return;
    const bool meet = operation == Combination::Meet;
    if (!allocationSizes_ || !other.allocationSizes_)
    {
        if (meet || !allocationSizes_)
            allocationSizes_ = meet ? nullptr : other.allocationSizes_;
        return;
    }
    if (!meet && other.allocationSizesCoveredBy(*this))
        return;
    auto merged = std::make_shared<AllocationSizes>(*allocationSizes_);
    if (meet)
    {
        for (auto it = merged->begin(); it != merged->end();)
        {
            const auto* incoming = other.allocationSize(it->first);
            if (incoming)
                it->second.meetWith(*incoming);
            if (!incoming || it->second.isBottom())
                it = merged->erase(it);
            else
                ++it;
        }
    }
    else
    {
        for (const auto& [base, size] : *other.allocationSizes_)
        {
            auto [entry, inserted] = merged->try_emplace(base, size);
            if (!inserted && operation == Combination::Widen)
                entry->second.widenWith(size);
            else if (!inserted)
                entry->second.joinWith(size);
        }
    }
    allocationSizes_ = merged->empty() ? nullptr : std::move(merged);
}

const BoxAddressDomain::WalkMarker* BoxAddressDomain::walkMarker(std::uint32_t base) const
{
    if (!walkMarkers_)
        return nullptr;
    const auto found = walkMarkers_->find(base);
    return found == walkMarkers_->end() ? nullptr : &found->second;
}

BoxAddressDomain::WalkMarkers& BoxAddressDomain::writableWalkMarkers()
{
    if (!walkMarkers_)
        walkMarkers_ = std::make_shared<WalkMarkers>();
    else if (!walkMarkers_.unique())
        walkMarkers_ = std::make_shared<WalkMarkers>(*walkMarkers_);
    return *walkMarkers_;
}

void BoxAddressDomain::observeWalk(std::uint32_t base, WalkEffect effect,
                                  WalkFields represented, bool replaces)
{
    if (isBottomDomain())
        return;
    const auto* previous = walkMarker(base);
    const auto combined = replaces ? effect : (previous ? previous->effect : NoWalk) | effect;
    writableWalkMarkers().insert_or_assign(base, WalkMarker{combined, std::move(represented)});
}

void BoxAddressDomain::representWalkField(std::uint32_t base, std::uint32_t field)
{
    // Markers are shared between states copy-on-write, and other threads may
    // test the same set: read it with a private cursor (TSan 92562).
    const auto* marker = walkMarker(base);
    if (marker && !WalkFields::Reader(marker->represented).test(field))
        writableWalkMarkers().at(base).represented.set(field);
}

bool BoxAddressDomain::sameWalkMarkers(const BoxAddressDomain& other) const
{
    return walkMarkers_ == other.walkMarkers_ ||
           (walkMarkers_ && other.walkMarkers_ && *walkMarkers_ == *other.walkMarkers_);
}

bool BoxAddressDomain::walkMarkersCoveredBy(const BoxAddressDomain& other) const
{
    if (walkMarkers_ == other.walkMarkers_)
        return true;
    if (walkMarkers_)
        for (const auto& [base, marker] : *walkMarkers_)
        {
            const auto* target = other.walkMarker(base);
            if (!target || (marker.effect & ~target->effect) ||
                    !marker.represented.contains(target->represented))
                return false;
        }
    if (other.walkMarkers_)
        for (const auto& [base, marker] : *other.walkMarkers_)
            if (!(marker.effect & NoWalk) && !walkMarker(base))
                return false;
    return true;
}

void BoxAddressDomain::joinWalkMarkers(const BoxAddressDomain& other)
{
    if (walkMarkers_ == other.walkMarkers_ || other.walkMarkersCoveredBy(*this))
        return;
    auto& result = writableWalkMarkers();
    for (auto& [base, marker] : result)
    {
        if (const auto* incoming = other.walkMarker(base))
        {
            marker.effect |= incoming->effect;
            marker.represented &= incoming->represented;
        }
        else
            marker.effect |= NoWalk;
    }
    if (other.walkMarkers_)
        for (const auto& [base, marker] : *other.walkMarkers_)
            result.try_emplace(base, WalkMarker{marker.effect | NoWalk, marker.represented});
}

bool BoxAddressDomain::hasSameValues(const BoxAddressDomain& other) const
{
    if (isBottomDomain() != other.isBottomDomain())
        return false;
    if (!sameAllocationSizes(other) || !sameWalkMarkers(other))
        return false;
    const auto check = [&](const BoxAddressDomain& source, bool compare)
    {
        if (!source.trackInitialization_)
            return true;
        for (const auto* facet :
                {
                    &source.numericalInitialization_,
                    &source.addressInitialization_
                })
            for (const auto& entry : *facet->pages_)
            {
                auto bits = entry.page->uninitialized | entry.page->initialized;
                while (bits)
                {
                    const Variable variable(entry.key.id() * InitializationDomain::ValuesPerPage +
                                            countTrailingZeros(bits), entry.key.type(),
                                            entry.key.role());
                    if (compare ? !hasSameValue(variable, other)
                            : (!hasValue(variable) && other.hasValue(variable)))
                        return false;
                    bits &= bits - 1;
                }
            }
        return true;
    };
    return check(*this, true) && check(other, false);
}

bool BoxAddressDomain::isIdenticalTo(const BoxAddressDomain& other) const
{
    if (this == &other)
        return true;
    if (trackInitialization_ != other.trackInitialization_ || !sameAllocationSizes(other) ||
            !sameWalkMarkers(other))
        return false;
    const auto same = [](const AbstractDomain& left, const AbstractDomain& right)
    {
        return left.isEquivalentTo(right) == CheckResult::True;
    };
    return same(*numerical_, *other.numerical_) && same(addresses_, other.addresses_) &&
           same(lifetimes_, other.lifetimes_) &&
           (!trackInitialization_ ||
            (same(numericalInitialization_, other.numericalInitialization_) &&
             same(addressInitialization_, other.addressInitialization_)));
}

void BoxAddressDomain::setInterval(Variable variable, const Interval& value)
{
    if (isBottomDomain())
        return;
    if (value.isBottom())
        numerical_->forget(variable);
    else
        numerical_->assignBound(variable, value);
    if (trackInitialization_)
        numericalInitialization_.assign(variable, value.isBottom()
                                        ? InitializationState::Uninitialized
                                        : InitializationState::Initialized);
}

void BoxAddressDomain::setAddressSet(Variable variable, const AddressSet& value)
{
    if (isBottomDomain())
        return;
    // No payload is needed for an uninitialized facet. Full Top also has no
    // payload, but its Initialized guard keeps it distinct on reads and joins.
    if (trackInitialization_ && value.isBottom())
        addresses_.forget(variable);
    else
        addresses_.assign(variable, value);
    if (trackInitialization_)
        addressInitialization_.assign(variable, value.isBottom()
                                      ? InitializationState::Uninitialized
                                      : InitializationState::Initialized);
}

static void writeBoxCoordinate(
    NumericalDomain& numerical, AddressDomain& addresses,
    InitializationDomain& numericInitialization,
    InitializationDomain& addressInitialization, Variable target,
    const Interval& number, AddressSet pointers,
    InitializationState numericGuard, InitializationState pointerGuard)
{
    if (number.isBottom())
        numerical.forget(target);
    else
        numerical.assignBound(target, number);
    // A real interval can become empty when assigned to an integer coordinate.
    if (!numerical.isBottom())
    {
        if (pointers.isBottom())
            addresses.forget(target);
        else
            addresses.assign(target, std::move(pointers));
    }
    numericInitialization.assign(target, numericGuard);
    addressInitialization.assign(target, pointerGuard);
}

bool BoxAddressDomain::CoordinateInitialization::hasInitializedFacet() const
{
    return mayBeInitialized(numeric) || mayBeInitialized(address);
}

BoxAddressDomain::CoordinateInitialization
BoxAddressDomain::coordinateInitialization(Variable coordinate) const
{
    return {numericalInitialization_.value(coordinate),
            addressInitialization_.value(coordinate)};
}

bool BoxAddressDomain::canTransferTrackedBoxFrom(const BoxAddressDomain& source) const
{
    return trackInitialization_ && source.trackInitialization_ &&
           numerical_->kind() == DomainKind::Box &&
           source.numerical_->kind() == DomainKind::Box &&
           !isBottomDomain() && !source.isBottomDomain();
}

bool BoxAddressDomain::canImportFreshBoxFrom(const BoxAddressDomain& source) const
{
    if (!canTransferTrackedBoxFrom(source))
        return false;
    const auto& config = static_cast<const BoxDomain&>(*numerical_).config();
    const auto& sourceConfig = static_cast<const BoxDomain&>(*source.numerical_).config();
    return !config.diagnostics && config.operationCompatible(sourceConfig);
}

void BoxAddressDomain::assignBoxCoordinateFrom(Variable target,
        const BoxAddressDomain& sourceState, Variable source,
        CoordinateInitialization guards)
{
    // Snapshot the address payload before a same-state assignment mutates it.
    auto pointers = mayBeInitialized(guards.address)
                    ? sourceState.addresses_.addressSet(source) : AddressSet::bottom();
    static const Interval bottom = Interval::bottom();
    const Interval& number = mayBeInitialized(guards.numeric)
                             ? static_cast<const BoxDomain&>(*sourceState.numerical_).boundAt(source)
                             : bottom;
    writeBoxCoordinate(*numerical_, addresses_, numericalInitialization_,
                       addressInitialization_,
                       target, number, std::move(pointers), guards.numeric, guards.address);
}

bool BoxAddressDomain::importFreshBoxCoordinate(Variable coordinate,
        const BoxAddressDomain& source, CoordinateInitialization guards, bool deferBound)
{
    // The destination has the defaults from the empty flow state. Source and
    // destination share the coordinate type and integer tightening policy.
    const bool numeric = mayBeInitialized(guards.numeric);
    if (numeric && !deferBound)
    {
        const auto& sourceBox = static_cast<const BoxDomain&>(*source.numerical_);
        const auto& number = sourceBox.boundAt(coordinate);
        if (!number.isTop())
            static_cast<BoxDomain&>(*numerical_).storeBound(coordinate, number);
    }
    if (mayBeInitialized(guards.address))
    {
        auto pointers = source.addresses_.addressSet(coordinate);
        if (!pointers.isTop() && !pointers.isBottom())
            addresses_.assign(coordinate, std::move(pointers));
    }
    if (guards.numeric != numericalInitialization_.defaultState())
        numericalInitialization_.assign(coordinate, guards.numeric);
    if (guards.address != addressInitialization_.defaultState())
        addressInitialization_.assign(coordinate, guards.address);
    return numeric;
}

void BoxAddressDomain::importFreshObjectBounds(const BoxAddressDomain& source,
        const std::vector<std::uint32_t>& ids)
{
    auto& box = static_cast<BoxDomain&>(*numerical_);
    const auto& incoming = static_cast<const BoxDomain&>(*source.numerical_);
    box.objectContents_.importFresh(incoming.objectContents_, ids);
}

bool BoxAddressDomain::retainsBoxCoordinate(Variable target,
        const BoxAddressDomain& incoming, Variable source, CoordinateInitialization guards) const
{
    const auto current = coordinateInitialization(target);
    if (joinInitialization(current.numeric, guards.numeric) != current.numeric ||
            joinInitialization(current.address, guards.address) != current.address)
        return false;

    if (mayBeInitialized(guards.numeric))
    {
        const auto* lhs = static_cast<const BoxDomain&>(*numerical_).storedBound(target);
        // An absent destination bound denotes Top and already contains the source.
        if (lhs)
        {
            const auto* rhs = static_cast<const BoxDomain&>(*incoming.numerical_).storedBound(source);
            if (!rhs || (lhs != rhs && (Bound::compareLower(rhs->lower(), lhs->lower()) < 0 ||
                                         lhs->upper() < rhs->upper())))
                return false;
        }
    }
    return !mayBeInitialized(guards.address) ||
           incoming.addresses_.addressSet(source).isSubsetOf(addresses_.addressSet(target));
}

void BoxAddressDomain::joinBoxCoordinateFrom(Variable target,
        const BoxAddressDomain& sourceState, Variable source,
        CoordinateInitialization guards)
{
    const auto targetGuards = coordinateInitialization(target);
    const auto& lhs = static_cast<const BoxDomain&>(*numerical_);
    const auto& rhs = static_cast<const BoxDomain&>(*sourceState.numerical_);
    Interval number = mayBeInitialized(targetGuards.numeric)
                      ? lhs.boundAt(target) : Interval::bottom();
    if (mayBeInitialized(guards.numeric))
        number.joinWith(rhs.boundAt(source));
    AddressSet pointers = mayBeInitialized(targetGuards.address)
                          ? addresses_.addressSet(target) : AddressSet::bottom();
    if (mayBeInitialized(guards.address))
        pointers.joinWith(sourceState.addresses_.addressSet(source));

    writeBoxCoordinate(*numerical_, addresses_, numericalInitialization_,
                       addressInitialization_, target, number, std::move(pointers),
                       joinInitialization(targetGuards.numeric, guards.numeric),
                       joinInitialization(targetGuards.address, guards.address));
}

void BoxAddressDomain::assignValueFrom(Variable target,
                                       const BoxAddressDomain& sourceState,
                                       Variable source)
{
    if (trackInitialization_ != sourceState.trackInitialization_)
    {
        assert(false && "incompatible initialization tracking");
        std::abort();
    }

    if (canTransferTrackedBoxFrom(sourceState))
    {
        assignBoxCoordinateFrom(target, sourceState, source,
                                sourceState.coordinateInitialization(source));
        return;
    }

    const AddressSet pointers = sourceState.addressSet(source);
    InitializationState numericGuard = InitializationState::Bottom;
    InitializationState pointerGuard = InitializationState::Bottom;
    if (trackInitialization_)
    {
        numericGuard = sourceState.numericalInitialization_.value(source);
        pointerGuard = sourceState.addressInitialization_.value(source);
    }
    if (sourceState.numerical_->kind() == DomainKind::Box)
        setInterval(target, sourceState.boxInterval(source));
    else
        setInterval(target, sourceState.interval(source));
    setAddressSet(target, pointers);
    if (trackInitialization_)
    {
        numericalInitialization_.assign(target, numericGuard);
        addressInitialization_.assign(target, pointerGuard);
    }
}

void BoxAddressDomain::joinValueFrom(Variable target,
                                     const BoxAddressDomain& sourceState,
                                     Variable source)
{
    if (trackInitialization_ != sourceState.trackInitialization_)
    {
        assert(false && "incompatible initialization tracking");
        std::abort();
    }

    if (canTransferTrackedBoxFrom(sourceState))
    {
        const auto guards = sourceState.coordinateInitialization(source);
        if (!retainsBoxCoordinate(target, sourceState, source, guards))
            joinBoxCoordinateFrom(target, sourceState, source, guards);
        return;
    }

    Interval number = interval(target);
    AddressSet pointers = addressSet(target);
    InitializationState numericGuard = InitializationState::Bottom;
    InitializationState pointerGuard = InitializationState::Bottom;
    if (trackInitialization_)
    {
        numericGuard = joinInitialization(
                           numericalInitialization_.value(target),
                           sourceState.numericalInitialization_.value(source));
        pointerGuard = joinInitialization(
                           addressInitialization_.value(target),
                           sourceState.addressInitialization_.value(source));
    }
    if (sourceState.numerical_->kind() == DomainKind::Box)
        number.joinWith(sourceState.boxInterval(source));
    else
        number.joinWith(sourceState.interval(source));
    pointers.joinWith(sourceState.addressSet(source));
    setInterval(target, number);
    setAddressSet(target, pointers);
    if (trackInitialization_)
    {
        numericalInitialization_.assign(target, numericGuard);
        addressInitialization_.assign(target, pointerGuard);
    }
}

void BoxAddressDomain::resetValue(Variable variable)
{
    numerical_->forget(variable);
    addresses_.forget(variable);
    if (trackInitialization_)
    {
        numericalInitialization_.assign(variable, numericalInitialization_.defaultState());
        addressInitialization_.assign(variable, addressInitialization_.defaultState());
    }
}

BoxAddressDomain BoxAddressDomain::withoutValues(
    const std::set<Variable>& omitted) const
{
    if (numerical_->kind() != DomainKind::Box)
    {
        assert(false && "coordinate selection requires Box");
        std::abort();
    }
    if (isBottomDomain() || omitted.empty())
        return *this;

    const auto& numbers = static_cast<const BoxDomain&>(*numerical_);
    BoxAddressDomain result(numbers.withoutBounds(omitted), memoryLayout_,
                            trackInitialization_);
    result.lifetimes_ = lifetimes_;

    result.addresses_ = addresses_.without(omitted);

    const auto selectInitialization = [&](const InitializationDomain& source)
    {
        InitializationDomain selected = source;
        std::shared_ptr<InitializationDomain::Directory> pages;
        for (auto it = source.pages_->begin(); it != source.pages_->end(); ++it)
        {
            const std::uint64_t first =
                std::uint64_t{it->key.id()} * InitializationDomain::ValuesPerPage;
            std::uint64_t mask = 0;
            for (auto variable = omitted.lower_bound(Variable(first));
                    variable != omitted.end() &&
                    variable->id() < first + InitializationDomain::ValuesPerPage;
                    ++variable)
                if (variable->type() == it->key.type() && variable->role() == it->key.role())
                    mask |= std::uint64_t{1} << (variable->id() % InitializationDomain::ValuesPerPage);
            const auto& page = *it->page;
            if (!((page.uninitialized | page.initialized) & mask))
            {
                if (pages)
                    pages->push_back(*it);
                continue;
            }
            if (!pages)
                pages = std::make_shared<InitializationDomain::Directory>(source.pages_->begin(), it);
            const auto uninitialized = page.uninitialized & ~mask;
            const auto initialized = page.initialized & ~mask;
            if (uninitialized | initialized)
                pages->push_back({it->key, std::make_shared<InitializationDomain::Page>(
                                      InitializationDomain::Page{uninitialized, initialized})});
        }
        if (pages)
            selected.pages_ = std::move(pages);
        return selected;
    };
    result.numericalInitialization_ = selectInitialization(numericalInitialization_);
    result.addressInitialization_ = selectInitialization(addressInitialization_);
    return result;
}

std::vector<Variable> BoxAddressDomain::initializedVariables() const
{
    if (!trackInitialization_)
        return {};
    return mergedVariables(numericalInitialization_.nonDefaultVariables(),
                           addressInitialization_.nonDefaultVariables());
}

std::vector<Variable> BoxAddressDomain::initializedVariablesBefore(
    Variable upperBound) const
{
    if (!trackInitialization_)
        return {};
    return mergedVariables(
               numericalInitialization_.nonDefaultVariablesBefore(upperBound),
               addressInitialization_.nonDefaultVariablesBefore(upperBound));
}

void BoxAddressDomain::combineInitialized(
    const BoxAddressDomain& other, Combination operation)
{
    const bool intersect = operation == Combination::Meet;
    if (isBottomDomain() || other.isBottomDomain())
    {
        if (intersect && !isBottomDomain())
            *this = other;
        else if (!intersect && isBottomDomain())
            *this = other;
        return;
    }
    // Guards handle initialization-only coordinates with Top payloads.
    // Share payload pages until a value changes.
    BoxAddressDomain result(*this);
    if (intersect)
    {
        result.numericalInitialization_.meetWith(other.numericalInitialization_);
        result.addressInitialization_.meetWith(other.addressInitialization_);
        result.lifetimes_.meetWith(other.lifetimes_);
    }
    else
    {
        result.numericalInitialization_.joinWith(other.numericalInitialization_);
        result.addressInitialization_.joinWith(other.addressInitialization_);
        result.lifetimes_.joinWith(other.lifetimes_);
    }
    // Box payloads need the per-coordinate conditional join below: an
    // uninitialized alternative has no initialized payload and therefore must
    // not contribute numerical Top to the conditional value. Relational
    // payloads cannot be combined coordinate-by-coordinate -- doing so can
    // retain a left-hand relation across a join with an incompatible relation
    // whose unary bounds happen to be identical. Use the native relational
    // lattice operation as a sound fallback. It may lose a relation when only
    // one side has an initialized alternative, but it never invents one.
    const bool relational = numerical_->kind() != DomainKind::Box;
    if (relational)
    {
        if (intersect)
            result.numerical_->meetWith(*other.numerical_);
        else if (operation == Combination::Widen)
            result.numerical_->widenWith(*other.numerical_);
        else
            result.numerical_->joinWith(*other.numerical_);
    }
    else
    {
        const auto numbers = mergedVariables(numerical_->supportVariables(),
                                             other.numerical_->supportVariables());
        for (Variable variable : numbers)
        {
            if (result.isBottomDomain())
                break;
            const auto& leftBox = static_cast<const BoxDomain&>(*numerical_);
            const auto& rightBox = static_cast<const BoxDomain&>(*other.numerical_);
            if (mayBeInitialized(numericalInitialization_.value(variable)) &&
                    mayBeInitialized(other.numericalInitialization_.value(variable)) &&
                    leftBox.boundAt(variable) == rightBox.boundAt(variable))
                continue;
            Interval number = interval(variable);
            const Interval nextNumber = other.interval(variable);
            if (intersect)
                number.meetWith(nextNumber);
            else
            {
                if (operation == Combination::Widen && !number.isBottom() &&
                        !nextNumber.isBottom())
                    number.widenWith(nextNumber);
                else
                    number.joinWith(nextNumber);
            }
            if (number.isBottom())
            {
                // Clear even a latent raw constraint under an inactive guard:
                // mutable domain access must not make it survive a combination.
                result.numerical_->forget(variable);
                if (intersect)
                {
                    const auto guard =
                        result.numericalInitialization_.value(variable);
                    result.numericalInitialization_.assign(
                        variable,
                        static_cast<InitializationState>(
                            static_cast<unsigned>(guard) & 1U));
                }
            }
            else if (number != numerical_->bound(variable))
                result.numerical_->assignBound(variable, number);
        }
    }
    const auto pointers = mergedVariables(addresses_.nonDefaultVariables(),
                                          other.addresses_.nonDefaultVariables());
    for (Variable variable : pointers)
    {
        if (result.isBottomDomain())
            break;
        AddressSet addresses = addressSet(variable);
        const AddressSet nextAddresses = other.addressSet(variable);
        if (intersect)
            addresses.meetWith(nextAddresses);
        else if (operation == Combination::Widen)
            addresses.widenWith(nextAddresses); // I-011 E8: an offset that grows goes to infinity
        else
            addresses.joinWith(nextAddresses);
        if (addresses.isBottom())
        {
            result.addresses_.forget(variable);
            if (intersect)
            {
                const auto guard = result.addressInitialization_.value(variable);
                result.addressInitialization_.assign(variable,
                                                     static_cast<InitializationState>(static_cast<unsigned>(guard) & 1U));
            }
        }
        else if (addresses != addresses_.addressSet(variable))
            result.addresses_.assign(variable, std::move(addresses));
    }
    *this = std::move(result);
}

bool BoxAddressDomain::initializedSubsetOf(const BoxAddressDomain& other) const
{
    if (numericalInitialization_.isSubsetOf(other.numericalInitialization_) != CheckResult::True ||
            addressInitialization_.isSubsetOf(other.addressInitialization_) != CheckResult::True ||
            lifetimes_.isSubsetOf(other.lifetimes_) != CheckResult::True)
        return false;
    // Native inclusion is sufficient once guards are included. This restores
    // shared-page fast paths, without confusing inactive payload Top with an
    // initialized Top. If native inclusion fails, only right-hand non-Top
    // constraints can witness a failure of conditional payload inclusion.
    if (numerical_->isSubsetOf(*other.numerical_) != CheckResult::True)
    {
        // Unary fallback is valid only for Box. Equal per-variable bounds do
        // not establish inclusion between relational properties and using
        // them here would let the fixpoint engine stop before relations have
        // stabilized.
        if (numerical_->kind() != DomainKind::Box)
            return false;
        for (Variable variable : other.numerical_->supportVariables())
            if (mayBeInitialized(numericalInitialization_.value(variable)) &&
                    !numerical_->bound(variable).isSubsetOf(
                        other.numerical_->bound(variable)))
                return false;
    }
    if (addresses_.isSubsetOf(other.addresses_) != CheckResult::True)
    {
        for (Variable variable : other.addresses_.nonDefaultVariables())
            if (mayBeInitialized(addressInitialization_.value(variable)) &&
                    !addresses_.addressSet(variable).isSubsetOf(other.addresses_.addressSet(variable)))
                return false;
    }
    return true;
}

LifetimeDomain LifetimeDomain::top()
{
    return LifetimeDomain(true);
}

LifetimeDomain LifetimeDomain::bottom()
{
    return LifetimeDomain(false);
}

std::unique_ptr<AbstractDomain> LifetimeDomain::clone() const
{
    return std::make_unique<LifetimeDomain>(*this);
}

std::shared_ptr<LifetimeDomain::LocationIDs>
LifetimeDomain::emptyLocationIDs()
{
    // No control block (Room #5288): copying or destroying the shared empty
    // touches no reference count, which every thread would otherwise update on
    // one cache line. use_count() is 0, so writableExceptions() clones it
    // before any write. The object is never deleted.
    static const std::shared_ptr<LocationIDs> empty(std::shared_ptr<LocationIDs>(), new LocationIDs());
    return empty;
}

void LifetimeDomain::allocate(Location location)
{
    setMayBeFreed(location, false);
}

void LifetimeDomain::release(Location location)
{
    setMayBeFreed(location, true);
}

bool LifetimeDomain::mayBeFreed(Location location) const
{
    return mayBeFreed(location.id());
}

bool LifetimeDomain::mayBeFreed(std::uint32_t locationID) const
{
    return defaultMayBeFreed_ !=
           (exceptions_->count(locationID) != 0);
}

bool LifetimeDomain::hasCompatibleDomain(const AbstractDomain& other) const
{
    return other.isDomain<LifetimeDomain>();
}

void LifetimeDomain::joinDomain(const AbstractDomain& other)
{
    const auto& state = static_cast<const LifetimeDomain&>(other);
    if (defaultMayBeFreed_ == state.defaultMayBeFreed_ &&
            (exceptions_ == state.exceptions_ ||
             *exceptions_ == *state.exceptions_))
        return;
    if (state.isBottomDomain())
        return;
    if (isBottomDomain())
    {
        *this = state;
        return;
    }
    if (state.leqDomain(*this))
        return;
    if (leqDomain(state))
    {
        *this = state;
        return;
    }
    combineWith(state, true);
}

void LifetimeDomain::meetDomain(const AbstractDomain& other)
{
    const auto& state = static_cast<const LifetimeDomain&>(other);
    if (defaultMayBeFreed_ == state.defaultMayBeFreed_ &&
            (exceptions_ == state.exceptions_ ||
             *exceptions_ == *state.exceptions_))
        return;
    if (state.isTopDomain())
        return;
    if (isTopDomain())
    {
        *this = state;
        return;
    }
    if (leqDomain(state))
        return;
    if (state.leqDomain(*this))
    {
        *this = state;
        return;
    }
    combineWith(state, false);
}

void LifetimeDomain::widenDomain(const AbstractDomain& next)
{
    joinDomain(next);
}

void LifetimeDomain::narrowDomain(const AbstractDomain& next)
{
    meetDomain(next);
}

bool LifetimeDomain::isBottomDomain() const
{
    return !defaultMayBeFreed_ && exceptions_->empty();
}

bool LifetimeDomain::isTopDomain() const
{
    return defaultMayBeFreed_ && exceptions_->empty();
}

bool LifetimeDomain::leqDomain(const AbstractDomain& other) const
{
    const auto& state = static_cast<const LifetimeDomain&>(other);
    if (defaultMayBeFreed_ == state.defaultMayBeFreed_ &&
            (exceptions_ == state.exceptions_ ||
             *exceptions_ == *state.exceptions_))
        return true;
    if (defaultMayBeFreed_ && !state.defaultMayBeFreed_)
        return false;

    for (std::uint32_t locationID : *exceptions_)
    {
        if (mayBeFreed(locationID) && !state.mayBeFreed(locationID))
            return false;
    }
    for (std::uint32_t locationID : *state.exceptions_)
    {
        if (exceptions_->count(locationID) == 0 &&
                mayBeFreed(locationID) && !state.mayBeFreed(locationID))
            return false;
    }
    return true;
}

std::string LifetimeDomain::domainToString() const
{
    std::vector<std::uint32_t> locations(
        exceptions_->begin(), exceptions_->end());
    std::sort(locations.begin(), locations.end());
    std::ostringstream output;
    output << "default="
           << (defaultMayBeFreed_ ? "may-freed" : "not-freed") << " {";
    bool first = true;
    for (std::uint32_t locationID : locations)
    {
        if (!first)
            output << ", ";
        first = false;
        output << locationID << "="
               << (mayBeFreed(locationID) ? "may-freed" : "not-freed");
    }
    output << "}";
    return output.str();
}

void LifetimeDomain::setMayBeFreed(Location location, bool mayBeFreedValue)
{
    const bool differsFromDefault =
        mayBeFreedValue != defaultMayBeFreed_;
    const bool stored = exceptions_->count(location.id()) != 0;
    if (differsFromDefault == stored)
        return;
    if (differsFromDefault)
        writableExceptions().insert(location.id());
    else
        writableExceptions().erase(location.id());
}

void LifetimeDomain::combineWith(
    const LifetimeDomain& other, bool join)
{
    const bool nextDefault = join
                             ? defaultMayBeFreed_ || other.defaultMayBeFreed_
                             : defaultMayBeFreed_ && other.defaultMayBeFreed_;
    LocationIDs next;
    next.reserve(exceptions_->size() + other.exceptions_->size());
    const auto addIfExceptional = [&](std::uint32_t locationID)
    {
        const bool value = join
                           ? mayBeFreed(locationID) || other.mayBeFreed(locationID)
                           : mayBeFreed(locationID) && other.mayBeFreed(locationID);
        if (value != nextDefault)
            next.insert(locationID);
    };
    for (std::uint32_t locationID : *exceptions_)
        addIfExceptional(locationID);
    for (std::uint32_t locationID : *other.exceptions_)
    {
        if (exceptions_->count(locationID) == 0)
            addIfExceptional(locationID);
    }
    defaultMayBeFreed_ = nextDefault;
    exceptions_ = std::make_shared<LocationIDs>(std::move(next));
}

LifetimeDomain::LocationIDs& LifetimeDomain::writableExceptions()
{
    if (exceptions_.use_count() != 1)
        exceptions_ = std::make_shared<LocationIDs>(*exceptions_);
    return *exceptions_;
}

Variable MemoryLayout::contentOf(Location location) const
{
    const auto it = cells_->find(location);
    if (it == cells_->end())
    {
        assert(false && "location has no content symbol");
        std::abort();
    }
    return it->second;
}

void MemoryLayout::extend(Location location, Variable content)
{
    const auto [iterator, inserted] = cells_->emplace(location, content);
    if (!inserted && iterator->second != content)
    {
        assert(false && "location already has a different content symbol");
        std::abort();
    }
}

void BoxAddressDomain::restoreMissingNumericalInitializationFrom(
    const BoxAddressDomain& caller, Variable variable)
{
    if (isBottom() || caller.isBottom() || !trackInitialization_)
        return;
    if (trackInitialization_ != caller.trackInitialization_)
    {
        assert(false && "incompatible initialization tracking");
        std::abort();
    }
    if (!mayBeInitialized(numericalInitialization_.value(variable)))
        numericalInitialization_.assign(
            variable, caller.numericalInitialization_.value(variable));
}

void BoxAddressDomain::restoreMissingMemoryFrom(
    const BoxAddressDomain& caller, Variable content)
{
    if (isBottom() || caller.isBottom())
        return;
    if (trackInitialization_)
    {
        if (!mayBeInitialized(numericalInitialization_.value(content)))
        {
            setInterval(content, caller.interval(content));
            numericalInitialization_.assign(content, caller.numericalInitialization_.value(content));
        }
        restoreMissingAddressFrom(caller, content);
        return;
    }
    if (numerical_->bound(content).isTop())
    {
        const Interval interval = caller.numerical_->bound(content);
        if (!interval.isTop())
            numerical_->assignBound(content, interval);
    }
    restoreMissingAddressFrom(caller, content);
}

void BoxAddressDomain::restoreMissingAddressFrom(
    const BoxAddressDomain& caller, Variable content)
{
    if (isBottom() || caller.isBottom())
        return;
    if (trackInitialization_)
    {
        if (!mayBeInitialized(addressInitialization_.value(content)))
        {
            setAddressSet(content, caller.addressSet(content));
            addressInitialization_.assign(content, caller.addressInitialization_.value(content));
        }
        return;
    }
    if (addresses_.addressSet(content).isTop())
    {
        const AddressSet addresses = caller.addresses_.addressSet(content);
        if (!addresses.isTop())
            addresses_.assign(content, addresses);
    }
}

std::shared_ptr<InitializationDomain::Directory> InitializationDomain::emptyPages()
{
    // No control block (Room #5288; see emptyLocationIDs): use_count() is 0, so
    // assign() copies the directory before any write. Never deleted.
    static const std::shared_ptr<Directory> empty(std::shared_ptr<Directory>(), new Directory());
    return empty;
}

InitializationDomain::InitializationDomain(InitializationState state)
    : default_(state), pages_(emptyPages())
{
    if (static_cast<unsigned>(state) > 3)
    {
        assert(false && "invalid initialization state");
        std::abort();
    }
}

InitializationDomain InitializationDomain::top()
{
    return uniform(InitializationState::Top);
}

InitializationDomain InitializationDomain::bottom()
{
    return uniform(InitializationState::Bottom);
}

InitializationDomain InitializationDomain::uniform(InitializationState state)
{
    return InitializationDomain(state);
}

std::unique_ptr<AbstractDomain> InitializationDomain::clone() const
{
    return std::make_unique<InitializationDomain>(*this);
}

InitializationState InitializationDomain::defaultState() const
{
    return default_;
}

static InitializationState readInitializationBits(
    std::uint64_t uninitialized, std::uint64_t initialized,
    std::uint64_t bit, InitializationState defaultState)
{
    const unsigned state = ((uninitialized & bit) ? 1U : 0U) |
                           ((initialized & bit) ? 2U : 0U);
    return state ? static_cast<InitializationState>(state) : defaultState;
}

const InitializationDomain::Page* InitializationDomain::findPage(Variable key) const
{
    const auto it = std::lower_bound(pages_->begin(), pages_->end(), key,
                                     [](const PageEntry& entry, Variable target)
    {
        return entry.key < target;
    });
    return it != pages_->end() && it->key == key ? it->page.get() : nullptr;
}

InitializationState InitializationDomain::value(Variable variable) const
{
    const auto* page = findPage(Variable(variable.id() / ValuesPerPage,
                               variable.type(), variable.role()));
    const auto bit = std::uint64_t{1} << (variable.id() % ValuesPerPage);
    return page ? readInitializationBits(page->uninitialized, page->initialized,
                                         bit, default_) : default_;
}

BoxAddressDomain::CoordinateInitialization
BoxAddressDomain::ObjectInitialization::initialization(Variable content)
{
    const auto slots = InitializationDomain::ValuesPerPage;
    const Variable key(content.id() / slots, content.type(), content.role());
    if (!guardKey_ || *guardKey_ != key)
    {
        numeric_ = state_.numericalInitialization_.findPage(key);
        address_ = state_.addressInitialization_.findPage(key);
        guardKey_ = key;
    }
    const auto bit = std::uint64_t{1} << (content.id() % slots);
    const auto read = [bit](const InitializationDomain::Page* page, InitializationState defaultState)
    {
        return page ? readInitializationBits(page->uninitialized, page->initialized,
                                             bit, defaultState) : defaultState;
    };
    return {read(numeric_, state_.numericalInitialization_.defaultState()),
            read(address_, state_.addressInitialization_.defaultState())};
}

void InitializationDomain::assign(Variable variable, InitializationState state)
{
    if (static_cast<unsigned>(state) > 3)
    {
        assert(false && "invalid initialization state");
        std::abort();
    }
    if (isBottomDomain())
        return;
    const Variable key(variable.id() / ValuesPerPage, variable.type(), variable.role());
    const auto found = std::lower_bound(pages_->begin(), pages_->end(), key,
                                         [](const PageEntry& entry, Variable target)
    {
        return entry.key < target;
    });
    const bool present = found != pages_->end() && found->key == key;
    const auto bit = std::uint64_t{1} << (variable.id() % ValuesPerPage);
    const InitializationState current = present
        ? readInitializationBits(found->page->uninitialized, found->page->initialized, bit, default_)
        : default_;
    if (current == state)
        return;
    if (state == InitializationState::Bottom)
    {
        *this = bottom();
        return;
    }

    // A directory copy preserves the index located by the read above.
    const auto index = found - pages_->begin();
    if (pages_.use_count() != 1)
        pages_ = std::make_shared<Directory>(*pages_);
    auto it = pages_->begin() + index;
    if (!present)
        it = pages_->insert(it, {key, std::make_shared<Page>()});
    else if (it->page.use_count() != 1)
        it->page = std::make_shared<Page>(*it->page);
    const unsigned stored = state == default_ ? 0 : static_cast<unsigned>(state);
    auto& page = *it->page;
    page.uninitialized = (page.uninitialized & ~bit) | ((stored & 1U) ? bit : 0);
    page.initialized = (page.initialized & ~bit) | ((stored & 2U) ? bit : 0);
    if (!(page.uninitialized | page.initialized))
        pages_->erase(it);
}

void InitializationDomain::forget(Variable variable)
{
    assign(variable, InitializationState::Top);
}

std::vector<Variable> InitializationDomain::nonDefaultVariables() const
{
    return nonDefaultVariables(nullptr);
}

std::vector<Variable> InitializationDomain::nonDefaultVariablesBefore(
    Variable upperBound) const
{
    return nonDefaultVariables(&upperBound);
}

std::vector<Variable> InitializationDomain::nonDefaultVariables(
    const Variable* upperBound) const
{
    std::vector<Variable> variables;
    for (auto it = pages_->begin(); it != pages_->end();)
    {
        const auto first = variables.size();
        const auto index = it->key.id();
        if (upperBound && index > upperBound->id() / ValuesPerPage)
            break;
        unsigned types = 0;
        do
        {
            auto bits = it->page->uninitialized | it->page->initialized;
            while (bits)
            {
                const auto slot = countTrailingZeros(bits);
                const Variable variable(index * ValuesPerPage + slot, it->key.type(),
                                        it->key.role());
                if (upperBound && !(variable < *upperBound))
                    break;
                variables.push_back(variable);
                bits &= bits - 1;
            }
            ++types;
            ++it;
        }
        while (it != pages_->end() && it->key.id() == index);
        // Preserve the public ID order when a page index has multiple
        // type and role groups.
        if (types > 1)
            std::sort(variables.begin() + first, variables.end());
    }
    return variables;
}

bool InitializationDomain::hasCompatibleDomain(const AbstractDomain& other) const
{
    return other.isDomain<InitializationDomain>();
}

InitializationDomain::Page InitializationDomain::expanded(
    const Page* page, InitializationState defaultState)
{
    Page result = page ? *page : Page{};
    const auto missing = ~(result.uninitialized | result.initialized);
    if (static_cast<unsigned>(defaultState) & 1U)
        result.uninitialized |= missing;
    if (static_cast<unsigned>(defaultState) & 2U)
        result.initialized |= missing;
    return result;
}

InitializationDomain::Page InitializationDomain::exceptions(
    Page values, InitializationState defaultState)
{
    const auto same = ((static_cast<unsigned>(defaultState) & 1U)
                       ? values.uninitialized : ~values.uninitialized) &
                      ((static_cast<unsigned>(defaultState) & 2U)
                       ? values.initialized : ~values.initialized);
    values.uninitialized &= ~same;
    values.initialized &= ~same;
    return values;
}

void InitializationDomain::combine(const InitializationDomain& other, bool join)
{
    if (pages_ == other.pages_ && default_ == other.default_)
        return;
    if (other.isBottomDomain())
    {
        if (!join)
            *this = bottom();
        return;
    }
    if (isBottomDomain())
    {
        if (join)
            *this = other;
        return;
    }
    const auto op = [join](InitializationState lhs, InitializationState rhs)
    {
        const auto a = static_cast<unsigned>(lhs);
        const auto b = static_cast<unsigned>(rhs);
        return static_cast<InitializationState>(join ? a | b : a & b);
    };
    InitializationDomain result(op(default_, other.default_));
    if (!result.isBottomDomain())
    {
        result.pages_ = std::make_shared<Directory>();
        result.pages_->reserve(std::max(pages_->size(), other.pages_->size()));
        auto left = pages_->begin();
        auto right = other.pages_->begin();
        while (left != pages_->end() || right != other.pages_->end())
        {
            const auto key = right == other.pages_->end() ? left->key :
                             left == pages_->end() ? right->key :
                             std::min(left->key, right->key);
            const PageEntry* a = left != pages_->end() && left->key == key
                                 ? &*left++ : nullptr;
            const PageEntry* b = right != other.pages_->end() && right->key == key
                                 ? &*right++ : nullptr;
            if (a && b && a->page == b->page && default_ == other.default_)
            {
                result.pages_->push_back(*a);
                continue;
            }
            const Page av = expanded(a ? a->page.get() : nullptr, default_);
            const Page bv = expanded(b ? b->page.get() : nullptr, other.default_);
            Page values;
            values.uninitialized = join ? av.uninitialized | bv.uninitialized
                                   : av.uninitialized & bv.uninitialized;
            values.initialized = join ? av.initialized | bv.initialized
                                 : av.initialized & bv.initialized;
            if (~(values.uninitialized | values.initialized))
            {
                *this = bottom();
                return;
            }
            values = exceptions(values, result.default_);
            if (!(values.uninitialized | values.initialized))
                continue;
            const auto matches = [&values](const PageEntry* entry)
            {
                return entry && entry->page->uninitialized == values.uninitialized &&
                       entry->page->initialized == values.initialized;
            };
            if (matches(a))
                result.pages_->push_back(*a);
            else if (matches(b))
                result.pages_->push_back(*b);
            else
                result.pages_->push_back({key, std::make_shared<Page>(values)});
        }
    }
    *this = std::move(result);
}

void InitializationDomain::joinDomain(const AbstractDomain& other)
{
    combine(static_cast<const InitializationDomain&>(other), true);
}

void InitializationDomain::meetDomain(const AbstractDomain& other)
{
    combine(static_cast<const InitializationDomain&>(other), false);
}

void InitializationDomain::widenDomain(const AbstractDomain& next)
{
    joinDomain(next);
}

void InitializationDomain::narrowDomain(const AbstractDomain& next)
{
    meetDomain(next);
}

bool InitializationDomain::isBottomDomain() const
{
    return default_ == InitializationState::Bottom;
}

bool InitializationDomain::isTopDomain() const
{
    return default_ == InitializationState::Top && pages_->empty();
}

bool InitializationDomain::leqDomain(const AbstractDomain& other) const
{
    const auto& rhs = static_cast<const InitializationDomain&>(other);
    if (isBottomDomain())
        return true;
    const auto included = [](InitializationState a, InitializationState b)
    {
        return (static_cast<unsigned>(a) & static_cast<unsigned>(b)) ==
               static_cast<unsigned>(a);
    };
    if (!included(default_, rhs.default_))
        return false;
    if (default_ == rhs.default_ && pages_ == rhs.pages_)
        return true;
    auto left = pages_->begin();
    auto right = rhs.pages_->begin();
    while (left != pages_->end() || right != rhs.pages_->end())
    {
        const auto key = right == rhs.pages_->end() ? left->key :
                         left == pages_->end() ? right->key :
                         std::min(left->key, right->key);
        const Page* a = left != pages_->end() && left->key == key
                        ? (left++)->page.get() : nullptr;
        const Page* b = right != rhs.pages_->end() && right->key == key
                        ? (right++)->page.get() : nullptr;
        if (a == b && default_ == rhs.default_)
            continue;
        const Page av = expanded(a, default_);
        const Page bv = expanded(b, rhs.default_);
        if ((av.uninitialized & ~bv.uninitialized) ||
                (av.initialized & ~bv.initialized))
            return false;
    }
    return true;
}

std::string InitializationDomain::domainToString() const
{
    static const char* names[] = {"bottom", "uninitialized", "initialized", "top"};
    std::ostringstream out;
    out << "default=" << names[static_cast<unsigned>(default_)] << '{';
    bool first = true;
    for (Variable variable : nonDefaultVariables())
    {
        if (!first)
            out << ',';
        first = false;
        out << variable.id() << '=' << names[static_cast<unsigned>(value(variable))];
    }
    return out.str() + '}';
}

} // namespace SVF
