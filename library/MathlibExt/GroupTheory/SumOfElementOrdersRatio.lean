/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.SumOfElementOrders
public import Mathlib.Algebra.Group.TypeTags.Finite
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.ZMod.Basic

/-!
# Comparison of an order sum with the cyclic group

The cyclic comparison ratio divides a finite group's sum of element orders by the sum for
the cyclic group of the same order, in the rationals.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.SumOfElementOrdersRatioWanted

/-- **Comparison of an order sum with the cyclic group.** For a finite group `G` of order
`n = Fintype.card G ≥ 1`, the invariant `ρ(G)` is the positive rational number
`ψ(G) / ψ(Cₙ)`. Here `ψ` is `Group.sumOfElementOrders`, and `Cₙ` is represented by
`Multiplicative (ZMod (Fintype.card G))`, a cyclic group of the same order as `G`.
Both sums are cast to `ℚ` before division. A group is nonempty, so its finite cardinality is
positive; this includes the trivial group, for which `ρ(C₁) = 1`.

Source: M. Tărnăuceanu, *Detecting structural properties of finite groups by the sum of element
orders*, https://arxiv.org/abs/1904.03340, introduction, the function denoted `ψ′`. -/
public noncomputable def sumOfElementOrdersRatio (G : Type*) [Group G] [Fintype G] :
    { ρ : ℚ //
      ρ = (Group.sumOfElementOrders G : ℚ) /
        (Group.sumOfElementOrders (Multiplicative (ZMod (Fintype.card G))) : ℚ) ∧
      0 < ρ } :=
  ⟨(Group.sumOfElementOrders G : ℚ) /
      (Group.sumOfElementOrders (Multiplicative (ZMod (Fintype.card G))) : ℚ),
    rfl, div_pos (Nat.cast_pos.mpr (Group.sum_of_element_orders_pos _))
      (Nat.cast_pos.mpr (Group.sum_of_element_orders_pos _))⟩

end MathlibExt.GroupTheory.SumOfElementOrdersRatioWanted
