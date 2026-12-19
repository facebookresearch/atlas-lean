/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Covering.Lemmas
public import MathlibExt.Topology.Covering.NumberOfSheets

/-!
# Tests for the number of sheets of a covering space

These examples apply the constancy of the number of sheets and the index formula to abstract
covering maps and to homeomorphisms.
-/

@[expose] public section

namespace MathlibExtTest.Topology.Covering.NumberOfSheets

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {p : E → X}

-- Over a preconnected base, all fibers have the same number of points (as Nat.card).
example [PreconnectedSpace X] (hp : IsCoveringMap p) (x y : X) :
    Nat.card (p ⁻¹' {x}) = Nat.card (p ⁻¹' {y}) := by
  simp only [Nat.card, hp.cardinalMk_fiber_eq x y]

-- A covering with path-connected total space is one-sheeted over `x` exactly when
-- `p_* π₁(E, e)` is all of `π₁(X, x)`.
example [PathConnectedSpace E] (hp : IsCoveringMap p) {x : X} (e : p ⁻¹' {x}) :
    Nat.card (p ⁻¹' {x}) = 1 ↔ (FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ e.2).range = ⊤ := by
  rw [hp.natCard_fiber_eq_index e, Subgroup.index_eq_one]

-- For a simply connected total space, the fiber has as many points as the fundamental group.
example [SimplyConnectedSpace E] (hp : IsCoveringMap p) {x : X} (e : p ⁻¹' {x}) :
    Nat.card (p ⁻¹' {x}) = Nat.card (FundamentalGroup X x) := by
  set H := (FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ e.2).range
  have : Subsingleton H := (Set.subsingleton_coe _).mpr (MonoidHom.subsingleton_coe_range _)
  rw [hp.natCard_fiber_eq_index e]
  exact (congrArg Subgroup.index (Subgroup.eq_bot_of_subsingleton H)).trans Subgroup.index_bot

-- The bijection sends the coset of a loop class to its monodromy at `e`.
example [PathConnectedSpace E] (hp : IsCoveringMap p) {x : X} (e : p ⁻¹' {x})
    (γ : FundamentalGroup X x) :
    hp.quotientRangeEquivFiber e (QuotientGroup.mk γ) = hp.monodromy γ.asHom e :=
  hp.quotientRangeEquivFiber_mk e γ

-- A homeomorphism from a path-connected space is one-sheeted, so it is onto on `π₁`.
example [PathConnectedSpace E] (h : E ≃ₜ X) {x : X} (e : h ⁻¹' {x}) :
    (FundamentalGroup.mapOfEq ⟨h, h.continuous⟩ e.2).range = ⊤ := by
  rw [← Subgroup.index_eq_one, ← h.isCoveringMap.natCard_fiber_eq_index e,
    Nat.card_eq_one_iff_unique]
  exact ⟨⟨fun a b ↦ Subtype.ext (h.injective (a.2.trans b.2.symm))⟩, ⟨e⟩⟩

end MathlibExtTest.Topology.Covering.NumberOfSheets
