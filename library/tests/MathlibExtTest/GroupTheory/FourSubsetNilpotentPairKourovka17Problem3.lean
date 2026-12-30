/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.FourSubsetNilpotentPairKourovka17Problem3
import MathlibExt.GroupTheory.FourSubsetNilpotentPair.CentralSeries
import MathlibExt.GroupTheory.FourSubsetNilpotentPair.RankBounds

/-! # Tests for nilpotent pairs and the presentation bound -/

open FourSubsetNilpotentPair
open MathlibExt.GroupTheory.FourSubsetNilpotentPairKourovka17Problem3Wanted
open scoped commutatorElement

/-- The negation concerns distinct members of each four-element set, without a finiteness
assumption on the ambient group. -/
example : ¬ ∀ (G : Type) [Group G],
    (∀ s : Finset G, s.card = 4 →
      ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ Group.IsNilpotent (Subgroup.closure {x, y})) →
    ∀ x y : G, Group.IsNilpotent (Subgroup.closure {x, y}) :=
  fourSubsetNilpotentPairTwoGeneratedNilpotent_refuted

variable {G : Type} [Group G]

/-- A two-slot chain brackets on the left and takes its first letter first. -/
example (x y z : G) : chain x y z (fun i : Fin 2 ↦ decide (i = 1)) = ⁅⁅z, x⁆, y⁆ := rfl

/-- Zero additional slots suffice for a commuting pair. -/
example (x y : G) (h : Commute x y) : Group.IsNilpotent (Subgroup.closure {x, y}) :=
  nilpotent_of_chains (n := 0) x y fun _ ↦ h.commutator_eq

/-- Equal parities make the difference word count twice, even before imposing relators. -/
example (u v : FreeGroup Bool) (h : parity u = parity v) : Weight ∅ ⁅u, u⁻¹ * v⁆ 3 :=
  (weight_one ∅ u).comm (weight_two ∅ (by rw [map_mul, map_inv, h, inv_mul_cancel]))

/-- A presentation with no constraints fits the dimension bound at every layer. -/
example : Infinite (PresentedGroup (∅ : Set (FreeGroup Bool))) := by
  apply infinite_of_weight ∅ (I := fun _ ↦ Empty) (fun _ ↦ Empty.elim) (fun _ ↦ Empty.elim)
  · intro _ i; exact i.elim
  · intro _ i; exact i.elim
  · simp
  · simp
