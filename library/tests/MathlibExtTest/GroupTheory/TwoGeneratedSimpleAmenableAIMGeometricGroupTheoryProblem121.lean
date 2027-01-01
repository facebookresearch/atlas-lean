/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Fin.VecNotation
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import MathlibExt.GroupTheory.TwoGeneratedSimpleAmenableAIMGeometricGroupTheoryProblem121

/-! # Tests for the 2-generated infinite simple amenable group -/

namespace MathlibExtTest.GroupTheory.TwoGeneratedSimpleAmenableAIMGeometricGroupTheoryProblem121

open MathlibExt.GroupTheory.TwoGeneratedSimpleAmenableAIMGeometricGroupTheoryProblem121Wanted

-- The group is a quotient of the free group of rank two, and amenability keeps that free group
-- from embedding in it: no homomorphism from the free group is injective.
example : ∃ (G : Type) (_ : Group G), IsSimpleGroup G ∧ Infinite G ∧
    (∃ f : FreeGroup (Fin 2) →* G, Function.Surjective f) ∧
    ∀ f : FreeGroup (Fin 2) →* G, ¬ Function.Injective f := by
  obtain ⟨G, _, hA, hS, hI, a, b, hab⟩ := existsTwoGeneratedInfiniteSimpleAmenableGroup_holds
  refine ⟨G, inferInstance, hS, hI, ⟨FreeGroup.lift ![a, b], ?_⟩, fun f hf =>
    not_isAmenable_of_freeGroupRankTwo_embedding f hf hA⟩
  rw [← MonoidHom.range_eq_top, eq_top_iff, ← hab, Subgroup.closure_le]
  rintro x (rfl | rfl)
  exacts [⟨FreeGroup.of 0, by simp⟩, ⟨FreeGroup.of 1, by simp⟩]

-- Simplicity and infiniteness together leave no nontrivial finite quotient: every action on five
-- points is trivial. The alternating group on five letters is simple but finite, and acts on them.
example : ∃ (G : Type) (_ : Group G), IsAmenable G ∧ Nontrivial G ∧
    ∀ (f : G →* Equiv.Perm (Fin 5)) (g : G), f g = 1 := by
  obtain ⟨G, _, hA, hS, hI, -⟩ := existsTwoGeneratedInfiniteSimpleAmenableGroup_holds
  refine ⟨G, inferInstance, hA, inferInstance, fun f g => ?_⟩
  rcases hS.eq_bot_or_eq_top_of_normal f.ker with h | h
  · have := Finite.of_injective f ((MonoidHom.ker_eq_bot_iff f).1 h)
    exact absurd hI (not_infinite_iff_finite.2 this)
  · exact MonoidHom.mem_ker.1 (h ▸ Subgroup.mem_top g)

-- The two generators do not commute: a commutative simple group has prime order.
example : ∃ (G : Type) (_ : Group G) (a b : G), IsAmenable G ∧
    Subgroup.closure {a, b} = ⊤ ∧ ¬ IsMulCommutative G := by
  obtain ⟨G, _, hA, hS, hI, a, b, hab⟩ := existsTwoGeneratedInfiniteSimpleAmenableGroup_holds
  refine ⟨G, inferInstance, a, b, hA, hab, fun hc => ?_⟩
  exact (Group.is_simple_iff_prime_card.1 hS).ne_zero Nat.card_eq_zero_of_infinite

end MathlibExtTest.GroupTheory.TwoGeneratedSimpleAmenableAIMGeometricGroupTheoryProblem121
