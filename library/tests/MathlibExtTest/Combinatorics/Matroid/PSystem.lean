/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Fintype.Powerset
import Mathlib.Order.Interval.Set.Basic
import MathlibExt.Combinatorics.Matroid.PSystem

namespace Finset

local notation "ground₃" => (univ : Finset (Fin 3))
local notation "splitFamily" => ({∅, {0}, {1}, {2}, {1, 2}} : Finset (Finset (Fin 3)))

-- Exhaustively check the independence axioms and bound for all eight restrictions.
example : (ground₃).IsPSystem (↑splitFamily) 2 := by
  apply (isPSystem_iff_forall_insert _ _ _).2
  refine ⟨by decide, ?_, fun _ _ => subset_univ _, ?_⟩
  · have hdown : ∀ A B : Finset (Fin 3), A ⊆ B → B ∈ splitFamily → A ∈ splitFamily := by
      decide
    exact fun _ _ hAB hB => hdown _ _ hAB hB
  · change ∀ Y : Finset (Fin 3), Y ⊆ ground₃ → ∀ A B : Finset (Fin 3),
      (A ∈ splitFamily ∧ A ⊆ Y ∧ ∀ e ∈ Y \ A, insert e A ∉ splitFamily) →
      (B ∈ splitFamily ∧ B ⊆ Y ∧ ∀ e ∈ Y \ B, insert e B ∉ splitFamily) → A.card ≤ 2 * B.card
    decide

-- Both facets are maximal, but their sizes are 2 and 1, respectively.
example : ¬ (ground₃).IsPSystem (↑splitFamily) 1 := by
  intro hp
  have h := (isPSystem_iff_forall_insert _ _ _).1 hp
  exact (by decide : ¬ ({1, 2} : Finset (Fin 3)).card ≤ 1 * ({0} : Finset (Fin 3)).card)
    (h.2.2.2 ground₃ (subset_univ _) {1, 2} {0} (by decide) (by decide))

-- The full ground set has two maximal members of size 2, but the restriction
-- to {0, 1, 2} has one maximal member of size 2 and one of size 1.
example : ¬ (univ : Finset (Fin 4)).IsPSystem
    (↑({∅, {0}, {1}, {2}, {3}, {0, 1}, {2, 3}} : Finset (Finset (Fin 4)))) 1 := by
  intro hp
  have h := (isPSystem_iff_forall_insert _ _ _).1 hp
  exact (by decide : ¬ ({0, 1} : Finset (Fin 4)).card ≤ 1 * ({2} : Finset (Fin 4)).card)
    (h.2.2.2 {0, 1, 2} (subset_univ _) {0, 1} {2} (by decide) (by decide))

-- When every subset is independent, the only maximal independent subset of Y is Y itself.
example (E : Finset ℕ) : E.IsPSystem (Set.Iic E) 1 := by
  apply (isPSystem_iff_forall_insert _ _ _).2
  refine ⟨Set.mem_Iic.mpr (empty_subset _), IsLowerSet.Iic _, Set.Subset.rfl, ?_⟩
  intro Y hY A B hA hB
  have hEq (I : Finset ℕ) (hIY : I ⊆ Y) (hI : ∀ e ∈ Y \ I, insert e I ∉ Set.Iic E) :
      I = Y := by
    apply Subset.antisymm hIY
    intro e he
    by_contra heI
    exact hI e (mem_sdiff.mpr ⟨he, heI⟩) (Set.mem_Iic.mpr ((insert_subset he hIY).trans hY))
  rw [hEq A hA.2.1 hA.2.2, hEq B hB.2.1 hB.2.2, Nat.one_mul]

-- The only independent subset of the empty ground set has size zero, even at p = 0.
example : (∅ : Finset ℕ).IsPSystem (Set.Iic (∅ : Finset ℕ)) 0 := by
  apply (isPSystem_iff_forall_insert _ _ _).2
  refine ⟨Set.mem_Iic.mpr le_rfl, IsLowerSet.Iic _, Set.Subset.rfl, ?_⟩
  intro Y hY A _ hA _
  rw [subset_empty.mp (hA.2.1.trans hY)]
  simp

-- The size bound alone does not make a family an independence system.
example : ¬ (ground₃).IsPSystem (∅ : Set (Finset (Fin 3))) 2 := by
  intro hp
  exact Set.notMem_empty _ ((isPSystem_iff_forall_insert _ _ _).1 hp).1

example : ¬ (ground₃).IsPSystem (↑({∅, {0, 1}} : Finset (Finset (Fin 3)))) 2 := by
  intro hp
  have h := (isPSystem_iff_forall_insert _ _ _).1 hp
  have hmem := h.2.1 (show ({0} : Finset (Fin 3)) ⊆ {0, 1} by decide) (by decide)
  exact (by decide : ({0} : Finset (Fin 3)) ∉ ({∅, {0, 1}} : Finset (Finset (Fin 3)))) hmem

-- A family containing a nonempty set is not a system on the empty ground set.
example : ¬ (∅ : Finset ℕ).IsPSystem (Set.Iic ({0} : Finset ℕ)) 1 := by
  intro hp
  have h := (isPSystem_iff_forall_insert _ _ _).1 hp
  have hmem : ({0} : Finset ℕ) ∈ Set.Iic ∅ := h.2.2.1 (Set.mem_Iic.mpr le_rfl)
  exact (by decide : ¬ ({0} : Finset ℕ) ⊆ ∅) (Set.mem_Iic.mp hmem)

end Finset
