/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.TheoryOfComputation.StabilizerGroup

/-!
# Tests for stabilizer groups and stabilizer states

A single two-qubit `Z ⊗ Z` stabilizer has a two-dimensional code. The Bell stabilizer
has a normalized state unique up to phase. The unnormalized Bell vector fails
the sum-of-squares condition, and a subgroup containing `-I` is excluded.
-/

@[expose] public section

namespace CSLibExtTest.TheoryOfComputation.StabilizerGroup

open Cslib.CodingTheory Cslib.StabilizerGroupWanted
open scoped BigOperators

private def singleZ : Subgroup (PauliGroup 2) where
  carrier := {1, ⟨0, 0, 1⟩}
  one_mem' := by decide
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide
  inv_mem' := by
    intro a ha
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    rcases ha with rfl | rfl <;> decide

private theorem singleZ_stabilizer : IsStabilizerGroup singleZ := by
  constructor
  · intro a b ha hb
    change a ∈ ({1, ⟨0, 0, 1⟩} : Set (PauliGroup 2)) at ha
    change b ∈ ({1, ⟨0, 0, 1⟩} : Set (PauliGroup 2)) at hb
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide
  · change (⟨2, 0, 0⟩ : PauliGroup 2) ∉ ({1, ⟨0, 0, 1⟩} : Set _)
    decide

private theorem singleZ_card : Nat.card ↥singleZ = 2 := by
  change Nat.card ↥({1, ⟨0, 0, 1⟩} : Set (PauliGroup 2)) = 2
  rw [Nat.card_coe_set_eq, Set.ncard_pair (by decide)]

example : Module.finrank ℂ (stabilizerCodeSpace singleZ) = 2 := by
  obtain ⟨_, r, _, _, _, _, hcard, hdim, _⟩ :=
    stabilizer_group_state singleZ singleZ_stabilizer
  have hr : r = 1 := Nat.pow_right_injective (by decide : 2 ≤ 2)
    (hcard.symm.trans singleZ_card)
  simpa only [hr, Nat.reduceSub, pow_one] using hdim

private def bell : Subgroup (PauliGroup 2) where
  carrier := {1, ⟨0, 1, 0⟩, ⟨0, 0, 1⟩, ⟨0, 1, 1⟩}
  one_mem' := by decide
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl | rfl | rfl <;>
      rcases hb with rfl | rfl | rfl | rfl <;> decide
  inv_mem' := by
    intro a ha
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    rcases ha with rfl | rfl | rfl | rfl <;> decide

private theorem bell_stabilizer : IsStabilizerGroup bell := by
  constructor
  · intro a b ha hb
    change a ∈ ({1, ⟨0, 1, 0⟩, ⟨0, 0, 1⟩, ⟨0, 1, 1⟩} : Set (PauliGroup 2)) at ha
    change b ∈ ({1, ⟨0, 1, 0⟩, ⟨0, 0, 1⟩, ⟨0, 1, 1⟩} : Set (PauliGroup 2)) at hb
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl | rfl | rfl <;>
      rcases hb with rfl | rfl | rfl | rfl <;> decide
  · change (⟨2, 0, 0⟩ : PauliGroup 2) ∉
      ({1, ⟨0, 1, 0⟩, ⟨0, 0, 1⟩, ⟨0, 1, 1⟩} : Set _)
    decide

private theorem bell_card : Nat.card ↥bell = 4 := by
  change Nat.card ↥({1, ⟨0, 1, 0⟩, ⟨0, 0, 1⟩, ⟨0, 1, 1⟩} : Set (PauliGroup 2)) = 4
  rw [Nat.card_coe_set_eq, Set.ncard_insert_of_notMem (by decide),
    Set.ncard_insert_of_notMem (by decide), Set.ncard_pair (by decide)]

example : ∃ ψ : (Fin 2 → ZMod 2) → ℂ, IsStabilizerState bell ψ
    ∧ ∀ φ : (Fin 2 → ZMod 2) → ℂ, IsStabilizerState bell φ →
      ∃ c : ℂ, ‖c‖ = 1 ∧ φ = c • ψ := by
  obtain ⟨_, r, _, _, _, _, hcard, _, hstate⟩ :=
    stabilizer_group_state bell bell_stabilizer
  have hr : r = 2 := Nat.pow_right_injective (by decide : 2 ≤ 2)
    (hcard.symm.trans bell_card)
  exact hstate hr

private def unnormalizedBell : (Fin 2 → ZMod 2) → ℂ :=
  Pi.single 0 1 + Pi.single 1 1

private theorem unnormalizedBell_normSq :
    ∑ x, Complex.normSq (unnormalizedBell x) = 2 := by
  have h : ∀ x, Complex.normSq (unnormalizedBell x) =
      (if x = 0 then 1 else 0) + (if x = 1 then 1 else 0) := by
    intro x
    by_cases h0 : x = 0
    · subst x
      simp [unnormalizedBell]
    · by_cases h1 : x = 1
      · subst x
        simp [unnormalizedBell]
      · simp [unnormalizedBell, h0, h1]
  simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  norm_num

example : ¬ IsStabilizerState bell unnormalizedBell := by
  intro h
  have heq := h.2.1
  rw [unnormalizedBell_normSq] at heq
  norm_num at heq

example : ¬ IsStabilizerGroup
    (Subgroup.closure {(⟨2, 0, 0⟩ : PauliGroup 2)}) := by
  intro h
  exact h.2 (Subgroup.subset_closure (Set.mem_singleton _))

end CSLibExtTest.TheoryOfComputation.StabilizerGroup
