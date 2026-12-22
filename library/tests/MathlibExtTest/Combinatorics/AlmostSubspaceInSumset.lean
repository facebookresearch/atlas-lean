/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.AlmostSubspaceInSumset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Almost-subspace-in-sumset tests

The theorem applies to a two-point set of density one half in the binary plane.
At tolerance one quarter, its subgroup must be proper.
-/

namespace MathlibExtTest.Combinatorics.AlmostSubspaceInSumset

open MathlibExt.Combinatorics.AlmostSubspaceInSumsetWanted

example :
    let A : Finset (Fin 2 → ZMod 2) := {0, fun _ => 1}
    ∃ V : AddSubgroup (Fin 2 → ZMod 2),
      V ≠ ⊤ ∧ (3 / 4 : ℝ) * (V.carrier.ncard : ℝ) ≤
        ((V.carrier ∩ {x | ∃ a ∈ A, ∃ b ∈ A, a + b = x}).ncard : ℝ) := by
  intro A
  obtain ⟨C, E, -, -, h⟩ := conjecture_holds
  have hne : (fun _ : Fin 2 => (1 : ZMod 2)) ≠ 0 := by
    intro hzero
    have hz : (1 : ZMod 2) = 0 := congrFun hzero 0
    exact one_ne_zero hz
  have hcard : A.card = 2 := by
    simp [A, Ne.symm hne]
  obtain ⟨V, -, hV⟩ := h 2 A (1 / 2) (1 / 4) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [hcard])
  have hone : (fun _ : Fin 2 => (1 : ZMod 2)) + (fun _ => 1) = 0 := by
    funext i
    change (1 : ZMod 2) + 1 = 0
    decide
  have hsubset : {x | ∃ a ∈ A, ∃ b ∈ A, a + b = x} ⊆ (A : Set (Fin 2 → ZMod 2)) := by
    rintro _ ⟨a, ha, b, hb, rfl⟩
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [A, hone]
  have htop : (⊤ : AddSubgroup (Fin 2 → ZMod 2)).carrier.ncard = 4 := by
    change (Set.univ : Set (Fin 2 → ZMod 2)).ncard = 4
    simp [Set.ncard_univ, Nat.card_eq_fintype_card, ZMod.card]
  have hfrac : (1 : ℝ) - 1 / 4 = 3 / 4 := by norm_num
  rw [hfrac] at hV
  refine ⟨V, ?_, hV⟩
  intro hfull
  rw [hfull, htop] at hV
  have hbound : (V.carrier ∩ {x | ∃ a ∈ A, ∃ b ∈ A, a + b = x}).ncard ≤ A.card := by
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard (fun x hx => hsubset hx.2) A.finite_toSet
  have hmass :
      ((V.carrier ∩ {x | ∃ a ∈ A, ∃ b ∈ A, a + b = x}).ncard : ℝ) ≤ 2 := by
    exact_mod_cast hbound.trans_eq hcard
  rw [hfull] at hmass
  linarith

end MathlibExtTest.Combinatorics.AlmostSubspaceInSumset
