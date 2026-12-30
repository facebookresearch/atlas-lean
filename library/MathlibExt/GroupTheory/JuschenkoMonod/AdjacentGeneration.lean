/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.JuschenkoMonod.FiveLevels
public import Mathlib.GroupTheory.SpecificGroups.Alternating

/-! # Generation by consecutive three-cycles

The product of neighboring transpositions is a consecutive three-cycle. Chaining these
products gives the product of any two adjacent transpositions, not necessarily neighboring
one another. Even words in the adjacent transpositions therefore lie in the generated group.
-/

public section

namespace MathlibExt.GroupTheory.JuschenkoMonod

open Equiv

/-- A subgroup of `S_(n+2)` containing the forward cycle on every three consecutive
positions contains the entire alternating group. -/
theorem alternatingGroup_le_of_consecutive {n : ℕ} (H : Subgroup (Perm (Fin (n + 2))))
    (h : ∀ i : Fin n, cycleThree i.castSucc.castSucc i.castSucc.succ i.succ.succ ∈ H) :
    alternatingGroup (Fin (n + 2)) ≤ H := by
  let s (i : Fin (n + 1)) := swap i.castSucc i.succ
  have hs (i : Fin (n + 1)) : s i * s i = 1 := swap_mul_self ..
  have hi (i : Fin (n + 1)) : (s i)⁻¹ = s i := swap_inv ..
  have sign (i : Fin (n + 1)) : Perm.sign (s i) = -1 := Perm.sign_swap Fin.castSucc_lt_succ.ne
  have chain (i : Fin (n + 1)) : s 0 * s i ∈ H := by
    induction i using Fin.induction with
    | zero => rw [hs]; exact H.one_mem
    | succ j ih =>
      have hj : s j.castSucc * s j.succ ∈ H := h j
      simpa only [mul_assoc, ← mul_assoc (s j.castSucc), hs, one_mul] using H.mul_mem ih hj
  have reverse (i : Fin (n + 1)) : s i * s 0 ∈ H := by
    simpa only [mul_inv_rev, hi] using H.inv_mem (chain i)
  intro g hg
  have hgen : g ∈ Submonoid.closure (Set.range s) := by
    rw [show Submonoid.closure (Set.range s) = ⊤ from Perm.mclosure_swap_castSucc_succ _]
    exact Submonoid.mem_top _
  suffices hall : (Perm.sign g = 1 → g ∈ H) ∧ (Perm.sign g = -1 → g * s 0 ∈ H) from
    hall.1 (Perm.mem_alternatingGroup.mp hg)
  clear hg
  induction hgen using Submonoid.closure_induction_right with
  | one => simp [H.one_mem]
  | mul_right f _ _ ht ih =>
    obtain ⟨i, rfl⟩ := ht
    rcases Int.units_eq_one_or (Perm.sign f) with he | he
    · simp only [map_mul, sign, he, one_mul]
      exact ⟨fun hbad => (by decide : (-1 : ℤˣ) ≠ 1) hbad |>.elim,
        fun _ => mul_assoc f _ _ ▸ H.mul_mem (ih.1 he) (reverse i)⟩
    · have hmem := H.mul_mem (ih.2 he) (chain i)
      have hft : f * s i ∈ H := by
        simpa only [mul_assoc, ← mul_assoc (s 0), hs, one_mul] using hmem
      constructor
      · exact fun _ => hft
      · intro hbad
        simp [map_mul, sign, he] at hbad

end MathlibExt.GroupTheory.JuschenkoMonod
