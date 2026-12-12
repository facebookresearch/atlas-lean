/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.CodeGenerationParallelAssignmentsDefs
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.CodeGenerationParallelAssignments

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The swap `v₀ ← op(v₁)`, `v₁ ← op(v₀)` with bound `K`. -/
private abbrev swap (K : ℕ) : CodeGenerationParallelAssignmentsInstance := (2, [[1], [0]], K)

/-- Two independent swaps on `v₀, v₁` and on `v₂, v₃`, with bound `K`. -/
private abbrev twoSwaps (K : ℕ) : CodeGenerationParallelAssignmentsInstance :=
  (4, [[1], [0], [3], [2]], K)

example (i : CodeGenerationParallelAssignmentsInstance) :
    codeGenerationParallelAssignmentsDec (bitEncode i) = true ↔
      WellFormed i ∧ CodeGenerationParallelAssignmentsFeasible i := by
  simp [codeGenerationParallelAssignmentsDec, bitDecode_bitEncode]

/-- In the identity order of the swap, `v₀` is assigned first although `B₁` still reads it:
one saved variable. -/
private theorem swap_one_feasible : CodeGenerationParallelAssignmentsFeasible (swap 1) := by
  refine ⟨Equiv.refl _, ?_⟩
  simp

/-- Whichever variable of a swap comes first is read by the later assignment. -/
private theorem swap_saved (π : Equiv.Perm (Fin 4)) (a b : Fin 4)
    (ha : [[1], [0], [3], [2]].getD b [] = [(a : ℕ)])
    (hb : [[1], [0], [3], [2]].getD a [] = [(b : ℕ)]) (hab : a ≠ b) :
    ∃ p, (π p = a ∨ π p = b) ∧ ∃ q, p < q ∧
      ((π p : ℕ) ∈ [[1], [0], [3], [2]].getD (π q) []) := by
  have hne : π.symm a ≠ π.symm b := fun h => hab (π.symm.injective h)
  rcases lt_or_gt_of_ne hne with h | h
  · refine ⟨π.symm a, Or.inl (by simp), π.symm b, h, ?_⟩
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, ha]; simp
  · refine ⟨π.symm b, Or.inr (by simp), π.symm a, h, ?_⟩
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, hb]; simp

/-- Each swap forces one saved variable, so two swaps need two. -/
private theorem twoSwaps_one_infeasible :
    ¬ CodeGenerationParallelAssignmentsFeasible (twoSwaps 1) := by
  rintro ⟨π, hK⟩
  obtain ⟨p, hp, hpS⟩ := swap_saved π 0 1 rfl rfl (by decide)
  obtain ⟨p', hp', hpS'⟩ := swap_saved π 2 3 rfl rfl (by decide)
  have hne : p ≠ p' := by
    rintro rfl
    rcases hp with h | h <;> rcases hp' with h' | h' <;> rw [h] at h' <;> exact absurd h' (by decide)
  have hsub : ({p, p'} : Set (Fin 4)) ⊆
      {p : Fin 4 | ∃ q, p < q ∧ ((π p : ℕ) ∈ [[1], [0], [3], [2]].getD (π q) [])} := by
    rintro x (rfl | rfl)
    · exact hpS
    · exact hpS'
  have h2 := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_pair hne] at h2
  exact absurd (h2.trans hK) (by decide)

/-- The decision problem accepts the encoding of the swap with bound `1`. -/
example : codeGenerationParallelAssignmentsDec (bitEncode (swap 1)) = true := by
  have hw : WellFormed (swap 1) := by unfold WellFormed; decide
  simp [codeGenerationParallelAssignmentsDec, bitDecode_bitEncode, hw, swap_one_feasible]

/-- It rejects the encoding of the well-formed two-swap instance with bound `1`. -/
example : WellFormed (twoSwaps 1) ∧
    codeGenerationParallelAssignmentsDec (bitEncode (twoSwaps 1)) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [codeGenerationParallelAssignmentsDec, bitDecode_bitEncode, twoSwaps_one_infeasible]

/-- Malformed: the bound `0`, although no order of the swap saves nothing. -/
example : ¬ WellFormed (swap 0) := by unfold WellFormed; decide

/-- Malformed: an operand set repeats a variable, names a variable out of range, or there is
one operand set too few. -/
example : ¬ WellFormed ((2, [[1, 1], [0]], 1) : CodeGenerationParallelAssignmentsInstance) ∧
    ¬ WellFormed ((2, [[2], [0]], 1) : CodeGenerationParallelAssignmentsInstance) ∧
    ¬ WellFormed ((2, [[1]], 1) : CodeGenerationParallelAssignmentsInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : codeGenerationParallelAssignmentsDec [true] = false := by
  have h : bitDecode (α := CodeGenerationParallelAssignmentsInstance) [true] = none := rfl
  simp [codeGenerationParallelAssignmentsDec, h]

end MetaMathlibExt.Complexity.NPComplete.CodeGenerationParallelAssignments
