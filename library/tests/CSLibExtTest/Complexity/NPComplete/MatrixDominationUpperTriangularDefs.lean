/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MatrixDominationUpperTriangularDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.MatrixDominationUpperTriangular

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.MatrixDomination

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : MatrixDominationInstance) :
    matrixDominationUpperTriangularDec (bitEncode i) = true ↔ WellFormed i ∧ UpperTriangular i ∧ MatrixDominationFeasible i := by
  simp [matrixDominationUpperTriangularDec, bitDecode_bitEncode]

/-- The `2 × 2` identity matrix with bound `1`. -/
private abbrev id2 : MatrixDominationInstance := (2, [[true, false], [false, true]], 1)

/-- The `2 × 2` matrix with its only `1` below the diagonal, with bound `1`. -/
private abbrev lower : MatrixDominationInstance := (2, [[false, false], [true, false]], 1)

/-- The non-zero entries of the `2 × 2` identity matrix are its diagonal. -/
private theorem id2_entry (r c : ℕ) : Entry id2 r c ↔ (r = 0 ∧ c = 0) ∨ (r = 1 ∧ c = 1) := by
  rcases r with _ | _ | r <;> rcases c with _ | _ | c <;> simp [Entry]

/-- The only non-zero entry of `lower` is `(1, 0)`. -/
private theorem lower_entry (r c : ℕ) : Entry lower r c ↔ r = 1 ∧ c = 0 := by
  rcases r with _ | _ | r <;> rcases c with _ | _ | c <;> simp [Entry]

/-- Upper triangularity asks that every non-zero entry `(r, c)` have `r ≤ c`. -/
example (i : MatrixDominationInstance) : UpperTriangular i ↔ ∀ r c, Entry i r c → r ≤ c :=
  Iff.rfl

/-- The decision problem accepts the `1 × 1` matrix `[1]` with bound `1`. -/
example : matrixDominationUpperTriangularDec
    (bitEncode ((1, [[true]], 1) : MatrixDominationInstance)) = true := by
  have hent : ∀ r c, Entry ((1, [[true]], 1) : MatrixDominationInstance) r c ↔ r = 0 ∧ c = 0 := by
    intro r c
    rcases r with _ | r <;> rcases c with _ | c <;> simp [Entry]
  refine (dec_bitEncode _).2 ⟨by unfold WellFormed; decide, fun r c h => ?_,
    {(0, 0)}, by simp, by simp [hent], fun r c h => ⟨(0, 0), by simp, by simp [(hent r c).1 h]⟩⟩
  have := (hent r c).1 h
  omega

/-- It rejects the upper triangular identity matrix with bound `1`: one entry cannot dominate
both diagonal entries. -/
example : WellFormed id2 ∧ UpperTriangular id2 ∧
    matrixDominationUpperTriangularDec (bitEncode id2) = false := by
  have hut : UpperTriangular id2 := fun r c h => by have := (id2_entry r c).1 h; omega
  have hinf : ¬ MatrixDominationFeasible id2 := by
    rintro ⟨C, hC, hent, hdom⟩
    obtain ⟨p, hp, hp0⟩ := hdom 0 0 ((id2_entry 0 0).2 (Or.inl ⟨rfl, rfl⟩))
    obtain ⟨q, hq, hq1⟩ := hdom 1 1 ((id2_entry 1 1).2 (Or.inr ⟨rfl, rfl⟩))
    have hpq : p = q := Finset.card_le_one.1 hC p hp q hq
    subst hpq
    have := (id2_entry _ _).1 (hent p hp)
    omega
  exact ⟨by unfold WellFormed; decide, hut, by
    simp [matrixDominationUpperTriangularDec, bitDecode_bitEncode, hinf]⟩

/-- It rejects `lower`, a well-formed matrix dominated by its one entry: only the upper
triangular condition rejects it. -/
example : WellFormed lower ∧ MatrixDominationFeasible lower ∧
    matrixDominationUpperTriangularDec (bitEncode lower) = false := by
  have hut : ¬ UpperTriangular lower := fun h => absurd (h 1 0 ((lower_entry 1 0).2 ⟨rfl, rfl⟩))
    (by decide)
  refine ⟨by unfold WellFormed; decide, ⟨{(1, 0)}, by simp, by simp [lower_entry],
    fun r c h => ⟨(1, 0), by simp, Or.inl ((lower_entry r c).1 h).1.symm⟩⟩, by
    simp [matrixDominationUpperTriangularDec, bitDecode_bitEncode, hut]⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : matrixDominationUpperTriangularDec [true] = false := by
  have h : bitDecode (α := MatrixDominationInstance) [true] = none := rfl
  simp [matrixDominationUpperTriangularDec, h]

end MetaMathlibExt.Complexity.NPComplete.MatrixDominationUpperTriangular
