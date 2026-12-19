/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MatrixCoverPositiveDefiniteDefs
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.Order.Star.Real

namespace MetaMathlibExt.Complexity.NPComplete.MatrixCoverPositiveDefinite

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.MatrixCover (MatrixCoverInstance MatrixCoverFeasible)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : MatrixCoverInstance) :
    matrixCoverPositiveDefiniteDec (bitEncode i) = true ↔ WellFormed i ∧ MatrixCoverFeasible i := by
  simp [matrixCoverPositiveDefiniteDec, bitDecode_bitEncode]

/-- The matrix `(1)` is the `1 × 1` identity. -/
private theorem one_matrix (K : ℕ × ℕ) : realMatrix ((1, [[1]], K) : MatrixCoverInstance) = 1 := by
  ext a b
  fin_cases a
  fin_cases b
  simp [realMatrix]

/-- The positive definite identity `(1)` with bound `1`: `f = 1` gives `1 ≤ 1`, so the decision
problem accepts. -/
example : matrixCoverPositiveDefiniteDec (bitEncode ((1, [[1]], (1,
    0)) : MatrixCoverInstance)) = true := by
  have hw : WellFormed ((1, [[1]], (1, 0)) : MatrixCoverInstance) :=
    ⟨by unfold MatrixCover.WellFormed; decide, one_matrix _ ▸ Matrix.PosDef.one⟩
  have hf : MatrixCoverFeasible ((1, [[1]], (1, 0)) : MatrixCoverInstance) :=
    ⟨fun _ => 1, fun _ _ => Or.inl rfl, by simp⟩
  simp [matrixCoverPositiveDefiniteDec, bitDecode_bitEncode, hw, hf]

/-- With bound `0` the sum `f(0)²` is `1` for both signs: the decision problem rejects. -/
example : WellFormed ((1, [[1]], (0, 0)) : MatrixCoverInstance) ∧
    matrixCoverPositiveDefiniteDec (bitEncode ((1, [[1]], (0,
        0)) : MatrixCoverInstance)) = false := by
  have hf : ¬ MatrixCoverFeasible ((1, [[1]], (0, 0)) : MatrixCoverInstance) := by
    rintro ⟨f, hf, hsum⟩
    simp only [Finset.sum_range_one] at hsum
    rcases hf 0 (by decide) with h | h <;> simp [h] at hsum
  exact ⟨⟨by unfold MatrixCover.WellFormed; decide, one_matrix _ ▸ Matrix.PosDef.one⟩,
    by simp [matrixCoverPositiveDefiniteDec, bitDecode_bitEncode, hf]⟩

/-- The zero matrix `(0)` meets the bound `0`, but it is not positive definite (its diagonal is
not positive): the decision problem rejects it. -/
example : MatrixCoverFeasible ((1, [[0]], (0, 0)) : MatrixCoverInstance) ∧
    matrixCoverPositiveDefiniteDec (bitEncode ((1, [[0]], (0,
        0)) : MatrixCoverInstance)) = false := by
  have hw : ¬ WellFormed ((1, [[0]], (0, 0)) : MatrixCoverInstance) := by
    rintro ⟨-, h⟩
    have := h.diag_pos (i := 0)
    simp [realMatrix] at this
  exact ⟨⟨fun _ => 1, fun _ _ => Or.inl rfl, by simp⟩, by simp [matrixCoverPositiveDefiniteDec,
      bitDecode_bitEncode, hw]⟩

/-- The matrix `[[1, 1], [0, 1]]` meets the bound `1` with signs `1, -1`, but it is not symmetric,
so not positive definite: the decision problem rejects it. -/
example : MatrixCoverFeasible ((2, [[1, 1], [0, 1]], (1, 0)) : MatrixCoverInstance) ∧
    matrixCoverPositiveDefiniteDec (bitEncode ((2, [[1, 1], [0, 1]], (1,
        0)) : MatrixCoverInstance)) = false := by
  have hw : ¬ WellFormed ((2, [[1, 1], [0, 1]], (1, 0)) : MatrixCoverInstance) := by
    rintro ⟨-, h⟩
    have := congrFun (congrFun h.isHermitian 0) 1
    simp [realMatrix, Matrix.conjTranspose_apply] at this
  refine ⟨⟨fun j => if j = 0 then 1 else -1, fun j hj => ?_, ?_⟩,
    by simp [matrixCoverPositiveDefiniteDec, bitDecode_bitEncode, hw]⟩
  · by_cases h : j = 0 <;> simp [h]
  · simp [Finset.sum_range_succ]

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : matrixCoverPositiveDefiniteDec [true] = false := by
  have h : bitDecode (α := MatrixCoverInstance) [true] = none := rfl
  simp [matrixCoverPositiveDefiniteDec, h]

end MetaMathlibExt.Complexity.NPComplete.MatrixCoverPositiveDefinite
