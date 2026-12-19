/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.SparseMatrixCompressionKThreeDefs
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.SparseMatrixCompressionKThree

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.SparseMatrixCompression

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : SparseMatrixCompressionInstance) :
    sparseMatrixCompressionKThreeDec (bitEncode i) = true ↔
      WellFormed i ∧ SparseMatrixCompressionFeasible i := by
  simp [sparseMatrixCompressionKThreeDec, bitDecode_bitEncode]

/-- The diagonal `2 × 2` matrix compresses into `b = [1, 2, 0, 0, 0]` with `K = 3`. -/
example : sparseMatrixCompressionKThreeDec
    (bitEncode ((2, [[true, false], [false, true]], 3) : SparseMatrixCompressionInstance)) =
      true := by
  have hw : WellFormed ((2, [[true, false], [false, true]], 3) :
      SparseMatrixCompressionInstance) :=
    ⟨by unfold SparseMatrixCompression.WellFormed; decide, rfl⟩
  have hf : SparseMatrixCompressionFeasible (2, [[true, false], [false, true]], 3) :=
    ⟨[1, 2, 0, 0, 0], rfl, by decide, fun _ => 0, by decide⟩
  simp [sparseMatrixCompressionKThreeDec, bitDecode_bitEncode, hw, hf]

/-- Four one-entry rows, all `1`, need four distinct shifts, but `K = 3` allows three. -/
private theorem four_rows_infeasible :
    ¬ SparseMatrixCompressionFeasible (1, [[true], [true], [true], [true]], 3) := by
  rintro ⟨b, -, -, s, h⟩
  obtain ⟨r, r', hne, hs⟩ := Fintype.exists_ne_map_eq_of_card_lt s (by simp)
  have h₁ := (h r 0).1 (by fin_cases r <;> rfl)
  have h₂ := (h r' 0).1 (by fin_cases r' <;> rfl)
  rw [hs] at h₁
  exact hne (Fin.ext (by simp at h₁ h₂; omega))

/-- The decision problem rejects the well-formed four-row instance with `K = 3`. -/
example : WellFormed ((1, [[true], [true], [true], [true]], 3) :
      SparseMatrixCompressionInstance) ∧
    sparseMatrixCompressionKThreeDec
      (bitEncode ((1, [[true], [true], [true], [true]], 3) : SparseMatrixCompressionInstance)) =
        false :=
  ⟨⟨by unfold SparseMatrixCompression.WellFormed; decide, rfl⟩,
    by simp [sparseMatrixCompressionKThreeDec, bitDecode_bitEncode, four_rows_infeasible]⟩

/-- The parent accepts the diagonal matrix with `K = 1`, but the restriction needs `K = 3`. -/
example : SparseMatrixCompression.WellFormed (2, [[true, false], [false, true]], 1) ∧
    SparseMatrixCompressionFeasible (2, [[true, false], [false, true]], 1) ∧
    ¬ WellFormed ((2, [[true, false], [false, true]], 1) : SparseMatrixCompressionInstance) :=
  ⟨by unfold SparseMatrixCompression.WellFormed; decide,
    ⟨[1, 2, 0], rfl, by decide, fun _ => 0, by decide⟩, fun h => absurd h.2 (by decide)⟩

/-- `K = 3` still needs `K ≤ mn`: one `1 × 1` row is malformed. -/
example : ¬ WellFormed ((1, [[true]], 3) : SparseMatrixCompressionInstance) := fun h =>
  absurd h.1 (by unfold SparseMatrixCompression.WellFormed; decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : sparseMatrixCompressionKThreeDec [true] = false := by
  have h : bitDecode (α := SparseMatrixCompressionInstance) [true] = none := rfl
  simp [sparseMatrixCompressionKThreeDec, h]

end MetaMathlibExt.Complexity.NPComplete.SparseMatrixCompressionKThree
