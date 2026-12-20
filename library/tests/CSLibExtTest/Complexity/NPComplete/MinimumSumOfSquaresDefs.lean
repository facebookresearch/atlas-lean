/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MinimumSumOfSquaresDefs

namespace MetaMathlibExt.Complexity.NPComplete.MinimumSumOfSquares

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : MinimumSumOfSquaresInstance) :
    minimumSumOfSquaresDec (bitEncode i) = true ↔ WellFormed i ∧ MinimumSumOfSquaresFeasible i := by
  simp [minimumSumOfSquaresDec, bitDecode_bitEncode]

/-- Two elements of size `1`, `K` parts, and the bound `J`. -/
private abbrev pair (K J : ℕ) : MinimumSumOfSquaresInstance := ([1, 1], K, J)

/-- Splitting the pair into two parts gives `1 + 1 = 2`. -/
private theorem pair_two_feasible : MinimumSumOfSquaresFeasible (pair 2 2) := by
  unfold MinimumSumOfSquaresFeasible sumOfSquares; decide

/-- Every partition into two parts costs `2` or `4`. -/
private theorem pair_one_infeasible : ¬ MinimumSumOfSquaresFeasible (pair 2 1) := by
  unfold MinimumSumOfSquaresFeasible sumOfSquares; decide

/-- The decision problem accepts the encoding of `pair 2 2`. -/
example : minimumSumOfSquaresDec (bitEncode (pair 2 2)) = true := by
  have hw : WellFormed (pair 2 2) := by unfold WellFormed; decide
  simp [minimumSumOfSquaresDec, bitDecode_bitEncode, hw, pair_two_feasible]

/-- It rejects the encoding of the well-formed instance `pair 2 1`. -/
example : WellFormed (pair 2 1) ∧ minimumSumOfSquaresDec (bitEncode (pair 2 1)) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [minimumSumOfSquaresDec, bitDecode_bitEncode, pair_one_infeasible]

/-- One part holds everything: `(1 + 1)² = 4`. -/
example : sumOfSquares [1, 1] (fun _ : Fin 2 => (0 : Fin 1)) = 4 := by
  unfold sumOfSquares; decide

/-- Malformed: sizes `0`. The feasibility predicate alone accepts the instance. -/
example : MinimumSumOfSquaresFeasible ([0, 0], 1, 1) ∧
    ¬ WellFormed (([0, 0], 1, 1) : MinimumSumOfSquaresInstance) ∧
    minimumSumOfSquaresDec (bitEncode (([0, 0], 1, 1) : MinimumSumOfSquaresInstance)) =
      false := by
  have hw : ¬ WellFormed (([0, 0], 1, 1) : MinimumSumOfSquaresInstance) := by
    unfold WellFormed; decide
  refine ⟨by unfold MinimumSumOfSquaresFeasible sumOfSquares; decide, hw, ?_⟩
  simp [minimumSumOfSquaresDec, bitDecode_bitEncode, hw]

/-- Malformed: more parts than elements, and the bound `0`. -/
example : ¬ WellFormed (pair 3 9) ∧ ¬ WellFormed (pair 2 0) := by
  unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : minimumSumOfSquaresDec [true] = false := by
  have h : bitDecode (α := MinimumSumOfSquaresInstance) [true] = none := rfl
  simp [minimumSumOfSquaresDec, h]

end MetaMathlibExt.Complexity.NPComplete.MinimumSumOfSquares
