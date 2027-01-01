/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ConsecutiveOnesSubmatrixMemNP

/-!
# Tests for CONSECUTIVE ONES SUBMATRIX
-/

namespace CSLibExtTest.Complexity.NPComplete.ConsecutiveOnesSubmatrixMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.ConsecutiveBlockMinimization
open MetaMathlibExt.Complexity.NPComplete.ConsecutiveOnesSubmatrix

example : consecutiveOnesSubmatrixDec ∈ Cslib.Complexity.NP :=
  consecutiveOnesSubmatrix_mem_NP

-- With no rows, `K ≤ n` gives a yes-instance, however large the width.
example : consecutiveOnesSubmatrixDec
    (bitEncode ((1024, [], 1000) : ConsecutiveBlockMinimizationInstance)) = true := by
  simp only [consecutiveOnesSubmatrixDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨⟨fun _ h => by simp at h, by decide⟩, Fin.castLE (by decide),
    Fin.castLE_injective _, fun _ h => by simp at h⟩

-- With no rows, `K > n` gives a no-instance: there are not `K` distinct columns.
example : consecutiveOnesSubmatrixDec
    (bitEncode ((2, [], 3) : ConsecutiveBlockMinimizationInstance)) = false := by
  simp only [consecutiveOnesSubmatrixDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, f, hf, -⟩
  simpa using Fintype.card_le_of_injective f hf

-- A row of the wrong length makes a no-instance.
example : consecutiveOnesSubmatrixDec
    (bitEncode ((2, [[true]], 1) : ConsecutiveBlockMinimizationInstance)) = false := by
  simp [consecutiveOnesSubmatrixDec, bitDecode_bitEncode, WellFormed]

private abbrev triangle (k : ℕ) : ConsecutiveBlockMinimizationInstance :=
  (3, [[true, true, false], [false, true, true], [true, false, true]], k)

-- Any two columns of the rows `110`, `011`, `101` form a submatrix with consecutive ones.
example : ConsecutiveOnesSubmatrixFeasible (triangle 2) :=
  ⟨Fin.castLE (by decide), Fin.castLE_injective _, by decide⟩

-- All three columns do not: in every order some row has its two `1`'s at both ends.
example : ¬ ConsecutiveOnesSubmatrixFeasible (triangle 3) := by
  unfold ConsecutiveOnesSubmatrixFeasible
  decide

end CSLibExtTest.Complexity.NPComplete.ConsecutiveOnesSubmatrixMemNP
