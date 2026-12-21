/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.CircularOnesSubmatrixMemNP
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP

/-! # Boundary cases for circular ones submatrix selection -/

namespace CSLibExtTest.Complexity.NPComplete.CircularOnesSubmatrix

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.CircularOnesSubmatrix
open MetaMathlibExt.Complexity.NPComplete.MaximumLeafSpanningTree (ascending)

-- Ranks, not column numbers, must increase strictly, including the final comparison with K.
example : ascending Prod.fst [(0, 2), (1, 0)] (2, 0) = true := by decide
example : ascending Prod.fst [(0, 2), (0, 1)] (2, 0) = false := by decide
example : ascending Prod.fst [(0, 2), (2, 1)] (2, 0) = false := by decide

-- The two rows need opposite choices of bit in the displayed order.
example : circularOnesSubmatrixDec (bitEncode
    ((3, [[true, false, true], [false, true, false]], 3) : ℕ × List (List Bool) × ℕ)) = true := by
  simp only [circularOnesSubmatrixDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by simp, id, Function.injective_id, ?_⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨Or.inr (by unfold EntriesConsecutive; decide), Or.inl (by unfold EntriesConsecutive; decide)⟩

-- Neither bit is consecutive in this order.
example : ¬EntriesConsecutive [true, false, true, false] (id : Fin 4 → Fin 4) true ∧
    ¬EntriesConsecutive [true, false, true, false] (id : Fin 4 → Fin 4) false := by
  unfold EntriesConsecutive
  decide

-- Even with no rows, the number of available columns is binding.
example (n k : ℕ) : circularOnesSubmatrixDec
    (bitEncode ((n, [], k) : ℕ × List (List Bool) × ℕ)) = true ↔ 0 < k ∧ k ≤ n := by
  simp only [circularOnesSubmatrixDec, bitDecode_bitEncode, decide_eq_true_eq]
  constructor
  · rintro ⟨hw, f, hi, -⟩
    exact ⟨hw.2, by simpa using Fintype.card_le_of_injective f hi⟩
  · rintro ⟨hk, hn⟩
    exact ⟨⟨by simp, hk⟩, Fin.castLE hn, Fin.castLE_injective hn, by simp⟩

example : circularOnesSubmatrixDec
    (bitEncode ((2, [[false]], 1) : ℕ × List (List Bool) × ℕ)) = false := by
  simp [circularOnesSubmatrixDec]

example : circularOnesSubmatrixDec [true] = false := by
  have h : bitDecode (α := ℕ × List (List Bool) × ℕ) [true] = none := rfl
  simp [circularOnesSubmatrixDec, h]

example : circularOnesSubmatrixDec ∈ Cslib.Complexity.NP := circularOnesSubmatrix_mem_NP

end CSLibExtTest.Complexity.NPComplete.CircularOnesSubmatrix
