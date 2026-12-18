/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PrunedTrieSpaceMinimizationDefs

namespace MetaMathlibExt.Complexity.NPComplete.PrunedTrieSpaceMinimization

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : PrunedTrieSpaceMinimizationInstance) :
    prunedTrieSpaceMinimizationDec (bitEncode i) = true ↔
      WellFormed i ∧ PrunedTrieSpaceMinimizationFeasible i := by
  simp [prunedTrieSpaceMinimizationDec, bitDecode_bitEncode]

/-- Two elements and the functions `fs`, bound `K`. -/
private abbrev two (F : List (List ℕ)) (K : ℕ) : PrunedTrieSpaceMinimizationInstance := (2, F, K)

/-- The one function `[1, 2]` separates the two elements at once, so no tuple is shared. -/
private theorem separate : PrunedTrieSpaceMinimizationFeasible (two [[1, 2]] 1) :=
  ⟨[[1, 2]], by decide, by decide, by unfold Distinguishes value; decide,
    by unfold numShared prefixTuple value; decide⟩

/-- A constant function cannot separate the two elements. -/
private theorem constant : ¬ PrunedTrieSpaceMinimizationFeasible (two [[1, 1]] 1) := by
  rintro ⟨fs, -, hF, hd, -⟩
  obtain ⟨f, hf, hne⟩ := hd ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
  have := hF f hf
  simp only [List.mem_singleton] at this
  subst this
  exact hne rfl

/-- After one constant function, both elements still share the tuple `(1)`. -/
example : numShared 2 [[1, 1], [1, 2]] 1 = 1 ∧ numShared 2 [[1, 1], [1, 2]] 2 = 0 := by
  unfold numShared prefixTuple value; decide

/-- The decision problem accepts `two [[1, 2]] 1`. -/
example : prunedTrieSpaceMinimizationDec (bitEncode (two [[1, 2]] 1)) = true :=
  (dec_bitEncode _).2 ⟨by unfold WellFormed; decide, separate⟩

/-- It rejects the well-formed instance `two [[1, 1]] 1`. -/
example : WellFormed (two [[1, 1]] 1) ∧
    prunedTrieSpaceMinimizationDec (bitEncode (two [[1, 1]] 1)) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [prunedTrieSpaceMinimizationDec, bitDecode_bitEncode, constant]

/-- Malformed: the bound `0`, which the separating function still meets. -/
example : PrunedTrieSpaceMinimizationFeasible (two [[1, 2]] 0) ∧ ¬ WellFormed (two [[1, 2]] 0) :=
  ⟨⟨[[1, 2]], by decide, by decide, by unfold Distinguishes value; decide,
    by unfold numShared prefixTuple value; decide⟩, by unfold WellFormed; decide⟩

/-- Malformed: a value `0`, a function of the wrong length, or a repeated function. -/
example : ¬ WellFormed (two [[0, 1]] 1) ∧ ¬ WellFormed (two [[1]] 1) ∧
    ¬ WellFormed (two [[1, 2], [1, 2]] 1) := by
  unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : prunedTrieSpaceMinimizationDec [true] = false := by
  have h : bitDecode (α := PrunedTrieSpaceMinimizationInstance) [true] = none := rfl
  simp [prunedTrieSpaceMinimizationDec, h]

end MetaMathlibExt.Complexity.NPComplete.PrunedTrieSpaceMinimization
