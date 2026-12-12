/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PartialDigestSupersetDefs

namespace MetaMathlibExt.Complexity.NPComplete.PartialDigestSuperset

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : PartialDigestSupersetInstance) :
    partialDigestSupersetDec (bitEncode i) = true ↔ WellFormed i ∧ PartialDigestSupersetFeasible i := by
  simp [partialDigestSupersetDec, bitDecode_bitEncode]

/-- A zero distance is excluded from the input multiset. -/
example :
    partialDigestSupersetDec (bitEncode (([0], 2) : PartialDigestSupersetInstance)) = false := by
  have hw : ¬ WellFormed (([0], 2) : PartialDigestSupersetInstance) := by
    unfold WellFormed; decide
  simp [partialDigestSupersetDec, bitDecode_bitEncode, hw]

/-- The points `0` and `1` have the one distance `1`. -/
private theorem distances_01 : distances {0, 1} = {1} := by decide

/-- One point has no distance. -/
private theorem distances_le_one (P : Finset ℤ) (hP : P.card ≤ 1) : distances P = 0 := by
  unfold distances
  rw [Multiset.map_eq_zero, Finset.val_eq_zero, Finset.filter_eq_empty_iff]
  rintro ⟨a, b⟩ hab hlt
  rw [Finset.mem_product] at hab
  exact absurd (Finset.card_le_one.1 hP a hab.1 b hab.2) (ne_of_lt hlt)

/-- The decision problem accepts the distance `1` with two points: `{0, 1}`. -/
example : partialDigestSupersetDec (bitEncode (([1], 2) : PartialDigestSupersetInstance)) =
    true :=
  (dec_bitEncode _).2 ⟨by unfold WellFormed; decide, {0, 1}, by decide, by
    rw [distances_01]; decide⟩

/-- It rejects the distance `1` with one point, a well-formed instance. -/
example : WellFormed (([1], 1) : PartialDigestSupersetInstance) ∧
    partialDigestSupersetDec (bitEncode (([1], 1) : PartialDigestSupersetInstance)) = false := by
  have h : ¬ PartialDigestSupersetFeasible (([1], 1) : PartialDigestSupersetInstance) := by
    rintro ⟨P, hP, hle⟩
    rw [distances_le_one P hP] at hle
    exact absurd hle (by decide)
  exact ⟨by unfold WellFormed; decide, by
    simp [partialDigestSupersetDec, bitDecode_bitEncode, h]⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : partialDigestSupersetDec [true] = false := by
  have h : bitDecode (α := PartialDigestSupersetInstance) [true] = none := rfl
  simp [partialDigestSupersetDec, h]

end MetaMathlibExt.Complexity.NPComplete.PartialDigestSuperset
