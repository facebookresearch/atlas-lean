/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.TwoDedicatedProcessorReleaseDatesDefs

namespace MetaMathlibExt.Complexity.NPComplete.TwoDedicatedProcessorReleaseDates

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

example (i : TwoDedicatedProcessorReleaseDatesInstance) :
    twoDedicatedProcessorReleaseDatesDec (bitEncode i) = true ↔
      WellFormed i ∧ TwoDedicatedProcessorReleaseDatesFeasible i := by
  simp [twoDedicatedProcessorReleaseDatesDec, bitDecode_bitEncode]

/-- A unit task on processor `0` and a unit task on processors `0` and `1`, both released at
`0`; bound `K`. -/
private abbrev shared (K : ℕ) : TwoDedicatedProcessorReleaseDatesInstance :=
  ([(1, [0], 0), (1, [0, 1], 0)], K)

/-- The tasks run one after the other on `[0, 1)` and `[1, 2)`. -/
private theorem shared_two_feasible : TwoDedicatedProcessorReleaseDatesFeasible (shared 2) :=
  ⟨fun j => j, by decide, by decide⟩

/-- Bound `1` needs both tasks at time `0`, but they share processor `0`. -/
private theorem shared_one_infeasible :
    ¬ TwoDedicatedProcessorReleaseDatesFeasible (shared 1) := by
  rintro ⟨s, hK, hdis⟩
  have h0 : 0 ≤ s ⟨0, by decide⟩ ∧ s ⟨0, by decide⟩ + 1 ≤ 1 := hK ⟨0, by decide⟩
  have h1 : 0 ≤ s ⟨1, by decide⟩ ∧ s ⟨1, by decide⟩ + 1 ≤ 1 := hK ⟨1, by decide⟩
  have hd := hdis ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) ⟨0, by simp, by simp⟩
  change s ⟨0, by decide⟩ + 1 ≤ s ⟨1, by decide⟩ ∨ s ⟨1, by decide⟩ + 1 ≤ s ⟨0, by decide⟩ at hd
  omega

/-- The decision problem accepts the encoding of `shared 2`. -/
example : twoDedicatedProcessorReleaseDatesDec (bitEncode (shared 2)) = true := by
  have hw : WellFormed (shared 2) := by unfold WellFormed; decide
  simp [twoDedicatedProcessorReleaseDatesDec, bitDecode_bitEncode, hw, shared_two_feasible]

/-- It rejects the encoding of the well-formed instance `shared 1`. -/
example : WellFormed (shared 1) ∧
    twoDedicatedProcessorReleaseDatesDec (bitEncode (shared 1)) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [twoDedicatedProcessorReleaseDatesDec, bitDecode_bitEncode, shared_one_infeasible]

/-- A release date delays the task: released at `3`, a unit task completes at `4`, so bound `3`
fails and bound `4` holds. -/
example : ¬ TwoDedicatedProcessorReleaseDatesFeasible ([(1, [0], 3)], 3) ∧
    TwoDedicatedProcessorReleaseDatesFeasible ([(1, [0], 3)], 4) := by
  refine ⟨?_, ⟨fun _ => 3, by decide, by decide⟩⟩
  rintro ⟨s, hK, -⟩
  have h : 3 ≤ s ⟨0, by decide⟩ ∧ s ⟨0, by decide⟩ + 1 ≤ 3 := hK ⟨0, by decide⟩
  omega

/-- Tasks on different processors may run at the same time. -/
example : TwoDedicatedProcessorReleaseDatesFeasible ([(1, [0], 0), (1, [1], 0)], 1) :=
  ⟨fun _ => 0, by decide, by decide⟩

/-- Malformed: processor `2` is not one of the two processors. The feasibility predicate alone
accepts the instance, so `WellFormed` is what rejects it. -/
example : TwoDedicatedProcessorReleaseDatesFeasible ([(1, [2], 0)], 1) ∧
    ¬ WellFormed (([(1, [2], 0)], 1) : TwoDedicatedProcessorReleaseDatesInstance) ∧
    twoDedicatedProcessorReleaseDatesDec
      (bitEncode (([(1, [2], 0)], 1) : TwoDedicatedProcessorReleaseDatesInstance)) = false := by
  have hw : ¬ WellFormed (([(1, [2], 0)], 1) : TwoDedicatedProcessorReleaseDatesInstance) := by
    unfold WellFormed; decide
  refine ⟨⟨fun _ => 0, by decide, by decide⟩, hw, ?_⟩
  simp [twoDedicatedProcessorReleaseDatesDec, bitDecode_bitEncode, hw]

/-- Malformed: a task of length `0`, a task with no processor, and a repeated processor. -/
example : ¬ WellFormed (([(0, [0], 0)], 1) : TwoDedicatedProcessorReleaseDatesInstance) ∧
    ¬ WellFormed (([(1, [], 0)], 1) : TwoDedicatedProcessorReleaseDatesInstance) ∧
    ¬ WellFormed (([(1, [1, 1], 0)], 1) : TwoDedicatedProcessorReleaseDatesInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : twoDedicatedProcessorReleaseDatesDec [true] = false := by
  have h : bitDecode (α := TwoDedicatedProcessorReleaseDatesInstance) [true] = none := rfl
  simp [twoDedicatedProcessorReleaseDatesDec, h]

end MetaMathlibExt.Complexity.NPComplete.TwoDedicatedProcessorReleaseDates
