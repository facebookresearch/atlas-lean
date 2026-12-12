/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.TwoProcessorTaskSizeMaxLatenessDefs

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorTaskSizeMaxLateness

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- A unit task of size `2` due at `1` and a unit task of size `s` due at `d`; bound `K`. -/
private abbrev twoTasks (s d : ℕ) (K : ℕ × ℕ) : TwoProcessorTaskSizeMaxLatenessInstance :=
  ([(1, 2, 1), (1, s, d)], K)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : TwoProcessorTaskSizeMaxLatenessInstance) :
    twoProcessorTaskSizeMaxLatenessDec (bitEncode i) = true ↔
      WellFormed i ∧ TwoProcessorTaskSizeMaxLatenessFeasible i := by
  simp [twoProcessorTaskSizeMaxLatenessDec, bitDecode_bitEncode]

/-- The size-`2` task runs on both processors at time `0`, the size-`1` task on processor `0`
at time `1`: no task is late. -/
private theorem twoTasks_feasible : TwoProcessorTaskSizeMaxLatenessFeasible (twoTasks 1 2 (0, 0)) :=
  ⟨fun j => j.1, fun j => if j.1 = 0 then Finset.univ else {0}, by decide, by decide, by decide⟩

/-- Two size-`2` tasks both due at `1` would both run at time `0` on both processors. -/
private theorem twoTasks_infeasible :
    ¬ TwoProcessorTaskSizeMaxLatenessFeasible (twoTasks 2 1 (0, 0)) := by
  rintro ⟨S, π, hc, hd, hl⟩
  have h0 : π ⟨0, by decide⟩ = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [hc ⟨0, by decide⟩, Fintype.card_fin]; rfl)
  have h1 : π ⟨1, by decide⟩ = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [hc ⟨1, by decide⟩, Fintype.card_fin]; rfl)
  have l0 := hl ⟨0, by decide⟩
  have l1 := hl ⟨1, by decide⟩
  change S _ + 1 + 0 ≤ 1 + 0 at l0
  change S _ + 1 + 0 ≤ 1 + 0 at l1
  have s0 : S ⟨0, by decide⟩ = 0 := by omega
  have s1 : S ⟨1, by decide⟩ = 0 := by omega
  have h := hd ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) (by rw [h0, h1]; decide)
  rw [s0, s1] at h
  exact absurd h (by decide)

/-- Two size-`1` tasks on different processors may run at the same time. -/
example : TwoProcessorTaskSizeMaxLatenessFeasible ([(1, 1, 1), (1, 1, 1)], (0, 0)) :=
  ⟨fun _ => 0, fun j => {j}, by decide, by decide, by decide⟩

/-- A negative bound `K = 0 - 1` asks every task to finish a time unit before its due date. -/
example : ¬ TwoProcessorTaskSizeMaxLatenessFeasible ([(1, 1, 1)], (0, 1)) := by
  rintro ⟨S, -, -, -, hl⟩
  have l := hl ⟨0, by decide⟩
  change S _ + 1 + 1 ≤ 1 + 0 at l
  omega

/-- The decision problem accepts the encoding of the feasible instance. -/
example : twoProcessorTaskSizeMaxLatenessDec (bitEncode (twoTasks 1 2 (0, 0))) = true := by
  have hw : WellFormed (twoTasks 1 2 (0, 0)) := by unfold WellFormed; decide
  simp [twoProcessorTaskSizeMaxLatenessDec, bitDecode_bitEncode, hw, twoTasks_feasible]

/-- It rejects the encoding of the well-formed instance with two size-`2` tasks. -/
example : WellFormed (twoTasks 2 1 (0, 0)) ∧
    twoProcessorTaskSizeMaxLatenessDec (bitEncode (twoTasks 2 1 (0, 0))) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [twoProcessorTaskSizeMaxLatenessDec, bitDecode_bitEncode, twoTasks_infeasible]

/-- Malformed but feasible: a task of size `0` uses no processor, and the decision problem
rejects it only through `WellFormed`. -/
example : TwoProcessorTaskSizeMaxLatenessFeasible ([(1, 0, 1)], (0, 0)) ∧
    twoProcessorTaskSizeMaxLatenessDec
      (bitEncode (([(1, 0, 1)], (0, 0)) : TwoProcessorTaskSizeMaxLatenessInstance)) = false := by
  have hw : ¬ WellFormed (([(1, 0, 1)], (0, 0)) : TwoProcessorTaskSizeMaxLatenessInstance) := by
    unfold WellFormed; decide
  refine ⟨⟨fun _ => 0, fun _ => ∅, by decide, by decide, by decide⟩, ?_⟩
  simp [twoProcessorTaskSizeMaxLatenessDec, bitDecode_bitEncode, hw]

/-- Malformed: no task (vacuously feasible), or a task of size `3`. -/
example : ¬ WellFormed (([], (0, 0)) : TwoProcessorTaskSizeMaxLatenessInstance) ∧
    TwoProcessorTaskSizeMaxLatenessFeasible ([], (0, 0)) ∧
    ¬ WellFormed (([(1, 3, 1)], (0, 0)) : TwoProcessorTaskSizeMaxLatenessInstance) := by
  refine ⟨by unfold WellFormed; decide, ⟨fun _ => 0, fun _ => ∅, by decide, by decide,
    by decide⟩, by unfold WellFormed; decide⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : twoProcessorTaskSizeMaxLatenessDec [true] = false := by
  have h : bitDecode (α := TwoProcessorTaskSizeMaxLatenessInstance) [true] = none := rfl
  simp [twoProcessorTaskSizeMaxLatenessDec, h]

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorTaskSizeMaxLateness
