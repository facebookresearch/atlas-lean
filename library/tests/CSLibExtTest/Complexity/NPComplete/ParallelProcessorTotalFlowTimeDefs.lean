/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ParallelProcessorTotalFlowTimeDefs
import Mathlib.Algebra.BigOperators.Fin

namespace MetaMathlibExt.Complexity.NPComplete.ParallelProcessorTotalFlowTime

open TotalCompletionTimeWithReleaseTimes (TotalCompletionTimeWithReleaseTimesInstance Task
  taskLength releaseTime)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts exactly the encodings of well-formed feasible instances. -/
example (i : ParallelProcessorTotalFlowTimeInstance) :
    parallelProcessorTotalFlowTimeDec (bitEncode i) = true ↔
      WellFormed i ∧ ParallelProcessorTotalFlowTimeFeasible i := by
  simp [parallelProcessorTotalFlowTimeDec, bitDecode_bitEncode]

/-- Unit tasks released at `1`, `m` processors, total-flow-time bound `K`. -/
private abbrev unit (n m K : ℕ) : ParallelProcessorTotalFlowTimeInstance :=
  (List.replicate n (1, 1), m, K)

/-- The tasks as an instance of the one-processor problem keep their lengths and release times. -/
example : tasks (unit 2 1 5) = ([(1, 1), (1, 1)], 5) := rfl

/-- Started at its release time `1`, one task has flow time `1`. -/
private theorem one_feasible : ParallelProcessorTotalFlowTimeFeasible (unit 1 1 1) :=
  ⟨fun _ => 1, fun _ => 0, by decide, by unfold releaseTime; decide,
    by unfold taskLength releaseTime; decide⟩

/-- Two processors run both tasks at `1`: total flow time `2`. -/
example : ParallelProcessorTotalFlowTimeFeasible (unit 2 2 2) :=
  ⟨fun _ => 1, fun t => ⟨t, t.isLt⟩, by unfold taskLength; decide,
    by unfold releaseTime; decide, by unfold taskLength releaseTime; decide⟩

/-- On one processor the second task waits, so the flow times are at least `1` and `2`. -/
private theorem two_serial : ¬ ParallelProcessorTotalFlowTimeFeasible (unit 2 1 2) := by
  rintro ⟨σ, p, hno, hr, hK⟩
  have := hno ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
    (Fin.ext (by have := (p ⟨0, by decide⟩).isLt; have := (p ⟨1, by decide⟩).isLt
                 change _ < 1 at *; omega))
  have r0 := hr ⟨0, by decide⟩
  have r1 := hr ⟨1, by decide⟩
  change σ _ + 1 ≤ σ _ ∨ σ _ + 1 ≤ σ _ at this
  change 1 ≤ σ _ at r0 r1
  change ∑ t : Fin 2, (σ t + 1 - 1) ≤ 2 at hK
  rw [Fin.sum_univ_two] at hK
  change σ ⟨0, by decide⟩ + 1 - 1 + (σ ⟨1, by decide⟩ + 1 - 1) ≤ 2 at hK
  omega

/-- The decision problem accepts the encoding of `unit 1 1 1`. -/
example : parallelProcessorTotalFlowTimeDec (bitEncode (unit 1 1 1)) = true := by
  have hw : WellFormed (unit 1 1 1) := by unfold WellFormed; decide
  simp [parallelProcessorTotalFlowTimeDec, bitDecode_bitEncode, hw, one_feasible]

/-- It rejects the encoding of the well-formed one-processor instance `unit 2 1 2`. -/
example : WellFormed (unit 2 1 2) ∧
    parallelProcessorTotalFlowTimeDec (bitEncode (unit 2 1 2)) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [parallelProcessorTotalFlowTimeDec, bitDecode_bitEncode, two_serial]

/-- Malformed: a release time `0`, though the task then has flow time `1`. -/
example : ParallelProcessorTotalFlowTimeFeasible ([(1, 0)], 1, 1) ∧
    ¬ WellFormed (([(1, 0)], 1, 1) : ParallelProcessorTotalFlowTimeInstance) :=
  ⟨⟨fun _ => 0, fun _ => 0, by decide, by unfold releaseTime; decide,
    by unfold taskLength releaseTime; decide⟩, by unfold WellFormed; decide⟩

/-- Malformed: no processors, or the bound `0`. -/
example : ¬ WellFormed (([(1, 1)], 0, 1) : ParallelProcessorTotalFlowTimeInstance) ∧
    ¬ WellFormed (([(1, 1)], 1, 0) : ParallelProcessorTotalFlowTimeInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : parallelProcessorTotalFlowTimeDec [true] = false := by
  have h : bitDecode (α := ParallelProcessorTotalFlowTimeInstance) [true] = none := rfl
  simp [parallelProcessorTotalFlowTimeDec, h]

end MetaMathlibExt.Complexity.NPComplete.ParallelProcessorTotalFlowTime
