/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesMakespanMultipurposeParallelTwoMachinesMakespanMemNP

/-!
# Tests for `PMPM2||C_max` membership in NP

A four-job schedule on two machines runs consecutive jobs on one machine, simultaneous jobs of
positive length on different machines, and a zero-length job inside another job's interval. The
membership theorem `multipurposeParallelTwoMachinesMakespan_mem_NP` yields a verifier that accepts a
short certificate for this yes-instance and rejects every short certificate for a no-instance whose
job exceeds the bound. Further examples check malformed instances and an undecodable input.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesMakespan

open MultiPurposeJobShopThreeJobs
  (MPMJobShopInstance MPMWellFormed Operation opLength IsMPMJobShopSchedule)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- Two machines, four one-operation jobs and bound `5`. -/
private abbrev exampleInstance : MPMJobShopInstance :=
  (2, [[(2, [1, 2])], [(3, [1])], [(0, [1, 2])], [(4, [2])]], 5)

/-- One job of length `6` with bound `5`. -/
private abbrev tooLong : MPMJobShopInstance := (2, [[(6, [1, 2])]], 5)

private theorem exampleWellFormed : WellFormed exampleInstance := by
  unfold WellFormed MPMWellFormed; decide

/-- Jobs `0` and `1` run back to back on machine `1`, job `2` has length `0` and sits inside
job `1`'s interval on machine `1`, and job `3` runs on machine `2` alongside job `0`. -/
private theorem exampleFeasible : MultipurposeParallelTwoMachinesMakespanFeasible exampleInstance :=
  ⟨fun t => if t.1.val = 3 then 2 else 1,
    fun t => if t.1.val = 1 then 2 else if t.1.val = 2 then 3 else 0, by
    unfold IsMPMJobShopSchedule MultiPurposeJobShopThreeJobs.eligible opLength; decide,
    by unfold opLength; decide⟩

private theorem exampleDec :
    multipurposeParallelTwoMachinesMakespanDec (bitEncode exampleInstance) = true := by
  simp [multipurposeParallelTwoMachinesMakespanDec, bitDecode_bitEncode, exampleWellFormed,
    exampleFeasible]

private theorem tooLongInfeasible : ¬MultipurposeParallelTwoMachinesMakespanFeasible tooLong := by
  rintro ⟨a, σ, _, h⟩
  have hk := h ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩
  change σ _ + 6 ≤ 5 at hk
  omega

private theorem tooLongDec :
    multipurposeParallelTwoMachinesMakespanDec (bitEncode tooLong) = false := by
  simp [multipurposeParallelTwoMachinesMakespanDec, bitDecode_bitEncode, tooLongInfeasible]

/-- The main theorem. -/
example : multipurposeParallelTwoMachinesMakespanDec ∈ Cslib.Complexity.NP :=
  multipurposeParallelTwoMachinesMakespan_mem_NP

/-- The NP verifier of the theorem accepts a short certificate for the feasible four-job
instance and rejects every short certificate for the instance whose job exceeds the bound. -/
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode exampleInstance).length ∧
      R (bitEncode exampleInstance, w) = true) ∧
    ∀ w : List Bool, w.length ≤ p.eval (bitEncode tooLong).length →
      R (bitEncode tooLong, w) = false := by
  obtain ⟨p, R, -, hspec⟩ := multipurposeParallelTwoMachinesMakespan_mem_NP
  refine ⟨p, R, (hspec _).mp exampleDec, fun w hw => ?_⟩
  cases hR : R (bitEncode tooLong, w)
  · rfl
  · have h := (hspec _).mpr ⟨w, hw, hR⟩
    rw [tooLongDec] at h
    exact absurd h Bool.false_ne_true

/-- An empty machine set is malformed. -/
example : multipurposeParallelTwoMachinesMakespanDec
    (bitEncode ((2, [[(2, [])]], 5) : MPMJobShopInstance)) = false := by
  have h : ¬WellFormed ((2, [[(2, [])]], 5) : MPMJobShopInstance) := by
    unfold WellFormed MPMWellFormed; decide
  simp [multipurposeParallelTwoMachinesMakespanDec, bitDecode_bitEncode, h]

/-- A machine outside `{1, 2}` is malformed. -/
example : multipurposeParallelTwoMachinesMakespanDec
    (bitEncode ((2, [[(2, [3])]], 5) : MPMJobShopInstance)) = false := by
  have h : ¬WellFormed ((2, [[(2, [3])]], 5) : MPMJobShopInstance) := by
    unfold WellFormed MPMWellFormed; decide
  simp [multipurposeParallelTwoMachinesMakespanDec, bitDecode_bitEncode, h]

/-- An instance with three machines is malformed, even if it is otherwise a feasible one-operation
instance. -/
example : multipurposeParallelTwoMachinesMakespanDec
    (bitEncode ((3, [[(2, [3])]], 5) : MPMJobShopInstance)) = false := by
  have h : ¬WellFormed ((3, [[(2, [3])]], 5) : MPMJobShopInstance) := by
    unfold WellFormed MPMWellFormed; decide
  simp [multipurposeParallelTwoMachinesMakespanDec, bitDecode_bitEncode, h]

/-- A job of two operations is malformed. -/
example : multipurposeParallelTwoMachinesMakespanDec
    (bitEncode ((2, [[(2, [1]), (3, [2])]], 5) : MPMJobShopInstance)) = false := by
  have h : ¬WellFormed ((2, [[(2, [1]), (3, [2])]], 5) : MPMJobShopInstance) := by
    unfold WellFormed MPMWellFormed; decide
  simp [multipurposeParallelTwoMachinesMakespanDec, bitDecode_bitEncode, h]

/-- A lone continuation bit is a truncated instance encoding. -/
example : multipurposeParallelTwoMachinesMakespanDec [true] = false := by
  have h : bitDecode (α := MPMJobShopInstance) [true] = none := rfl
  simp [multipurposeParallelTwoMachinesMakespanDec, h]

end MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesMakespan
