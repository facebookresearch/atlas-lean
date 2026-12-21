/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MultipurposeUnitOpenShopReleaseLateJobsDefs

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeUnitOpenShopReleaseLateJobs

open MultipurposeFlowShopPrecedenceMakespan (completionTime)
open MultipurposeFlowShopThreeJobs (Job Stage processingTime)
open MultipurposeOpenShopMakespan (MultipurposeOpenShopMakespanInstance)
open MultipurposeOpenShopPrecedenceMakespan (IsMPMOpenShopSchedule)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : MultipurposeUnitOpenShopReleaseLateJobsInstance) :
    multipurposeUnitOpenShopReleaseLateJobsDec (bitEncode i) = true ↔
      WellFormed i ∧ MultipurposeUnitOpenShopReleaseLateJobsFeasible i := by
  simp [multipurposeUnitOpenShopReleaseLateJobsDec, bitDecode_bitEncode]

/-- One unit job on one machine with release date and due date `rd`, and the bound `K` on the
number of late jobs. -/
private abbrev one (rd : ℕ × ℕ) (K : ℕ) : MultipurposeUnitOpenShopReleaseLateJobsInstance :=
  ((1, [[0]], [[1]], K), [rd])

/-- Every processing time of `one rd K` is `1`. -/
private theorem one_p (K : ℕ) : processingTime (1, [[0]], [[1]], K) = fun _ _ => 1 := by
  funext j s
  obtain ⟨j, hj⟩ := j
  obtain ⟨s, hs⟩ := s
  simp at hj hs
  subst hj hs
  rfl

/-- `one rd K` is well formed. -/
private theorem one_wellFormed (rd : ℕ × ℕ) (K : ℕ) : WellFormed (one rd K) := by
  refine ⟨?_, ?_, rfl⟩ <;>
    dsimp only [one, MultipurposeOpenShopMakespan.WellFormed,
      MultipurposeFlowShopPrecedenceMakespan.StagesWellFormed] <;> decide

/-- The single schedule `σ = 0` of one unit job on one machine. -/
private theorem sched :
    IsMPMOpenShopSchedule (n := 1) 1 [[0]] (fun _ _ => 1) (fun _ _ => 0) (fun _ _ => 0) := by
  unfold IsMPMOpenShopSchedule; decide

/-- Released at `0` and due at `1`, the job is on time. -/
private theorem one_feasible :
    MultipurposeUnitOpenShopReleaseLateJobsFeasible (one (0, 1) 0) :=
  ⟨fun _ _ => 0, fun _ _ => 0, by rw [one_p]; exact sched, by decide, by
    rw [one_p]; unfold completionTime; decide⟩

/-- Released at `1` and due at `1`, the job completes at `2` or later and is late, one late job
more than the bound `0`. -/
private theorem late_infeasible :
    ¬ MultipurposeUnitOpenShopReleaseLateJobsFeasible (one (1, 1) 0) := by
  rintro ⟨σ, a, -, hr, hK⟩
  rw [one_p] at hK
  have c0 : σ 0 0 + 1 ≤ completionTime (fun _ _ => 1) σ 0 :=
    Finset.le_sup (f := fun s => σ 0 s + 1) (Finset.mem_univ 0)
  have r0 : 1 ≤ σ 0 0 := hr 0 0
  change _ ≤ 0 at hK
  rw [Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hK
  exact hK (Finset.mem_univ 0) ((show 1 < σ 0 0 + 1 by omega).trans_le c0)

/-- The decision problem accepts the encoding of `one (0, 1) 0`. -/
example : multipurposeUnitOpenShopReleaseLateJobsDec (bitEncode (one (0, 1) 0)) = true := by
  simp [multipurposeUnitOpenShopReleaseLateJobsDec, bitDecode_bitEncode, one_wellFormed,
    one_feasible]

/-- It rejects the encoding of the well-formed instance `one (1, 1) 0`. -/
example : WellFormed (one (1, 1) 0) ∧
    multipurposeUnitOpenShopReleaseLateJobsDec (bitEncode (one (1, 1) 0)) = false :=
  ⟨one_wellFormed _ _, by
    simp [multipurposeUnitOpenShopReleaseLateJobsDec, bitDecode_bitEncode, late_infeasible]⟩

/-- With the bound `1` the late job is allowed. -/
example : MultipurposeUnitOpenShopReleaseLateJobsFeasible (one (1, 1) 1) :=
  ⟨fun _ _ => 1, fun _ _ => 0, by rw [one_p]; unfold IsMPMOpenShopSchedule; decide, by decide, by
    rw [one_p]; unfold completionTime; decide⟩

/-- Malformed: a processing time `2`. The feasibility predicate alone accepts the instance. -/
example : MultipurposeUnitOpenShopReleaseLateJobsFeasible ((1, [[0]], [[2]], 0), [(0, 2)]) ∧
    ¬ WellFormed (((1, [[0]], [[2]], 0), [(0, 2)]) :
      MultipurposeUnitOpenShopReleaseLateJobsInstance) := by
  refine ⟨⟨fun _ _ => 0, fun _ _ => 0, by unfold IsMPMOpenShopSchedule processingTime; decide,
    by decide, by unfold completionTime processingTime; decide⟩,
    fun h => absurd h.2.1 (by decide)⟩

/-- Malformed: no release and due dates. -/
example : ¬ WellFormed (((1, [[0]], [[1]], 0), []) :
    MultipurposeUnitOpenShopReleaseLateJobsInstance) := fun h => absurd h.2.2 (by decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : multipurposeUnitOpenShopReleaseLateJobsDec [true] = false := by
  have h : bitDecode (α := MultipurposeUnitOpenShopReleaseLateJobsInstance) [true] = none := rfl
  simp [multipurposeUnitOpenShopReleaseLateJobsDec, h]

end MetaMathlibExt.Complexity.NPComplete.MultipurposeUnitOpenShopReleaseLateJobs
