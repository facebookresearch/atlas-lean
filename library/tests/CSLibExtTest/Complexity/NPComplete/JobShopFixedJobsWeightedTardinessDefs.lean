/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.JobShopFixedJobsWeightedTardinessDefs
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace MetaMathlibExt.Complexity.NPComplete.JobShopFixedJobsWeightedTardiness

open JobShopScheduling (JobShopSchedulingInstance Task taskLength taskProcessor)
open MultipurposeFlowShopPrecedenceMakespan (Prec PrecedenceWellFormed)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (k : ℕ) (i : JobShopFixedJobsWeightedTardinessInstance) :
    jobShopFixedJobsWeightedTardinessDec k (bitEncode i) = true ↔
      WellFormed k i ∧ JobShopFixedJobsWeightedTardinessFeasible i := by
  simp [jobShopFixedJobsWeightedTardinessDec, bitDecode_bitEncode]

/-- One job with one operation of length `2` on machine `1`, released at `r`, due at `d`, of
weight `1`, with bound `K`. -/
private abbrev one (r d K : ℕ) : JobShopFixedJobsWeightedTardinessInstance :=
  ((1, [[(2, 1)]], K), [(r, d, 1)], [])

/-- The one-job instance is well formed for one job. -/
private theorem one_wellFormed (r d K : ℕ) : WellFormed 1 (one r d K) :=
  ⟨rfl, by dsimp only; decide, by dsimp only; decide, by dsimp only; decide,
    by dsimp only; decide, rfl, by dsimp only; decide,
    { irrefl := fun a h => by simp [Prec] at h, trans := fun a b c h => by simp [Prec] at h }⟩

/-- Starting at `r` and completing at `r + 2` is a schedule of the one-job instance. -/
private theorem one_schedule (r d K : ℕ) :
    IsSchedule (one r d K) (fun _ => r) (fun _ => r + 2) := by
  refine ⟨fun t t' _ _ => ?_, fun t t' _ h => absurd h (lt_irrefl _), fun j l l' h => ?_,
    fun j l _ => by simp [releaseDate], fun j l _ => by simp [taskLength], fun a b h => by
      simp [Prec] at h⟩
  · obtain ⟨⟨j, hj⟩, ⟨l, hl⟩⟩ := t
    obtain ⟨⟨j', hj'⟩, ⟨l', hl'⟩⟩ := t'
    change j < 1 at hj; change j' < 1 at hj'
    obtain rfl : j = 0 := by omega
    obtain rfl : j' = 0 := by omega
    change l < 1 at hl; change l' < 1 at hl'
    obtain rfl : l = 0 := by omega
    obtain rfl : l' = 0 := by omega
    rfl
  · obtain ⟨j, hj⟩ := j
    change j < 1 at hj
    obtain rfl : j = 0 := by omega
    have := l'.2
    change (l' : ℕ) < 1 at this
    omega

/-- The job completes at its due date `2`: total weighted tardiness `0`, accepted with
`K = 0`. -/
example : jobShopFixedJobsWeightedTardinessDec 1 (bitEncode (one 0 2 0)) = true := by
  have hf : JobShopFixedJobsWeightedTardinessFeasible (one 0 2 0) :=
    ⟨_, _, one_schedule 0 2 0, by simp [weight, dueDate]⟩
  simp [jobShopFixedJobsWeightedTardinessDec, bitDecode_bitEncode, one_wellFormed, hf]

/-- Released at `0`, the job completes at `2` at the earliest, one unit after its due date
`1`. -/
private theorem one_tardy : ¬ JobShopFixedJobsWeightedTardinessFeasible (one 0 1 0) := by
  rintro ⟨σ, C, hS, hc⟩
  have hC := hS.2.2.2.2.1 ⟨0, by decide⟩ ⟨0, by decide⟩ rfl
  have hs := (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ (⟨0, by decide⟩ : Job (one 0 1 0)))).trans hc
  simp [weight, dueDate, taskLength] at hC hs
  omega

/-- The decision problem rejects the well-formed one-job instance due at `1` with `K = 0`. -/
example : WellFormed 1 (one 0 1 0) ∧
    jobShopFixedJobsWeightedTardinessDec 1 (bitEncode (one 0 1 0)) = false :=
  ⟨one_wellFormed 0 1 0,
    by simp [jobShopFixedJobsWeightedTardinessDec, bitDecode_bitEncode, one_tardy]⟩

/-- A release date delays the job: released at `3` and due at `2`, it is three units late. -/
example : JobShopFixedJobsWeightedTardinessFeasible (one 3 2 3) :=
  ⟨_, _, one_schedule 3 2 3, by simp [weight, dueDate]⟩

/-- The number of jobs is fixed: the one-job instance is malformed for `k = 2`. -/
example : ¬ WellFormed 2 (one 0 2 0) := fun h => absurd h.1 (by decide)

/-- A missing triple reads as `(0, 0, 0)`, weight `0`, so the job is never charged; one triple per
job is required. -/
example : JobShopFixedJobsWeightedTardinessFeasible ((1, [[(2, 1)]], 0), [], []) ∧
    ¬ WellFormed 1 (((1, [[(2, 1)]], 0), [], []) : JobShopFixedJobsWeightedTardinessInstance) := by
  refine ⟨⟨fun _ => 0, fun _ => 2, ?_, by simp [weight]⟩, fun h => absurd h.2.2.2.2.2.1 (by decide)⟩
  have := one_schedule 0 0 0
  exact ⟨this.1, this.2.1, this.2.2.1, fun j l _ => by simp [releaseDate], this.2.2.2.2.1,
    fun a b h => by simp [Prec] at h⟩

/-- Consecutive operations of a job on the same machine are malformed. -/
example : ¬ WellFormed 1
    (((1, [[(1, 1), (1, 1)]], 0), [(0, 9, 1)], []) : JobShopFixedJobsWeightedTardinessInstance) :=
  fun h => absurd h.2.2.2.2.1 (by decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example (k : ℕ) : jobShopFixedJobsWeightedTardinessDec k [true] = false := by
  have h : bitDecode (α := JobShopFixedJobsWeightedTardinessInstance) [true] = none := rfl
  simp [jobShopFixedJobsWeightedTardinessDec, h]

end MetaMathlibExt.Complexity.NPComplete.JobShopFixedJobsWeightedTardiness
