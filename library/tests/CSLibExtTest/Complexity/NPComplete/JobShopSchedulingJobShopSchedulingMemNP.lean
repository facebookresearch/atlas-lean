/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.JobShopSchedulingJobShopSchedulingMemNP

/-! # Tests for JOB-SHOP SCHEDULING membership in NP -/

namespace MetaMathlibExt.Complexity.NPComplete.JobShopScheduling

open BitstringEncoding

/-- Two processors and two jobs: job `0` runs `3` units on processor `1`, then `2` units on
processor `2`; job `1` runs `2` units on processor `2`, then `4` units on processor `1`. -/
private abbrev twoJobs (D : ℕ) : JobShopSchedulingInstance :=
  (2, [[(3, 1), (2, 2)], [(2, 2), (4, 1)]], D)

/-- Start times given job by job, in the order of each job's tasks. -/
private def startsOf (s : List (List ℕ)) (i : JobShopSchedulingInstance) (t : Task i) : ℕ :=
  (s.getD t.1 []).getD t.2 0

/-- An interleaved schedule meets the deadline `7`: processor `1` runs job `0`'s first task on
`[0, 3)` and job `1`'s second task on `[3, 7)`; processor `2` runs job `1`'s first task on
`[0, 2)` and job `0`'s second task on `[3, 5)`. -/
private theorem twoJobs_seven_feasible : JobShopSchedulingFeasible (twoJobs 7) :=
  ⟨startsOf [[0, 3], [0, 3]] (twoJobs 7), by decide, by decide, by decide, by decide⟩

/-- Each job alone fits in `6` units (job `0` needs `5`, job `1` needs `6`), but processor `1`
carries `3 + 4 = 7` units of work, so no schedule meets the deadline `6`. -/
private theorem twoJobs_six_infeasible : ¬ JobShopSchedulingFeasible (twoJobs 6) := by
  rintro ⟨σ, -, hp, hc, hd⟩
  have a := hc ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ rfl
  have b := hc ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ rfl
  have c := hd ⟨0, by decide⟩ ⟨1, by decide⟩ rfl
  have d := hd ⟨1, by decide⟩ ⟨1, by decide⟩ rfl
  have e := hp ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩ ⟨⟨1, by decide⟩, ⟨1, by decide⟩⟩ rfl
  have f := hp ⟨⟨1, by decide⟩, ⟨1, by decide⟩⟩ ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩ rfl
  change σ ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩ + 3 ≤ σ ⟨⟨0, by decide⟩, ⟨1, by decide⟩⟩ at a
  change σ ⟨⟨1, by decide⟩, ⟨0, by decide⟩⟩ + 2 ≤ σ ⟨⟨1, by decide⟩, ⟨1, by decide⟩⟩ at b
  change σ ⟨⟨0, by decide⟩, ⟨1, by decide⟩⟩ + 2 ≤ 6 at c
  change σ ⟨⟨1, by decide⟩, ⟨1, by decide⟩⟩ + 4 ≤ 6 at d
  change σ ⟨⟨1, by decide⟩, ⟨1, by decide⟩⟩ < σ ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩ →
    σ ⟨⟨1, by decide⟩, ⟨1, by decide⟩⟩ + 4 ≤ σ ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩ at e
  change σ ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩ < σ ⟨⟨1, by decide⟩, ⟨1, by decide⟩⟩ →
    σ ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩ + 3 ≤ σ ⟨⟨1, by decide⟩, ⟨1, by decide⟩⟩ at f
  omega

/-- The decision problem accepts the encoding of the feasible instance. -/
private theorem yes_dec : jobShopSchedulingDec (bitEncode (twoJobs 7)) = true := by
  have hw : WellFormed (twoJobs 7) := by unfold WellFormed; decide
  simp [jobShopSchedulingDec, hw, twoJobs_seven_feasible]

/-- It rejects the encoding of the well-formed instance whose deadline no schedule meets. -/
private theorem no_dec : jobShopSchedulingDec (bitEncode (twoJobs 6)) = false := by
  simp [jobShopSchedulingDec, twoJobs_six_infeasible]

/-- It rejects the encoding of a malformed instance even when a schedule exists: two
consecutive tasks of a job on one processor. -/
private theorem malformed_dec :
    jobShopSchedulingDec
      (bitEncode ((2, [[(1, 1), (1, 1)]], 5) : JobShopSchedulingInstance)) = false := by
  have hw : ¬ WellFormed (2, [[(1, 1), (1, 1)]], 5) := by unfold WellFormed; decide
  simp [jobShopSchedulingDec, hw]

/-- It rejects the empty bitstring, which decodes to no instance. -/
private theorem undecodable_dec : jobShopSchedulingDec [] = false := by
  have h : MetaMathlibExt.BitstringEncoding.bitDecode (α := JobShopSchedulingInstance) [] =
      none :=
    rfl
  simp [jobShopSchedulingDec, h]

private abbrev malformed : JobShopSchedulingInstance := (2, [[(1, 1), (1, 1)]], 5)

example :
    ∃ (p : Polynomial ℕ) (R : (List Bool × List Bool) → Bool),
      Cslib.Complexity.IsPolyTime R ∧
      (∃ w : List Bool, w.length ≤ p.eval (bitEncode (twoJobs 7)).length ∧
        R (bitEncode (twoJobs 7), w)) ∧
      (∀ w : List Bool, w.length ≤ p.eval (bitEncode (twoJobs 6)).length →
        R (bitEncode (twoJobs 6), w) = false) ∧
      (∀ w : List Bool, w.length ≤ p.eval (bitEncode malformed).length →
        R (bitEncode malformed, w) = false) ∧
      (∀ w : List Bool, w.length ≤ p.eval 0 → R ([], w) = false) := by
  obtain ⟨p, R, hp, hR⟩ := jobShopScheduling_mem_NP
  refine ⟨p, R, hp, (hR _).mp yes_dec, ?_, ?_, ?_⟩
  · intro w hw
    rw [Bool.eq_false_iff]
    intro h
    simpa only [no_dec, Bool.false_eq_true] using (hR _).mpr ⟨w, hw, h⟩
  · intro w hw
    rw [Bool.eq_false_iff]
    intro h
    simpa only [malformed, malformed_dec, Bool.false_eq_true] using (hR _).mpr ⟨w, hw, h⟩
  · intro w hw
    rw [Bool.eq_false_iff]
    intro h
    simpa only [undecodable_dec, Bool.false_eq_true] using (hR []).mpr ⟨w, hw, h⟩

end MetaMathlibExt.Complexity.NPComplete.JobShopScheduling
