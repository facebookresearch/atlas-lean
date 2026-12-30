/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.GeneralizedAssignmentMemNP

/-!
# GENERALIZED ASSIGNMENT NP membership tests

The tests decide a yes-instance, a no-instance and the yes-instance with its cost bound written as
a noncanonical binary payload, and they extract the verifier that NP membership provides: it
accepts a certificate within the length bound on both encodings of the yes-instance and rejects
every certificate within the bound on the no-instance.

The instances `yes` and `no`, their comments and the proofs of `yes_feasible`, `yes_accepted` and
`no_rejected` are adapted from the examples of
`CSLibExtTest.Complexity.NPComplete.GeneralizedAssignmentDefs`. The test of a noncanonical payload
follows the one of `CSLibExtTest.Complexity.NPComplete.CutCoverCutCoverMemNP`, and the extraction
of the verifier follows the one of
`CSLibExtTest.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`.
-/

namespace CSLibExtTest.Complexity.NPComplete.GeneralizedAssignmentMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.GeneralizedAssignment

-- Two jobs and two machines of capacity `2`: job `0` on machine `0` and job `1` on machine `1`
-- uses two units of each machine and costs `1 + 1 = 2`.
private def yes : GeneralizedAssignmentInstance :=
  ([[2, 3], [3, 2]], [[1, 5], [5, 1]], [2, 2], 2)

private theorem yes_feasible : WellFormed yes ∧ GeneralizedAssignmentFeasible yes :=
  ⟨by unfold WellFormed yes; decide, [0, 1], rfl, by decide, by decide, by decide⟩

private theorem yes_accepted : generalizedAssignmentDec (bitEncode yes) = true := by
  simpa [generalizedAssignmentDec, bitDecode_bitEncode] using yes_feasible

-- The same instance with the cost bound `2` written as the noncanonical payload `[false]`, whose
-- missing most significant bit is read as one.
private def yesRaw : List Bool :=
  delimit (bitEncode ([[2, 3], [3, 2]] : List (List ℕ))) ++
    (delimit (bitEncode ([[1, 5], [5, 1]] : List (List ℕ))) ++
      (delimit (bitEncode ([2, 2] : List ℕ)) ++ [false]))

private theorem yesRaw_decode : bitDecode (α := GeneralizedAssignmentInstance) yesRaw = some yes :=
  rfl

private theorem yesRaw_accepted : generalizedAssignmentDec yesRaw = true := by
  simpa [generalizedAssignmentDec, yesRaw_decode] using yes_feasible

example : yesRaw ≠ bitEncode yes := by decide

-- With capacities `1`, no machine can take a job: every job needs at least two units anywhere.
private def no : GeneralizedAssignmentInstance :=
  ([[2, 3], [3, 2]], [[1, 5], [5, 1]], [1, 1], 10)

private theorem no_rejected : generalizedAssignmentDec (bitEncode no) = false := by
  rw [Bool.eq_false_iff, ne_eq, generalizedAssignmentDec, bitDecode_bitEncode]
  simp only [decide_eq_true_eq]
  rintro ⟨-, assign, -, hrange, hcap, -⟩
  have hm : assign.getD 0 0 < 2 := hrange 0 (by decide)
  have h := hcap (assign.getD 0 0) hm
  simp only [no, List.length_cons, List.length_nil, zero_add, Finset.sum_range_succ,
    Finset.sum_range_zero] at h
  generalize assign.getD 0 0 = m at hm h
  rcases m with _ | _ | m
  · simp at h; split at h <;> omega
  · simp at h; split at h <;> omega
  · omega

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode yes).length ∧ R (bitEncode yes, w) = true) ∧
    (∃ w : List Bool, w.length ≤ p.eval yesRaw.length ∧ R (yesRaw, w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode no).length →
      R (bitEncode no, w) = false) := by
  obtain ⟨p, R, hR, h⟩ := generalizedAssignment_mem_NP
  refine ⟨p, R, hR, (h _).mp yes_accepted, (h _).mp yesRaw_accepted, fun w hw => ?_⟩
  cases hr : R (bitEncode no, w) with
  | false => rfl
  | true =>
    have ha := (h _).mpr ⟨w, hw, hr⟩
    rw [no_rejected] at ha
    contradiction

end CSLibExtTest.Complexity.NPComplete.GeneralizedAssignmentMemNP
