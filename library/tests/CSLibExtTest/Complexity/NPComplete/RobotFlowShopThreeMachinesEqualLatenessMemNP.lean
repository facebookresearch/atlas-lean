/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.RobotFlowShopThreeMachinesEqualLatenessMemNP

/-!
# ROBOT FLOW SHOP, EQUAL PROCESSING TIMES, MAXIMUM LATENESS NP membership tests

The tests decide:
* a feasible two-job yes-instance with processing time `2`, a zero transport time, and a negative
  lateness bound `0 - 1`;
* a well-formed infeasible one-job instance whose due date `4` cannot be met with processing time
  `1` and unit transports;
* a malformed instance with no jobs;
* a malformed instance with zero processing time;
* an undecodable bit string `[true]`.

The final test extracts the polynomial-time verifier from
`robotFlowShopThreeMachinesEqualLateness_mem_NP` and checks that it accepts some short certificate
for the feasible instance and rejects every short certificate for the infeasible instance, both
malformed instances and the undecodable bit string.
-/

namespace CSLibExtTest.Complexity.NPComplete.RobotFlowShopThreeMachinesEqualLatenessMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.RobotFlowShopThreeMachinesEqualLateness
open MetaMathlibExt.Complexity.NPComplete.RobotFlowShopThreeMachinesEqualReleaseMakespan
  (IsEqualRobotSchedule)

-- Two jobs with `p = 2`, transports `(0, 1)` and `(1, 0)`, due dates `9` and `11`, and bound `-1`:
-- job 0 runs on M1 `[0, 2)`, R1 `[2, 2)`, M2 `[2, 4)`, R2 `[4, 5)`, M3 `[5, 7)` (completion `7`,
-- lateness `-2 ≤ -1`); job 1 runs on M1 `[2, 4)`, R1 `[5, 6)`, M2 `[6, 8)`, R2 `[8, 8)`,
-- M3 `[8, 10)` (completion `10`, lateness `-1 ≤ -1`).
private abbrev twoJobsYes : RobotFlowShopThreeMachinesEqualLatenessInstance :=
  ([(0, 1, 9), (1, 0, 11)], 2, (0, 1))

private theorem twoJobsYes_accepted :
    robotFlowShopThreeMachinesEqualLatenessDec (bitEncode twoJobsYes) = true := by
  have hw : WellFormed twoJobsYes := by unfold WellFormed twoJobsYes; decide
  have hf : RobotFlowShopThreeMachinesEqualLatenessFeasible twoJobsYes :=
    ⟨fun j => if j.val = 0 then 0 else 2,
     fun j => if j.val = 0 then 2 else 5,
     fun j => if j.val = 0 then 2 else 6,
     fun j => if j.val = 0 then 4 else 8,
     fun j => if j.val = 0 then 5 else 8,
     by unfold IsEqualRobotSchedule; decide,
     by decide⟩
  simp [robotFlowShopThreeMachinesEqualLatenessDec, bitDecode_bitEncode, hw, hf]

-- One job with `p = 1`, unit transports, due date `4`, and bound `0`: completion is at least `5`.
private abbrev oneJobNo : RobotFlowShopThreeMachinesEqualLatenessInstance :=
  ([(1, 1, 4)], 1, (0, 0))

private theorem oneJobNo_rejected :
    robotFlowShopThreeMachinesEqualLatenessDec (bitEncode oneJobNo) = false := by
  have hf : ¬ RobotFlowShopThreeMachinesEqualLatenessFeasible oneJobNo := by
    rintro ⟨a, b, c, e, f, ⟨h, -⟩, hl⟩
    have h0 : a 0 + 1 ≤ b 0 ∧ b 0 + 1 ≤ c 0 ∧ c 0 + 1 ≤ e 0 ∧ e 0 + 1 ≤ f 0 := h 0
    have h1 : f 0 + 1 + 0 ≤ 4 + 0 := hl 0
    omega
  simp [robotFlowShopThreeMachinesEqualLatenessDec, bitDecode_bitEncode, hf]

-- Malformed: no jobs.
private def emptyJobs : RobotFlowShopThreeMachinesEqualLatenessInstance :=
  ([], 1, (0, 0))

private theorem emptyJobs_rejected :
    robotFlowShopThreeMachinesEqualLatenessDec (bitEncode emptyJobs) = false := by
  have hw : ¬ WellFormed emptyJobs := by unfold WellFormed emptyJobs; decide
  simp [robotFlowShopThreeMachinesEqualLatenessDec, bitDecode_bitEncode, hw]

-- Malformed: zero processing time.
private def zeroProc : RobotFlowShopThreeMachinesEqualLatenessInstance :=
  ([(1, 1, 5)], 0, (0, 0))

private theorem zeroProc_rejected :
    robotFlowShopThreeMachinesEqualLatenessDec (bitEncode zeroProc) = false := by
  have hw : ¬ WellFormed zeroProc := by unfold WellFormed zeroProc; decide
  simp [robotFlowShopThreeMachinesEqualLatenessDec, bitDecode_bitEncode, hw]

-- Malformed encoding: a lone continuation bit cannot decode.
private theorem undecodable_rejected :
    robotFlowShopThreeMachinesEqualLatenessDec [true] = false := by
  have hd : bitDecode (α := RobotFlowShopThreeMachinesEqualLatenessInstance) [true] = none := rfl
  simp [robotFlowShopThreeMachinesEqualLatenessDec, hd]

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode twoJobsYes).length ∧
      R (bitEncode twoJobsYes, w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode oneJobNo).length →
      R (bitEncode oneJobNo, w) = false) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode emptyJobs).length →
      R (bitEncode emptyJobs, w) = false) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode zeroProc).length →
      R (bitEncode zeroProc, w) = false) ∧
    (∀ w : List Bool, w.length ≤ p.eval ([true] : List Bool).length →
      R ([true], w) = false) := by
  obtain ⟨p, R, hR, h⟩ := robotFlowShopThreeMachinesEqualLateness_mem_NP
  have reject : ∀ x : List Bool, robotFlowShopThreeMachinesEqualLatenessDec x = false →
      ∀ w : List Bool, w.length ≤ p.eval x.length → R (x, w) = false := by
    intro x hx w hw
    cases hr : R (x, w) with
    | false => rfl
    | true =>
      have ha := (h x).mpr ⟨w, hw, hr⟩
      rw [hx] at ha
      contradiction
  exact ⟨p, R, hR, (h _).mp twoJobsYes_accepted,
    reject _ oneJobNo_rejected,
    reject _ emptyJobs_rejected,
    reject _ zeroProc_rejected,
    reject _ undecodable_rejected⟩

end CSLibExtTest.Complexity.NPComplete.RobotFlowShopThreeMachinesEqualLatenessMemNP
