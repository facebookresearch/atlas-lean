/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.RobotFlowShopUnitWeightedLateJobsRobotFlowShopUnitWeightedLateJobsMemNP
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Tests for the robot flow shop NP membership theorem
-/

namespace MetaMathlibExt.Complexity.NPComplete.RobotFlowShopUnitWeightedLateJobs

open RobotFlowShopUnitWeightedTardiness BitstringEncoding

/-- Two jobs `(t, d, w) = (1, 3, 5)` and `(0, 0, 2)` with bound `k`. -/
private abbrev instanceWithBound (k : ℕ) : RobotFlowShopUnitWeightedTardinessInstance :=
  ([(1, 3, 5), (0, 0, 2)], k)

private def input (k : ℕ) : List Bool := bitEncode (instanceWithBound k)

/-- Machine start times: job `j` starts on `M₁` at `j` and on `M₂` at `2 + j`. -/
private def sched (m : Fin 2) (j : Job (instanceWithBound 2)) : ℕ := 2 * m.val + j.val

/-- Robot start times: job `j` is picked up at `1 + j`. -/
private def robot (j : Job (instanceWithBound 2)) : ℕ := 1 + j.val

private theorem accepts : robotFlowShopUnitWeightedLateJobsDec (input 2) = true := by
  classical
  simp only [input, robotFlowShopUnitWeightedLateJobsDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨trivial, sched, robot, ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
  · intro m
    refine ⟨?_, fun _ _ h => Nat.succ_le_of_lt h⟩
    intro j k h
    apply Fin.ext
    change 2 * m.val + j.val = 2 * m.val + k.val at h
    omega
  · decide
  · decide
  · decide
  · decide

private theorem rejects : robotFlowShopUnitWeightedLateJobsDec (input 1) = false := by
  simp only [input, robotFlowShopUnitWeightedLateJobsDec, bitDecode_bitEncode,
    decide_eq_false_iff_not]
  rintro ⟨_, σ, _, _, hcost⟩
  let j : Job (instanceWithBound 1) := ⟨1, by decide⟩
  have hd : dueDate (instanceWithBound 1) j = 0 := rfl
  have hj : j ∈ Finset.univ.filter (fun j => dueDate (instanceWithBound 1) j < σ 1 j + 1) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
  have h := Finset.single_le_sum (f := weight (instanceWithBound 1))
    (fun _ _ => Nat.zero_le _) hj
  have hw : weight (instanceWithBound 1) j = 2 := rfl
  have hk : (instanceWithBound 1).2 = 1 := rfl
  have hn := h.trans hcost
  omega

/-- Every verifier supplied by the theorem has a short certificate at the exact cost bound,
rejects every certificate below that bound, and rejects the malformed empty input. -/
example :
    ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
      Cslib.Complexity.IsPolyTime R ∧
      (∃ w : List Bool, w.length ≤ p.eval (input 2).length ∧ R (input 2, w)) ∧
      (∀ w : List Bool, w.length ≤ p.eval (input 1).length → R (input 1, w) = false) ∧
      (∀ w : List Bool, w.length ≤ p.eval 0 → R ([], w) = false) := by
  obtain ⟨p, R, hp, hR⟩ := robotFlowShopUnitWeightedLateJobs_mem_NP
  refine ⟨p, R, hp, (hR _).mp accepts, ?_, ?_⟩
  · intro w hw
    cases h : R (input 1, w) with
    | false => rfl
    | true =>
      have ha := (hR _).mpr ⟨w, hw, h⟩
      simp [rejects] at ha
  · intro w hw
    cases h : R ([], w) with
    | false => rfl
    | true =>
      have ha := (hR []).mpr ⟨w, hw, h⟩
      have hr : robotFlowShopUnitWeightedLateJobsDec [] = false := rfl
      simp [hr] at ha

end MetaMathlibExt.Complexity.NPComplete.RobotFlowShopUnitWeightedLateJobs
