/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.RobotFlowShopThreeMachinesWeightedTardinessSatDecPolyManyOneRedRobotFlowShopThreeMachinesWeightedTardiness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import Mathlib.Algebra.BigOperators.Fin

/-!
# Tests for SAT reducing to the robot flow shop with total weighted tardiness

The first examples restate the reduction
`satDec_polyManyOneRed_robotFlowShopThreeMachinesWeightedTardiness` and compose it with the
Cook–Levin theorem: every NP problem reduces to the robot flow shop.

The other examples check the definitions on small instances: a schedule with two
positive-length transports per job, the weighted cost boundary, rejection of an impossible due
date, a conflict on the shared robot, and an undecodable bit string. The last examples take the
instance the reduction writes for the PARTITION list `[1, 1]`: a separator job and two item
jobs. A split of the items around the separator stays within the bound; carrying both items
after the separator, as early as possible, goes over it.
-/

open MetaMathlibExt.Complexity.NPComplete.RobotFlowShopThreeMachinesWeightedTardiness
open MetaMathlibExt.BitstringEncoding

private def twoJobs : RobotFlowShopThreeMachinesWeightedTardinessInstance :=
  ([(2, 2, 8, 2), (2, 2, 13, 3)], 3)

private theorem twoJobs_schedule :
    IsRobotSchedule twoJobs (fun j => 7 * j.val) (fun j => 7 * j.val + 1)
      (fun j => 7 * j.val + 3) (fun j => 7 * j.val + 4)
      (fun j => 7 * j.val + 6) := by
  unfold IsRobotSchedule
  decide

example : RobotFlowShopThreeMachinesWeightedTardinessFeasible twoJobs := by
  refine ⟨fun j => 7 * j.val, fun j => 7 * j.val + 1, fun j => 7 * j.val + 3,
    fun j => 7 * j.val + 4, fun j => 7 * j.val + 6, twoJobs_schedule, ?_⟩
  decide

example : robotFlowShopThreeMachinesWeightedTardinessDec (bitEncode twoJobs) = true := by
  classical
  have h : RobotFlowShopThreeMachinesWeightedTardinessFeasible twoJobs := by
    refine ⟨fun j => 7 * j.val, fun j => 7 * j.val + 1, fun j => 7 * j.val + 3,
      fun j => 7 * j.val + 4, fun j => 7 * j.val + 6, twoJobs_schedule, ?_⟩
    decide
  simpa [robotFlowShopThreeMachinesWeightedTardinessDec] using h

example : ∑ j : Job twoJobs, (twoJobs.1.get j).2.2.2 *
    ((7 * j.val + 6) + 1 - (twoJobs.1.get j).2.2.1) = 3 := by
  decide

private theorem tight_singleton_infeasible :
    ¬ RobotFlowShopThreeMachinesWeightedTardinessFeasible ([(2, 3, 7, 4)], 3) := by
  rintro ⟨a, b, c, e, f, hs, hcost⟩
  have hord := hs.1 0
  have hcost' : 4 * (f 0 + 1 - 7) ≤ 3 := by
    simpa [Job, Fin.sum_univ_one] using hcost
  change a 0 + 1 ≤ b 0 ∧ b 0 + 2 ≤ c 0 ∧ c 0 + 1 ≤ e 0 ∧ e 0 + 3 ≤ f 0 at hord
  omega

example : robotFlowShopThreeMachinesWeightedTardinessDec
    (bitEncode (([(2, 3, 7, 4)], 3) : RobotFlowShopThreeMachinesWeightedTardinessInstance)) =
      false := by
  classical
  simp [robotFlowShopThreeMachinesWeightedTardinessDec, tight_singleton_infeasible]

example : ¬ IsRobotSchedule twoJobs (fun j => j.val) (fun j => j.val + 1)
    (fun j => j.val + 3) (fun j => j.val + 4) (fun j => j.val + 6) := by
  unfold IsRobotSchedule
  decide

example : robotFlowShopThreeMachinesWeightedTardinessDec [true] = false := by
  rfl

/-! ### The reduction -/

example : Cslib.Complexity.PolyManyOneRed
    Cslib.CookLevin.satDec robotFlowShopThreeMachinesWeightedTardinessDec :=
  satDec_polyManyOneRed_robotFlowShopThreeMachinesWeightedTardiness

/-- Every NP problem reduces to the robot flow shop, by Cook–Levin and the reduction. -/
example (L : MetaMathlibExt.ComplexityTheory.DecisionProblem)
    (hL : L ∈ MetaMathlibExt.ComplexityTheory.NP) :
    Cslib.Complexity.PolyManyOneRed L robotFlowShopThreeMachinesWeightedTardinessDec :=
  Cslib.Complexity.PolyManyOneRed.trans
    (Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2 L hL)
    satDec_polyManyOneRed_robotFlowShopThreeMachinesWeightedTardiness

/-! ### The gadget for the PARTITION list `[1, 1]`

The sum is `B = 2`, of bit length `ℓ = 2`, so `2^(2ℓ+5) = 512`. The separator is
`(512 - 3, 0, 2 + 512, 512 * 5)`, each item `1` becomes `(2, 0, 0, 2)`, and the bound is
`256 * 5`. -/

private def gadget : RobotFlowShopThreeMachinesWeightedTardinessInstance :=
  ([(509, 0, 514, 2560), (2, 0, 0, 2), (2, 0, 0, 2)], 1280)

example : gadget = ([(2 ^ (2 * 2 + 5) - 3, 0, 2 + 2 ^ (2 * 2 + 5), 2 ^ (2 * 2 + 5) * (2 * 2 + 1)),
    (2 * 1, 0, 0, 2 * 1), (2 * 1, 0, 0, 2 * 1)], 2 ^ (2 * 2 + 4) * (2 * 2 + 1)) := by
  decide

/-- Start times read off a list, one entry per job of the gadget. -/
private def times (l : List ℕ) (h : l.length = 3) (j : Job gadget) : ℕ := l.get (j.cast h.symm)

/-- Two intervals of time units are disjoint when one ends before the other starts, or one is
empty. -/
private theorem ico_disjoint {a b c d : ℕ} (h : b ≤ c ∨ d ≤ a ∨ b ≤ a ∨ d ≤ c) :
    Disjoint (Finset.Ico a b) (Finset.Ico c d) := by
  rw [Finset.disjoint_left]
  intro x hx hx'
  simp only [Finset.mem_Ico] at hx hx'
  omega

/-- One item before the separator and one after: the separator finishes at its due date `514`. -/
private theorem gadget_split_schedule :
    IsRobotSchedule gadget (times [1, 0, 2] rfl) (times [3, 1, 512] rfl)
      (times [512, 3, 514] rfl) (times [513, 4, 515] rfl) (times [513, 4, 515] rfl) := by
  unfold IsRobotSchedule
  refine ⟨by decide, by decide, by decide, by decide, fun j j' _ => ico_disjoint ?_,
    fun j j' _ => ico_disjoint ?_, fun j j' => ico_disjoint ?_⟩ <;> revert j j' <;> decide

example : RobotFlowShopThreeMachinesWeightedTardinessFeasible gadget :=
  ⟨_, _, _, _, _, gadget_split_schedule, by decide⟩

example : robotFlowShopThreeMachinesWeightedTardinessDec (bitEncode gadget) = true := by
  classical
  have h : RobotFlowShopThreeMachinesWeightedTardinessFeasible gadget :=
    ⟨_, _, _, _, _, gadget_split_schedule, by decide⟩
  simpa [robotFlowShopThreeMachinesWeightedTardinessDec] using h

/-- Both items after the separator, as early as possible: they finish at `514` and `516`. -/
private theorem gadget_late_schedule :
    IsRobotSchedule gadget (times [0, 1, 2] rfl) (times [1, 510, 512] rfl)
      (times [510, 512, 514] rfl) (times [511, 513, 515] rfl) (times [511, 513, 515] rfl) := by
  unfold IsRobotSchedule
  refine ⟨by decide, by decide, by decide, by decide, fun j j' _ => ico_disjoint ?_,
    fun j j' _ => ico_disjoint ?_, fun j j' => ico_disjoint ?_⟩ <;> revert j j' <;> decide

/-- That schedule costs `2 * 514 + 2 * 516 = 2060`, over the bound `1280`. -/
example : ¬ ∑ j : Job gadget, (gadget.1.get j).2.2.2 *
    (times [511, 513, 515] rfl j + 1 - (gadget.1.get j).2.2.1) ≤ gadget.2 := by
  decide
