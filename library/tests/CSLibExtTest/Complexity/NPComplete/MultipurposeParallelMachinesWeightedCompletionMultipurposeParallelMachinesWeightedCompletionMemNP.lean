/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import
  CSLibExt.Complexity.NPComplete.MultipurposeParallelMachinesWeightedCompletionMultipurposeParallelMachinesWeightedCompletionMemNP
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Certificate tests for multipurpose parallel-machine weighted completion -/

open MetaMathlibExt BitstringEncoding ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete
open MultipurposeParallelMachinesWeightedCompletion
open MultipurposeParallelTwoMachinesWeightedCompletion
  (MultipurposeParallelTwoMachinesWeightedCompletionInstance
    MultipurposeParallelTwoMachinesWeightedCompletionFeasible weight)
open MultiPurposeJobShopThreeJobs (IsMPMJobShopSchedule opLength eligible MPMWellFormed)

private abbrev Inst := MultipurposeParallelTwoMachinesWeightedCompletionInstance

-- The first job has two eligible machines. A concurrent schedule has cost 8 + 3.
private def feasible : Inst := ((3, [[(2, [1, 3])], [(3, [2])]], 11), [4, 1])

private theorem feasible_wf : WellFormed feasible := by
  unfold WellFormed MultipurposeParallelMachinesMakespan.WellFormed MPMWellFormed feasible
  decide

private theorem feasible_schedule : MultipurposeParallelTwoMachinesWeightedCompletionFeasible
    feasible := by
  refine ⟨fun t => t.1.val + 1, fun _ => 0, ?_, ?_⟩
  · unfold IsMPMJobShopSchedule eligible opLength
    decide
  · unfold weight opLength
    decide

-- Lower the bound by one while leaving machine eligibility and processing times intact.
private def tight : Inst := ((3, [[(2, [1, 3])], [(3, [2])]], 10), [4, 1])

private theorem tight_infeasible : ¬ MultipurposeParallelTwoMachinesWeightedCompletionFeasible
    tight := by
  rintro ⟨_, σ, _, hs⟩
  have hl : (∑ t : MultiPurposeJobShopThreeJobs.Operation tight.1,
      weight tight t.1 * opLength tight.1 t) = 11 := by
    unfold weight opLength
    decide
  have hmono := Finset.sum_le_sum (s := Finset.univ)
    fun (t : MultiPurposeJobShopThreeJobs.Operation tight.1) _ =>
      Nat.mul_le_mul_left (weight tight t.1) (Nat.le_add_left (opLength tight.1 t) (σ t))
  change _ ≤ 10 at hs
  omega

-- The third input decodes but is missing a weight. The empty bit string cannot decode.
example : ∃ (p : Polynomial ℕ) (V : List Bool × List Bool → Bool),
    IsPolyTime V ∧
    (∃ w, w.length ≤ p.eval (bitEncode feasible).length ∧ V (bitEncode feasible, w) = true) ∧
    (∀ w, w.length ≤ p.eval 0 → V ([], w) = false) ∧
    (∀ w, w.length ≤ p.eval (bitEncode ((feasible.1, [4]) : Inst)).length →
      V (bitEncode ((feasible.1, [4]) : Inst), w) = false) ∧
    ∀ w, w.length ≤ p.eval (bitEncode tight).length → V (bitEncode tight, w) = false := by
  obtain ⟨p, V, hV, h⟩ := multipurposeParallelMachinesWeightedCompletion_mem_NP
  refine ⟨p, V, hV, (h _).mp ?_, ?_, ?_, ?_⟩
  · classical
    simp [multipurposeParallelMachinesWeightedCompletionDec, feasible_wf, feasible_schedule]
  · intro w hw
    apply Bool.eq_false_iff.mpr
    intro hv
    have hno := (h []).mpr ⟨w, hw, hv⟩
    simp [multipurposeParallelMachinesWeightedCompletionDec,
      show bitDecode (α := Inst) [] = none from rfl] at hno
  · intro w hw
    apply Bool.eq_false_iff.mpr
    intro hv
    have hno := (h _).mpr ⟨w, hw, hv⟩
    simp [multipurposeParallelMachinesWeightedCompletionDec, WellFormed, feasible] at hno
  · intro w hw
    apply Bool.eq_false_iff.mpr
    intro hv
    have hno := (h _).mpr ⟨w, hw, hv⟩
    simp [multipurposeParallelMachinesWeightedCompletionDec, tight_infeasible] at hno
