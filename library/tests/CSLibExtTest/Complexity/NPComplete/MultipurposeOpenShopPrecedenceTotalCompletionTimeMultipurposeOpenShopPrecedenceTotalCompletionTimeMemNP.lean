/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MultipurposeOpenShopPrecedenceTotalCompletionTimeMultipurposeOpenShopPrecedenceTotalCompletionTimeMemNP
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Tests for multipurpose open-shop total completion time

Two jobs visit two different eligible machines, with the first job preceding the second.
The four operations finish at times one through four, giving total completion time six.
-/

open MetaMathlibExt.Complexity.NPComplete
open MultipurposeFlowShopPrecedenceMakespan
open MultipurposeOpenShopPrecedenceMakespan
open MultipurposeOpenShopPrecedenceTotalCompletionTime
open MetaMathlibExt.BitstringEncoding

private def instanceWithBound (k : ℕ) : MultipurposeFlowShopPrecedenceMakespanInstance :=
  (2, [[0], [1]], [[1, 1], [1, 1]], [(0, 1)], k)

private def starts : Fin 2 → Fin 2 → ℕ := fun j s => 2 * j.val + s.val

private def machines : Fin 2 → Fin 2 → Fin 2 := fun _ s => s

private theorem instance_wellFormed (k : ℕ) : WellFormed (instanceWithBound k) := by
  change WellFormed (instanceWithBound 0)
  refine ⟨?_, by decide, by decide, ?_⟩
  · unfold StagesWellFormed
    decide
  · refine ⟨by decide, ?_⟩
    exact { irrefl := by unfold Prec; decide +revert, trans := by unfold Prec; decide +revert }

-- Checks machine eligibility, separation within jobs and machines, and precedence.
private theorem valid_schedule :
    IsMPMOpenShopPrecedenceSchedule 2 [[0], [1]] [(0, 1)] starts machines := by
  unfold IsMPMOpenShopPrecedenceSchedule IsMPMOpenShopSchedule Prec
  decide

private theorem total_completion : ∑ j, completionTime (fun _ _ => 1) starts j = 6 := by
  decide

example : IsMPMOpenShopPrecedenceSchedule 2 [[0], [1]] [(0, 1)] starts machines :=
  valid_schedule

example : ∑ j, completionTime (fun _ _ => 1) starts j = 6 := total_completion

example : MultipurposeOpenShopPrecedenceTotalCompletionTimeFeasible (instanceWithBound 6) := by
  exact ⟨starts, machines, valid_schedule, by
    change (∑ j : Fin 2, completionTime (fun _ _ => 1) starts j) ≤ 6
    rw [total_completion]⟩

example : multipurposeOpenShopPrecedenceTotalCompletionTimeDec
    (bitEncode (instanceWithBound 6)) = true := by
  classical
  simp only [multipurposeOpenShopPrecedenceTotalCompletionTimeDec, bitDecode_bitEncode,
    decide_eq_true_eq]
  exact ⟨instance_wellFormed 6, starts, machines, valid_schedule, by
    change (∑ j : Fin 2, completionTime (fun _ _ => 1) starts j) ≤ 6
    rw [total_completion]⟩

-- Two different operations of one job cannot occupy the same unit interval.
example : ¬IsMPMOpenShopSchedule 2 [[0], [1]] (fun _ _ => 1)
    (fun j _ => 2 * j.val) machines := by
  unfold IsMPMOpenShopSchedule
  decide

-- Different jobs cannot run on the same machine at the same time.
example : ¬IsMPMOpenShopSchedule 2 [[0], [1]] (fun _ _ => 1)
    (fun _ s => s.val) machines := by
  unfold IsMPMOpenShopSchedule
  decide

-- An operation on the second stage cannot choose the first machine.
example : ¬IsMPMOpenShopSchedule 2 [[0], [1]] (fun _ _ => 1) starts
    (fun _ _ => (0 : Fin 2)) := by
  unfold IsMPMOpenShopSchedule
  decide

-- Reversing the two jobs satisfies resource constraints but violates precedence.
example : IsMPMOpenShopSchedule 2 [[0], [1]] (fun _ _ => 1)
    (fun j s => 2 * (1 - j.val) + s.val) machines := by
  unfold IsMPMOpenShopSchedule
  decide

example : ¬IsMPMOpenShopPrecedenceSchedule 2 [[0], [1]] [(0, 1)]
    (fun j s => 2 * (1 - j.val) + s.val) machines := by
  unfold IsMPMOpenShopPrecedenceSchedule IsMPMOpenShopSchedule Prec
  decide

-- A nonempty instance cannot have zero total completion time.
example : ¬MultipurposeOpenShopPrecedenceTotalCompletionTimeFeasible (instanceWithBound 0) := by
  rintro ⟨σ, a, _, hb⟩
  have hs : σ (0 : Fin 2) (0 : Fin 2) + 1 ≤
      completionTime (fun _ _ => 1) σ (0 : Fin 2) :=
    Finset.le_sup (f := fun s => σ (0 : Fin 2) s + 1) (Finset.mem_univ (0 : Fin 2))
  have hj : completionTime (fun _ _ => 1) σ (0 : Fin 2) ≤
      ∑ j, completionTime (fun _ _ => 1) σ j :=
    Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ (0 : Fin 2))
  change ∑ j, completionTime (fun _ _ => 1) σ j ≤ 0 at hb
  omega

-- Failure to decode is a no-instance.
example : multipurposeOpenShopPrecedenceTotalCompletionTimeDec [] = false := by
  rfl

-- Decodable instances without stages are also no-instances.
example : multipurposeOpenShopPrecedenceTotalCompletionTimeDec
    (bitEncode ((2, [], [[1]], [], 6) : MultipurposeFlowShopPrecedenceMakespanInstance)) =
      false := by
  classical
  simp [multipurposeOpenShopPrecedenceTotalCompletionTimeDec, WellFormed, StagesWellFormed]

example : multipurposeOpenShopPrecedenceTotalCompletionTimeDec
    (bitEncode (instanceWithBound 0)) = false := by
  classical
  simp only [multipurposeOpenShopPrecedenceTotalCompletionTimeDec, bitDecode_bitEncode,
    decide_eq_false_iff_not]
  rintro ⟨_, σ, a, _, hb⟩
  have hs : σ (0 : Fin 2) (0 : Fin 2) + 1 ≤
      completionTime (fun _ _ => 1) σ (0 : Fin 2) :=
    Finset.le_sup (f := fun s => σ (0 : Fin 2) s + 1) (Finset.mem_univ (0 : Fin 2))
  have hj : completionTime (fun _ _ => 1) σ (0 : Fin 2) ≤
      ∑ j, completionTime (fun _ _ => 1) σ j :=
    Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ (0 : Fin 2))
  change ∑ j, completionTime (fun _ _ => 1) σ j ≤ 0 at hb
  omega

-- The main theorem: the decision problem belongs to NP.
example : multipurposeOpenShopPrecedenceTotalCompletionTimeDec ∈ Cslib.Complexity.NP :=
  multipurposeOpenShopPrecedenceTotalCompletionTime_mem_NP
