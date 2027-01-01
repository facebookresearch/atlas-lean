/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.ThreeProcessorOpenShopSchedulingSatDecPolyManyOneRedThreeProcessorOpenShopScheduling
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the reduction from SAT to THREE-PROCESSOR OPEN-SHOP SCHEDULING

A cyclic schedule of two jobs with three positive tasks exercises all four schedule
conditions. Rejection tests cover an impossible deadline, malformed instances, and decoding
failure. The SAT examples include both satisfiable and unsatisfiable formulas; the reduction
`satDec_polyManyOneRed_threeProcessorOpenShopScheduling` then sends the first to a yes-instance
and the second to a no-instance, and, composed with the Cook–Levin theorem, shows that
THREE-PROCESSOR OPEN-SHOP SCHEDULING is NP-hard.
-/

open MetaMathlibExt MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete
open NoWaitFlowShopScheduling (IsOpenShopSchedule taskLength)
open OpenShopScheduling (OpenShopSchedulingInstance OpenShopSchedulingFeasible)
open ThreeProcessorOpenShopScheduling (WellFormed threeProcessorOpenShopSchedulingDec)

private def unitJobs : OpenShopSchedulingInstance := (3, [[1, 1, 1], [1, 1, 1]], 3)

private def cyclicSchedule (p : Fin 3) (j : Fin 2) : ℕ := (p.val + j.val) % 3

private theorem cyclic_is_schedule : IsOpenShopSchedule unitJobs cyclicSchedule := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p j k h
    fin_cases p <;> fin_cases j <;> fin_cases k <;>
      norm_num [cyclicSchedule] at h <;> norm_num [cyclicSchedule]
  · intro p j k h
    fin_cases p <;> fin_cases j <;> fin_cases k <;>
      norm_num [unitJobs, cyclicSchedule, taskLength] at h <;>
      norm_num [unitJobs, cyclicSchedule, taskLength]
  · intro j p q h
    fin_cases j <;> fin_cases p <;> fin_cases q <;>
      simp [Set.disjoint_left, Set.mem_Ico, unitJobs, cyclicSchedule, taskLength] at h ⊢ <;>
      omega
  · intro p j
    fin_cases p <;> fin_cases j <;>
      norm_num [unitJobs, cyclicSchedule, taskLength]

example : WellFormed unitJobs := by
  simp [WellFormed, NoWaitFlowShopScheduling.WellFormed, unitJobs]

example : threeProcessorOpenShopSchedulingDec (bitEncode unitJobs) = true := by
  classical
  have hw : WellFormed unitJobs := by
    simp [WellFormed, NoWaitFlowShopScheduling.WellFormed, unitJobs]
  have hf : OpenShopSchedulingFeasible unitJobs := ⟨cyclicSchedule, cyclic_is_schedule⟩
  simp [threeProcessorOpenShopSchedulingDec, hw, hf]

private def slackJobs : OpenShopSchedulingInstance :=
  (3, [[5, 5, 5], [10, 0, 0], [0, 10, 0], [0, 0, 5], [0, 0, 5]], 19)

private def slackSchedule (p : Fin 3) (j : Fin 5) : ℕ :=
  ([[0, 5, 17, 15, 16], [10, 17, 0, 15, 16], [5, 17, 18, 0, 10]].getD p.val []).getD j.val 0

private theorem slack_is_schedule : IsOpenShopSchedule slackJobs slackSchedule := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p j k h
    fin_cases p <;> fin_cases j <;> fin_cases k <;>
      norm_num [slackSchedule] at h <;> norm_num
  · intro p j k h
    fin_cases p <;> fin_cases j <;> fin_cases k <;>
      norm_num [slackJobs, slackSchedule, taskLength] at h <;>
      norm_num [slackJobs, slackSchedule, taskLength]
  · intro j p q h
    fin_cases j <;> fin_cases p <;> fin_cases q <;>
      simp [Set.disjoint_left, Set.mem_Ico, slackJobs, slackSchedule, taskLength] at h ⊢ <;>
      omega
  · intro p j
    fin_cases p <;> fin_cases j <;>
      norm_num [slackJobs, slackSchedule, taskLength]

example : threeProcessorOpenShopSchedulingDec (bitEncode slackJobs) = true := by
  classical
  have hw : WellFormed slackJobs := by
    simp [WellFormed, NoWaitFlowShopScheduling.WellFormed, slackJobs]
  have hf : OpenShopSchedulingFeasible slackJobs := ⟨slackSchedule, slack_is_schedule⟩
  simp [threeProcessorOpenShopSchedulingDec, hw, hf]

example : threeProcessorOpenShopSchedulingDec
    (bitEncode ((3, [[4, 1, 1]], 3) : OpenShopSchedulingInstance)) = false := by
  classical
  have hf : ¬ OpenShopSchedulingFeasible (3, [[4, 1, 1]], 3) := by
    rintro ⟨σ, hσ⟩
    have h := hσ.2.2.2 ⟨0, by decide⟩ ⟨0, by decide⟩
    norm_num [taskLength] at h
  simp [threeProcessorOpenShopSchedulingDec, hf]

example : threeProcessorOpenShopSchedulingDec
    (bitEncode ((2, [[1, 1], [1, 1]], 4) : OpenShopSchedulingInstance)) = false := by
  classical
  simp [threeProcessorOpenShopSchedulingDec, WellFormed]

example : threeProcessorOpenShopSchedulingDec
    (bitEncode ((3, [[1, 1]], 4) : OpenShopSchedulingInstance)) = false := by
  classical
  simp [threeProcessorOpenShopSchedulingDec, WellFormed,
    NoWaitFlowShopScheduling.WellFormed]

example : threeProcessorOpenShopSchedulingDec
    (bitEncode ((3, [[1, 1, 1]], 0) : OpenShopSchedulingInstance)) = false := by
  classical
  simp [threeProcessorOpenShopSchedulingDec, WellFormed,
    NoWaitFlowShopScheduling.WellFormed]

example : threeProcessorOpenShopSchedulingDec [] = false := by
  rfl

private theorem sat_yes :
    Cslib.CookLevin.satDec (Cslib.CookLevin.encodeCNF [[(0, true)]]) = true := by
  classical
  have hs : Cslib.CookLevin.CNFSat [[(0, true)]] := by
    refine ⟨fun _ => true, ?_⟩
    simp
  simp [Cslib.CookLevin.satDec, Cslib.CookLevin.SATLang, Cslib.CookLevin.IsSATEncoded,
    Cslib.CookLevin.encodeCNF_injective.eq_iff, hs]

private theorem sat_no : Cslib.CookLevin.satDec
    (Cslib.CookLevin.encodeCNF [[(0, true)], [(0, false)]]) = false := by
  classical
  have hs : ¬ Cslib.CookLevin.CNFSat [[(0, true)], [(0, false)]] := by
    rintro ⟨v, h⟩
    have ht := h [(0, true)] (by simp)
    have hf := h [(0, false)] (by simp)
    simp only [List.mem_singleton, Prod.mk.injEq] at ht hf
    obtain ⟨_, _, ⟨rfl, rfl⟩, ht⟩ := ht
    obtain ⟨_, _, ⟨rfl, rfl⟩, hf⟩ := hf
    rw [ht] at hf
    contradiction
  simp [Cslib.CookLevin.satDec, Cslib.CookLevin.SATLang, Cslib.CookLevin.IsSATEncoded,
    Cslib.CookLevin.encodeCNF_injective.eq_iff, hs]

/-! ### Using the reduction -/

open ThreeProcessorOpenShopScheduling (satDec_polyManyOneRed_threeProcessorOpenShopScheduling)

-- The reduction sends the satisfiable formula to a yes-instance and the unsatisfiable one to a
-- no-instance.
example : ∃ f : List Bool → List Bool, ComplexityTheory.IsPolyTime f ∧
    threeProcessorOpenShopSchedulingDec (f (Cslib.CookLevin.encodeCNF [[(0, true)]])) = true ∧
    threeProcessorOpenShopSchedulingDec
      (f (Cslib.CookLevin.encodeCNF [[(0, true)], [(0, false)]])) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_threeProcessorOpenShopScheduling
  exact ⟨f, hf, by rw [← h, sat_yes], by rw [← h, sat_no]⟩

-- The reduction transfers the answer for every SAT input.
example : ∃ f : List Bool → List Bool, ComplexityTheory.IsPolyTime f ∧
    ∀ x, Cslib.CookLevin.satDec x = true ↔ threeProcessorOpenShopSchedulingDec (f x) = true := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_threeProcessorOpenShopScheduling
  exact ⟨f, hf, fun x => by rw [h x]⟩

/-- **THREE-PROCESSOR OPEN-SHOP SCHEDULING is NP-hard**, by composing the reduction with
Cook–Levin. -/
theorem threeProcessorOpenShopScheduling_npHard (L : ComplexityTheory.DecisionProblem)
    (hL : L ∈ ComplexityTheory.NP) :
    Cslib.Complexity.PolyManyOneRed L threeProcessorOpenShopSchedulingDec :=
  (Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2 L hL).trans
    satDec_polyManyOneRed_threeProcessorOpenShopScheduling
