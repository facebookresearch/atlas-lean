/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopMakespanSatDecPolyManyOneRedMultiprocessorTaskOpenShopMakespan
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# Tests for the reduction from SAT to `OMPT||C_max`

The open shop that the reduction builds from the PARTITION instance `[1, 1]` (three processors,
one processor per stage, three jobs `(2, 2, 2)`, bound `6`) has a cyclic schedule. A second
instance has a stage that needs two processors, so its tasks conflict across stages. Rejection
tests cover a task longer than the bound, malformed instances, and decoding failure. The SAT
examples include a satisfiable and an unsatisfiable formula; the reduction
`satDec_polyManyOneRed_multiprocessorTaskOpenShopMakespan` sends the first to a yes-instance and
the second to a no-instance, and, composed with the Cook–Levin theorem, shows that
`OMPT||C_max` is NP-hard.
-/

open MetaMathlibExt MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete
open MultipurposeFlowShopPrecedenceMakespan (StagesWellFormed completionTime)
open MultipurposeFlowShopThreeJobs (MultipurposeFlowShopThreeJobsInstance processingTime)
open MultiprocessorTaskOpenShopPrecedenceMakespan (IsMPTOpenShopSchedule)
open MultiprocessorTaskOpenShopThreeMachines (MultiprocessorTaskOpenShopThreeMachinesFeasible)
open MultiprocessorTaskOpenShopMakespan (WellFormed multiprocessorTaskOpenShopMakespanDec)

-- Two intervals `[a, b)` and `[c, d)` are disjoint when one is empty or they are separated.
private theorem disjoint_Ico_iff (a b c d : ℕ) :
    Disjoint (Finset.Ico a b) (Finset.Ico c d) ↔ b ≤ a ∨ d ≤ c ∨ b ≤ c ∨ d ≤ a := by
  rw [Finset.disjoint_left]
  constructor
  · intro h
    by_contra hn
    push Not at hn
    by_cases hac : a ≤ c
    · exact h (a := c) (Finset.mem_Ico.mpr ⟨hac, by omega⟩) (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)
    · exact h (a := a) (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)
        (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
  · intro h x hx hy
    rw [Finset.mem_Ico] at hx hy
    omega

/-! ### The Gonzalez–Sahni open shop of the PARTITION instance `[1, 1]` -/

private def gadget : MultipurposeFlowShopThreeJobsInstance :=
  (3, [[0], [1], [2]], [[2, 2, 2], [2, 2, 2], [2, 2, 2]], 6)

private theorem cyclic_is_schedule : IsMPTOpenShopSchedule gadget.2.1 (processingTime gadget)
    (fun j s => 2 * ((s.val + j.val) % 3)) := by
  simp only [IsMPTOpenShopSchedule, disjoint_Ico_iff]
  decide

private theorem cyclic_completion (j : Fin 3) :
    completionTime (processingTime gadget) (fun j s => 2 * ((s.val + j.val) % 3)) j ≤
      gadget.2.2.2 := by
  revert j
  unfold completionTime
  decide

private theorem gadget_wellFormed : WellFormed gadget := by
  unfold WellFormed StagesWellFormed
  decide

example : multiprocessorTaskOpenShopMakespanDec (bitEncode gadget) = true := by
  classical
  have hf : MultiprocessorTaskOpenShopThreeMachinesFeasible gadget :=
    ⟨_, cyclic_is_schedule, cyclic_completion⟩
  simp [multiprocessorTaskOpenShopMakespanDec, gadget_wellFormed, hf]

/-! ### A stage that needs two processors -/

-- Stage `0` needs both processors, stage `1` only processor `1`.
private def shared : MultipurposeFlowShopThreeJobsInstance :=
  (2, [[0, 1], [1]], [[1, 2], [1, 0]], 4)

private theorem shared_is_schedule : IsMPTOpenShopSchedule shared.2.1 (processingTime shared)
    (fun j s => ([[0, 1], [3, 0]].getD j.val []).getD s.val 0) := by
  simp only [IsMPTOpenShopSchedule, disjoint_Ico_iff]
  decide

private theorem shared_completion (j : Fin 2) :
    completionTime (processingTime shared)
      (fun j s => ([[0, 1], [3, 0]].getD j.val []).getD s.val 0) j ≤ shared.2.2.2 := by
  revert j
  unfold completionTime
  decide

-- Starting the stage-`0` task of job `1` at time `1` clashes with job `0` on processor `1`.
example : ¬ IsMPTOpenShopSchedule shared.2.1 (processingTime shared)
    (fun j s => ([[0, 1], [1, 0]].getD j.val []).getD s.val 0) := by
  simp only [IsMPTOpenShopSchedule, disjoint_Ico_iff]
  decide

example : multiprocessorTaskOpenShopMakespanDec (bitEncode shared) = true := by
  classical
  have hw : WellFormed shared := by
    unfold WellFormed StagesWellFormed
    decide
  have hf : MultiprocessorTaskOpenShopThreeMachinesFeasible shared :=
    ⟨_, shared_is_schedule, shared_completion⟩
  simp [multiprocessorTaskOpenShopMakespanDec, hw, hf]

/-! ### Rejections -/

-- A task of length `4` does not fit below the bound `3`.
example : multiprocessorTaskOpenShopMakespanDec
    (bitEncode ((2, [[0, 1], [1]], [[4, 1]], 3) : MultipurposeFlowShopThreeJobsInstance)) =
      false := by
  classical
  have hf : ¬ MultiprocessorTaskOpenShopThreeMachinesFeasible
      ((2, [[0, 1], [1]], [[4, 1]], 3) : MultipurposeFlowShopThreeJobsInstance) := by
    rintro ⟨σ, -, hK⟩
    have h := hK ⟨0, by decide⟩
    unfold completionTime at h
    rw [Finset.sup_le_iff] at h
    have h0 := h ⟨0, by decide⟩ (Finset.mem_univ _)
    simp [processingTime] at h0
  simp [multiprocessorTaskOpenShopMakespanDec, hf]

-- No processors.
example : multiprocessorTaskOpenShopMakespanDec
    (bitEncode ((0, [[]], [[1]], 4) : MultipurposeFlowShopThreeJobsInstance)) = false := by
  classical
  have hw : ¬ WellFormed ((0, [[]], [[1]], 4) : MultipurposeFlowShopThreeJobsInstance) := by
    unfold WellFormed StagesWellFormed
    decide
  simp [multiprocessorTaskOpenShopMakespanDec, hw]

-- Two stages with the same processor set.
example : multiprocessorTaskOpenShopMakespanDec
    (bitEncode ((2, [[0, 1], [1, 0]], [[1, 1]], 4) : MultipurposeFlowShopThreeJobsInstance)) =
      false := by
  classical
  have hw : ¬ WellFormed
      ((2, [[0, 1], [1, 0]], [[1, 1]], 4) : MultipurposeFlowShopThreeJobsInstance) := by
    unfold WellFormed StagesWellFormed
    decide
  simp [multiprocessorTaskOpenShopMakespanDec, hw]

-- A processor index out of range.
example : multiprocessorTaskOpenShopMakespanDec
    (bitEncode ((2, [[2]], [[1]], 4) : MultipurposeFlowShopThreeJobsInstance)) = false := by
  classical
  have hw : ¬ WellFormed ((2, [[2]], [[1]], 4) : MultipurposeFlowShopThreeJobsInstance) := by
    unfold WellFormed StagesWellFormed
    decide
  simp [multiprocessorTaskOpenShopMakespanDec, hw]

-- A job with the wrong number of tasks.
example : multiprocessorTaskOpenShopMakespanDec
    (bitEncode ((2, [[0], [1]], [[1]], 4) : MultipurposeFlowShopThreeJobsInstance)) = false := by
  classical
  have hw : ¬ WellFormed ((2, [[0], [1]], [[1]], 4) : MultipurposeFlowShopThreeJobsInstance) := by
    unfold WellFormed StagesWellFormed
    decide
  simp [multiprocessorTaskOpenShopMakespanDec, hw]

example : multiprocessorTaskOpenShopMakespanDec [] = false := by
  rfl

/-! ### SAT instances -/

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

open MultiprocessorTaskOpenShopMakespan (satDec_polyManyOneRed_multiprocessorTaskOpenShopMakespan)

-- The reduction sends the satisfiable formula to a yes-instance and the unsatisfiable one to a
-- no-instance.
example : ∃ f : List Bool → List Bool, ComplexityTheory.IsPolyTime f ∧
    multiprocessorTaskOpenShopMakespanDec (f (Cslib.CookLevin.encodeCNF [[(0, true)]])) = true ∧
    multiprocessorTaskOpenShopMakespanDec
      (f (Cslib.CookLevin.encodeCNF [[(0, true)], [(0, false)]])) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_multiprocessorTaskOpenShopMakespan
  exact ⟨f, hf, by rw [← h, sat_yes], by rw [← h, sat_no]⟩

-- The reduction transfers the answer for every SAT input.
example : ∃ f : List Bool → List Bool, ComplexityTheory.IsPolyTime f ∧
    ∀ x, Cslib.CookLevin.satDec x = true ↔ multiprocessorTaskOpenShopMakespanDec (f x) = true := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_multiprocessorTaskOpenShopMakespan
  exact ⟨f, hf, fun x => by rw [h x]⟩

/-- **`OMPT||C_max` is NP-hard**, by composing the reduction with Cook–Levin. -/
theorem multiprocessorTaskOpenShopMakespan_npHard (L : ComplexityTheory.DecisionProblem)
    (hL : L ∈ ComplexityTheory.NP) :
    Cslib.Complexity.PolyManyOneRed L multiprocessorTaskOpenShopMakespanDec :=
  (Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2 L hL).trans
    satDec_polyManyOneRed_multiprocessorTaskOpenShopMakespan
