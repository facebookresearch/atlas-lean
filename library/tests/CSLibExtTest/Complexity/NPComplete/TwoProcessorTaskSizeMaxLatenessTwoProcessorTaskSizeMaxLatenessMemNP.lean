/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.TwoProcessorTaskSizeMaxLatenessTwoProcessorTaskSizeMaxLatenessMemNP

import Mathlib.Tactic.FinCases

/-!
# Tests for two-processor task-size maximum lateness NP membership

The NP certificate characterization holds for every input bitstring.
-/

open MetaMathlibExt.Complexity.NPComplete.TwoProcessorTaskSizeMaxLateness
open MetaMathlibExt.BitstringEncoding

example : twoProcessorTaskSizeMaxLatenessDec ∈ Cslib.Complexity.NP :=
  twoProcessorTaskSizeMaxLateness_mem_NP

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    Cslib.Complexity.IsPolyTime R ∧
    ∀ x, twoProcessorTaskSizeMaxLatenessDec x ↔
      ∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x, w) :=
  twoProcessorTaskSizeMaxLateness_mem_NP

private abbrev sequential : TwoProcessorTaskSizeMaxLatenessInstance :=
  ([(2, 2, 3), (1, 1, 4)], (0, 0))

private theorem sequential_feasible : TwoProcessorTaskSizeMaxLatenessFeasible sequential := by
  refine ⟨(fun j => if j.val = 0 then 0 else 2),
    (fun j => if j.val = 0 then Finset.univ else {0}), ?_, ?_, ?_⟩
  · intro j
    fin_cases j <;> decide
  · intro j k
    fin_cases j <;> fin_cases k <;> decide
  · intro j
    fin_cases j <;> decide

private theorem sequential_wellFormed : WellFormed sequential := by
  unfold WellFormed
  decide

example : twoProcessorTaskSizeMaxLatenessDec (bitEncode sequential) = true := by
  classical
  simpa [twoProcessorTaskSizeMaxLatenessDec] using
    And.intro sequential_wellFormed sequential_feasible

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    Cslib.Complexity.IsPolyTime R ∧
    ∃ w, w.length ≤ p.eval (bitEncode sequential).length ∧ R (bitEncode sequential, w) := by
  obtain ⟨p, R, hR, h⟩ := twoProcessorTaskSizeMaxLateness_mem_NP
  refine ⟨p, R, hR, (h _).mp ?_⟩
  classical
  simpa [twoProcessorTaskSizeMaxLatenessDec] using
    And.intro sequential_wellFormed sequential_feasible

private abbrev parallel : TwoProcessorTaskSizeMaxLatenessInstance :=
  ([(3, 1, 2), (2, 1, 1)], (1, 0))

example : TwoProcessorTaskSizeMaxLatenessFeasible parallel := by
  refine ⟨(fun _ => 0), (fun j => {j}), ?_, ?_, ?_⟩
  · intro j
    fin_cases j <;> decide
  · intro j k
    fin_cases j <;> fin_cases k <;> decide
  · intro j
    fin_cases j <;> decide

private abbrev zeroDuration : TwoProcessorTaskSizeMaxLatenessInstance :=
  ([(0, 2, 1), (2, 2, 3)], (0, 1))

example : TwoProcessorTaskSizeMaxLatenessFeasible zeroDuration := by
  refine ⟨(fun _ => 0), (fun _ => Finset.univ), ?_, ?_, ?_⟩
  · intro j
    fin_cases j <;> decide
  · intro j k
    fin_cases j <;> fin_cases k <;> decide
  · intro j
    fin_cases j <;> decide

example : twoProcessorTaskSizeMaxLatenessDec
    (bitEncode (([(5, 2, 1), (1, 1, 2)], (0, 0)) :
      TwoProcessorTaskSizeMaxLatenessInstance)) = false := by
  classical
  simp only [twoProcessorTaskSizeMaxLatenessDec, bitDecode_bitEncode]
  rw [decide_eq_false_iff_not]
  rintro ⟨_, S, _, _, _, h⟩
  have h0 := h ⟨0, by decide⟩
  simp only [List.get_eq_getElem, List.getElem_cons_zero] at h0
  omega

example : twoProcessorTaskSizeMaxLatenessDec
    (bitEncode (([(2, 3, 4)], (0, 0)) : TwoProcessorTaskSizeMaxLatenessInstance)) = false := by
  classical
  simp [twoProcessorTaskSizeMaxLatenessDec, WellFormed]

example : twoProcessorTaskSizeMaxLatenessDec [] = false := by
  classical
  rfl
