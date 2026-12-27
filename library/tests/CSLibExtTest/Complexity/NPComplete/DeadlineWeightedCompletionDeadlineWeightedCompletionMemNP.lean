/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.DeadlineWeightedCompletionDeadlineWeightedCompletionMemNP
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.DeadlineWeightedCompletion

open BitstringEncoding ComplexityTheory SequencingToMinimizeWeightedTardiness

private abbrev jobs : List (ℕ × ℕ × ℕ) := [(2, 3, 2), (1, 4, 3)]

private abbrev feasibleInstance : SequencingToMinimizeWeightedTardinessInstance := (jobs, 18)

private theorem accepts_feasible : deadlineWeightedCompletionDec (bitEncode feasibleInstance) =
    true := by
  simp only [deadlineWeightedCompletionDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by simp [WellFormed, feasibleInstance, jobs], ?_⟩
  let start : Task feasibleInstance → ℕ := fun t => if t.val = 0 then 0 else 2
  refine ⟨start, ⟨?_, ?_⟩, ?_, ?_⟩
  · change ∀ a b : Fin 2, start a = start b → a = b
    intro a b
    fin_cases a <;> fin_cases b <;> decide
  · change ∀ a b : Fin 2, start b < start a → start b + taskLength feasibleInstance b ≤ start a
    intro a b
    fin_cases a <;> fin_cases b <;> decide
  · change ∀ a : Fin 2, start a + taskLength feasibleInstance a ≤ deadline feasibleInstance a
    intro a
    fin_cases a <;> decide
  · change (∑ a : Fin 2, (start a + taskLength feasibleInstance a) * weight feasibleInstance a) ≤ 18
    rw [Fin.sum_univ_two]
    decide

private theorem rejects_budget :
    deadlineWeightedCompletionDec
      (bitEncode ((jobs, 17) : SequencingToMinimizeWeightedTardinessInstance)) = false := by
  suffices h : ¬ DeadlineWeightedCompletionFeasible (jobs, 17) by
    simp [deadlineWeightedCompletionDec, h]
  rintro ⟨s, ⟨hinj, hsep⟩, hd, hs⟩
  change Fin 2 → ℕ at s
  have hzero := hd 0
  change s 0 + 2 ≤ 2 at hzero
  have hne : s 0 ≠ s 1 := fun h => (by decide : (0 : Fin 2) ≠ 1) (hinj h)
  have hgap := hsep 1 0 (by omega : s 0 < s 1)
  change s 0 + 2 ≤ s 1 at hgap
  change (∑ a : Fin 2, (s a + taskLength (jobs, 17) a) * weight (jobs, 17) a) ≤ 17 at hs
  rw [Fin.sum_univ_two] at hs
  change (s 0 + 2) * 3 + (s 1 + 1) * 4 ≤ 17 at hs
  omega

private theorem rejects_deadline :
    deadlineWeightedCompletionDec
      (bitEncode (([(2, 3, 1), (1, 4, 3)], 18) :
        SequencingToMinimizeWeightedTardinessInstance)) = false := by
  suffices h : ¬ DeadlineWeightedCompletionFeasible ([(2, 3, 1), (1, 4, 3)], 18) by
    simp [deadlineWeightedCompletionDec, h]
  rintro ⟨s, _, hd, _⟩
  have h := hd 0
  change s 0 + 2 ≤ 1 at h
  omega

private theorem rejects_malformed :
    deadlineWeightedCompletionDec
      (bitEncode (([(0, 3, 2), (1, 4, 3)], 18) :
        SequencingToMinimizeWeightedTardinessInstance)) = false := by
  simp [deadlineWeightedCompletionDec, WellFormed]

private theorem rejects_unframed : deadlineWeightedCompletionDec [true] = false := rfl

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool), IsPolyTime R ∧
    (∃ w, w.length ≤ p.eval (bitEncode feasibleInstance).length ∧
      R (bitEncode feasibleInstance, w)) ∧
    (∀ w, w.length ≤ p.eval (bitEncode ((jobs, 17) :
      SequencingToMinimizeWeightedTardinessInstance)).length →
      R (bitEncode ((jobs, 17) : SequencingToMinimizeWeightedTardinessInstance), w) = false) ∧
    (∀ w, w.length ≤ p.eval (bitEncode (([(2, 3, 1), (1, 4, 3)], 18) :
      SequencingToMinimizeWeightedTardinessInstance)).length →
      R (bitEncode (([(2, 3, 1), (1, 4, 3)], 18) :
        SequencingToMinimizeWeightedTardinessInstance), w) = false) ∧
    (∀ w, w.length ≤ p.eval (bitEncode (([(0, 3, 2), (1, 4, 3)], 18) :
      SequencingToMinimizeWeightedTardinessInstance)).length →
      R (bitEncode (([(0, 3, 2), (1, 4, 3)], 18) :
        SequencingToMinimizeWeightedTardinessInstance), w) = false) ∧
    (∀ w, w.length ≤ p.eval 1 → R ([true], w) = false) := by
  obtain ⟨p, R, hpoly, h⟩ := deadlineWeightedCompletion_mem_NP
  have reject {x : List Bool} (hx : deadlineWeightedCompletionDec x = false)
      (w : List Bool) (hw : w.length ≤ p.eval x.length) : R (x, w) = false := by
    apply Bool.eq_false_iff.mpr
    intro he
    have ha := (h x).mpr ⟨w, hw, he⟩
    simp [hx] at ha
  exact ⟨p, R, hpoly, (h _).mp accepts_feasible, reject rejects_budget,
    reject rejects_deadline, reject rejects_malformed, reject rejects_unframed⟩

end MetaMathlibExt.Complexity.NPComplete.DeadlineWeightedCompletion
