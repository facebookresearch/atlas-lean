/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.TwoProcessorTaskSizeTotalCompletionMemNP
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# TWO-PROCESSOR TASKS, TOTAL COMPLETION TIME `P2|size_i|ΣC_i` NP membership tests

The tests decide a yes-instance (two unit tasks of size `1` side by side) and a no-instance (unit
tasks of sizes `2` and `1` with bound `2`), and they extract the verifier that NP membership
provides: it accepts a short certificate for the first and rejects every short certificate for the
second.
-/

namespace CSLibExtTest.Complexity.NPComplete.TwoProcessorTaskSizeTotalCompletionMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.TwoProcessorTaskSizeTotalCompletion

-- Two unit tasks of size `1` run side by side from time `0`, with total completion time `2`.
private abbrev sideBySide : TwoProcessorTaskSizeTotalCompletionInstance := ([(1, 1), (1, 1)], 2)

private theorem sideBySide_accepted :
    twoProcessorTaskSizeTotalCompletionDec (bitEncode sideBySide) = true := by
  have hw : WellFormed sideBySide := by unfold WellFormed; decide
  have hf : TwoProcessorTaskSizeTotalCompletionFeasible sideBySide := by
    refine ⟨fun _ => 0, fun t => ?_, by decide⟩
    by_cases ht : t < 1
    · interval_cases t; decide
    · rw [Finset.filter_false_of_mem fun j _ => by fin_cases j <;> simp <;> omega]
      simp
  simp [twoProcessorTaskSizeTotalCompletionDec, bitDecode_bitEncode, hw, hf]

-- A unit task of size `2` and a unit task of size `1` never overlap, so their completion times
-- add up to at least `1 + 2 = 3`.
private abbrev blocked : TwoProcessorTaskSizeTotalCompletionInstance := ([(1, 2), (1, 1)], 2)

private theorem blocked_rejected :
    twoProcessorTaskSizeTotalCompletionDec (bitEncode blocked) = false := by
  have hf : ¬ TwoProcessorTaskSizeTotalCompletionFeasible blocked := by
    rintro ⟨s, hfit, hsum⟩
    have hz : ∀ j, s j = 0 := by
      change ∑ j : Fin 2, (s j + 1) ≤ 2 at hsum
      rw [Fin.sum_univ_two] at hsum
      intro j
      fin_cases j <;> simp <;> omega
    have h0 := hfit 0
    simp only [hz] at h0
    revert h0
    decide
  simp [twoProcessorTaskSizeTotalCompletionDec, bitDecode_bitEncode, hf]

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode sideBySide).length ∧
      R (bitEncode sideBySide, w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode blocked).length →
      R (bitEncode blocked, w) = false) := by
  obtain ⟨p, R, hR, h⟩ := twoProcessorTaskSizeTotalCompletion_mem_NP
  refine ⟨p, R, hR, (h _).mp sideBySide_accepted, fun w hw => ?_⟩
  cases hr : R (bitEncode blocked, w) with
  | false => rfl
  | true =>
    have ha := (h _).mpr ⟨w, hw, hr⟩
    rw [blocked_rejected] at ha
    contradiction

end CSLibExtTest.Complexity.NPComplete.TwoProcessorTaskSizeTotalCompletionMemNP
