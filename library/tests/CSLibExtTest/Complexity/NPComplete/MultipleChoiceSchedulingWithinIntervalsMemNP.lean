/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MultipleChoiceSchedulingWithinIntervalsMemNP
import Mathlib.Tactic.FinCases

/-!
# MULTIPLE CHOICE SCHEDULING WITHIN INTERVALS NP membership tests

The tests extract the polynomial bound and the polynomial-time verifier that NP membership
provides, and decide the boundary cases of the load check: tasks of length `0` on no processor,
which never run, and a task of length `1` on no processor, which runs at its start.
-/

namespace CSLibExtTest.Complexity.NPComplete.MultipleChoiceSchedulingWithinIntervalsMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.MultipleChoiceSchedulingWithinIntervals

-- NP membership gives a polynomial bound on certificates and a polynomial-time verifier.
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
      ∀ x, multipleChoiceSchedulingWithinIntervalsDec x = true ↔
        ∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x, w) = true :=
  multipleChoiceSchedulingWithinIntervals_mem_NP

-- Two tasks of length `0` never run, so no processor is needed.
example : multipleChoiceSchedulingWithinIntervalsDec
    (bitEncode ((0, 0, [[(0, 0)], [(3, 5)]]) : MultipleChoiceSchedulingWithinIntervalsInstance)) =
      true := by
  classical
  simp only [multipleChoiceSchedulingWithinIntervalsDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by unfold WellFormed; decide, fun t => 3 * t.1, fun u => by simp, fun t => ?_⟩
  fin_cases t
  · exact ⟨(0, 0), by simp, by simp, by simp⟩
  · exact ⟨(3, 5), by simp, by simp, by simp⟩

-- A task of length `1` runs at its start, so it needs a processor.
example : multipleChoiceSchedulingWithinIntervalsDec
    (bitEncode ((0, 1, [[(0, 1)]]) : MultipleChoiceSchedulingWithinIntervalsInstance)) = false := by
  classical
  simp only [multipleChoiceSchedulingWithinIntervalsDec, bitDecode_bitEncode,
    decide_eq_false_iff_not]
  rintro ⟨-, s, hm, -⟩
  exact absurd (hm (s ⟨0, by decide⟩)) (by simp)

end CSLibExtTest.Complexity.NPComplete.MultipleChoiceSchedulingWithinIntervalsMemNP
