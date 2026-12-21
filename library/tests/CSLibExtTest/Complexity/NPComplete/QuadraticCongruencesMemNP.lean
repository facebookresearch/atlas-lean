/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.QuadraticCongruencesMemNP
import Mathlib.Tactic.IntervalCases

/-!
# Tests for the QUADRATIC CONGRUENCES verifier

The payload `[false]` decodes to `2`. Modulo `7`, the least positive root of `2` is `3`.
Use the same verifier on both sides of the strict bound and on a truncated input.
-/

namespace CSLibExtTest.Complexity.NPComplete.QuadraticCongruencesMemNP

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.Complexity.NPComplete.QuadraticCongruences

private def instanceBits (c : ℕ) : List Bool :=
  delimit [false] ++ bitEncode ((7, c) : ℕ × ℕ)

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    Cslib.Complexity.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (instanceBits 4).length ∧ R (instanceBits 4, w)) ∧
    ∀ s ∈ [instanceBits 3, [true]], ¬∃ w : List Bool, w.length ≤ p.eval s.length ∧ R (s, w) := by
  obtain ⟨p, R, hR, h⟩ := quadraticCongruences_mem_NP
  refine ⟨p, R, hR, (h _).mp ?_, fun s hs => mt (h s).mpr ?_⟩
  · have hd : bitDecode (α := QuadraticCongruencesInstance) (instanceBits 4) = some (2, 7, 4) :=
      by decide
    simp only [quadraticCongruencesDec, hd, decide_eq_true_eq]
    exact ⟨by unfold WellFormed; decide, 3, by decide, by decide, by decide⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · have hd : bitDecode (α := QuadraticCongruencesInstance) (instanceBits 3) = some (2, 7, 3) :=
        by decide
      simp only [quadraticCongruencesDec, hd, decide_eq_true_eq]
      rintro ⟨-, x, hx, hxc, hm⟩
      dsimp only at hxc hm
      interval_cases x <;> exact absurd hm (by decide)
    · have hd : bitDecode (α := QuadraticCongruencesInstance) [true] = none := rfl
      simp [quadraticCongruencesDec, hd]

end CSLibExtTest.Complexity.NPComplete.QuadraticCongruencesMemNP
