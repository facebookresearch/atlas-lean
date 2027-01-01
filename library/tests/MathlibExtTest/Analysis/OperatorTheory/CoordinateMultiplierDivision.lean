/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.OperatorTheory.CoordinateMultiplierDivision

/-! # Tests for division by the shifted coordinate on complex `L²([0, 1])` -/

open MeasureTheory
open scoped unitInterval
open MathlibExt.Analysis.FunctionalAnalysis.LpMultiplicationOperator

-- The parameter need not be real: division by `x - i` is itself invertible.
example : ∃ S : Lp ℂ 2 (volume : Measure I) →L[ℂ] Lp ℂ 2 (volume : Measure I),
    S.IsInvertible ∧ ∀ g, ⇑(S g) =ᵐ[volume] fun x => g x / ((x : ℝ) - Complex.I) := by
  have hi : Complex.I ∉ Complex.ofReal '' I := by
    rintro ⟨x, -, hx⟩
    simpa using congrArg Complex.im hx
  obtain ⟨-, -, hinv, hdiv⟩ := lpMulCLM_unitInterval_bounded_division Complex.I hi
  exact ⟨_, hinv.inverse, hdiv⟩

-- At the real parameter `-1`, the denominator is `x + 1`.
example (g : Lp ℂ 2 (volume : Measure I)) :
    MemLp (fun x : I => g x / ((x : ℝ) + 1 : ℂ)) 2 volume := by
  have hz : (-1 : ℂ) ∉ Complex.ofReal '' I := by
    rintro ⟨x, hx, he⟩
    have hr : x = -1 := by simpa using congrArg Complex.re he
    exact (not_lt_of_ge hx.1) (hr ▸ neg_one_lt_zero)
  obtain ⟨-, -, -, hdiv⟩ := lpMulCLM_unitInterval_bounded_division (-1) hz
  simpa only [sub_neg_eq_add] using MemLp.ae_eq (hdiv g) (Lp.memLp _)
