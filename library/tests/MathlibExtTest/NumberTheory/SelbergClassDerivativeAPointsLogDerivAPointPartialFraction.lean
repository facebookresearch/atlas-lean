/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SelbergClassDerivativeAPointsLogDerivAPointPartialFraction

/-! # Tests for the Selberg class logarithmic derivative estimate -/

namespace MathlibExtTest.NumberTheory.SelbergClassDerivativeAPointsLogDerivAPointPartialFraction

open MetaMathlibExt

-- Specialize to the first derivative on a fixed vertical line inside the strip.
example (F : SelbergClassFunction) (a : ℂ) :
    ∃ T C : ℝ, ∀ t : ℝ, T ≤ t → deriv F.toFun (⟨3 / 2, t⟩ : ℂ) ≠ a →
      ‖deriv (deriv F.toFun) (⟨3 / 2, t⟩ : ℂ) / (deriv F.toFun (⟨3 / 2, t⟩ : ℂ) - a) -
        ∑ᶠ ρ ∈ {ρ : ℂ | |ρ.im - t| ≤ 1 ∧ deriv F.toFun ρ = a},
          (analyticOrderNatAt (fun z ↦ deriv F.toFun z - a) ρ : ℂ) /
            ((⟨3 / 2, t⟩ : ℂ) - ρ)‖ ≤ C * Real.log t := by
  obtain ⟨T, C, h⟩ := F.logDeriv_aPoint_partialFraction 1 (by decide) a 1 2
  refine ⟨T, C, fun t ht hne ↦ ?_⟩
  simpa only [iteratedDeriv_succ (n := 1), iteratedDeriv_one] using
    h ⟨3 / 2, t⟩ (by norm_num) (by norm_num) ht (by simpa [iteratedDeriv_one] using hne)

end MathlibExtTest.NumberTheory.SelbergClassDerivativeAPointsLogDerivAPointPartialFraction
