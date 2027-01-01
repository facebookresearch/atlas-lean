/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.CircularRegression
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import MathlibExt.Probability.Diffusion.LangevinFlux

/-!
# The von Mises density in circular regression has zero sinusoidal current

This specializes the zero-current criterion to the normalized circular-regression density.
-/

@[expose] public section

namespace Cslib.Crypto.CircularRegression

/-- At every angle `θ`, for real `α, μ` and nonzero noise `σ`, the current for the sinusoidal
drift `α sin(μ-θ)` vanishes for the von Mises density with location `μ` and parameter `2α/σ²`.
In the positive-attraction case (`α > 0`), `μ` is the circular mean direction. The algebraic
identity does not require positive attraction and does not concern the wrapped Gaussian model.

Sources: García-Portugués et al., arXiv:1804.00285v2, §2, equations (1) and (4); the analytic
identity extends the positive-`α` model to real `α`. -/
theorem vonMises_zeroFlux (α σ μ θ : ℝ) (hσ : σ ≠ 0) :
    α * Real.sin (μ - θ) * vonMisesDensity μ (2 * α / σ ^ 2) θ -
      σ ^ 2 / 2 * deriv (vonMisesDensity μ (2 * α / σ ^ 2)) θ = 0 := by
  have hd : Differentiable ℝ (vonMisesDensity μ (2 * α / σ ^ 2)) := by
    unfold vonMisesDensity
    simp only [div_eq_mul_inv]
    fun_prop
  apply ((MathlibExt.Probability.FokkerPlanck.vonMisesDrift_zeroFlux_iff _ hd α σ μ hσ).2 ?_) θ
  refine ⟨(2 * Real.pi * besselI0 (2 * α / σ ^ 2))⁻¹, fun y => ?_⟩
  rw [vonMisesDensity, div_eq_inv_mul]

end Cslib.Crypto.CircularRegression
