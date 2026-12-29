/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.LangevinMonteCarlo.WassersteinConvergence
public import MathlibExt.Probability.Distributions.GaussianDensity
public import MathlibExtTest.Probability.LangevinMonteCarlo

/-!
# Tests for the Wasserstein convergence of Langevin Monte Carlo

The hypotheses of `MathlibExt.Probability.LangevinMonteCarloWanted.wasserstein_lmc_le` hold
together (non-vacuity): for the standard Gaussian target on `ℝ²`, `f θ = ‖θ‖² / 2` with
`m = M = 1`, every step `0 < h ≤ 1` and the chain started at a point, the theorem gives
`W₂(ν K, 𝒩(0, I)) ≤ (1 - h)^K W₂(ν 0, 𝒩(0, I)) + 1.82 (2h)^{1/2}`. Its general form
`wasserstein_lmc_le'` applies to a chain started from any law; at `h = 1` its first term vanishes
from the first step on, even when the initial law is at infinite `W₂`-distance from the target.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open MathlibExt.Probability.LangevinMonteCarlo
open MathlibExt.MeasureTheory.OptimalTransport.Wasserstein
open MathlibExt.Probability.LangevinMonteCarloWanted
open MathlibExtTest.LangevinMonteCarlo

namespace MathlibExtTest.LangevinMonteCarloWassersteinConvergence

local notation "R2" => EuclideanSpace ℝ (Fin 2)

theorem differentiable_quadratic : Differentiable ℝ quadratic :=
  (differentiable_id.norm_sq ℝ).const_mul _

/-- Strong convexity of `‖θ‖² / 2` with `m = 1`, in the form of the theorem's hypothesis. -/
theorem quadratic_conv (θ θ' : R2) :
    1 / 2 * ‖θ - θ'‖ ^ 2 ≤
      quadratic θ - quadratic θ' - inner ℝ (gradient quadratic θ') (θ - θ') := by
  rw [quadratic_gradient]
  simp only [quadratic]
  rw [norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm]
  nlinarith [sq_nonneg ‖θ'‖]

/-- The gradient of `‖θ‖² / 2` is `1`-Lipschitz. -/
theorem quadratic_smooth (θ θ' : R2) :
    ‖gradient quadratic θ - gradient quadratic θ'‖ ≤ 1 * ‖θ - θ'‖ := by
  simp [quadratic_gradient]

/-- The standard Gaussian on `ℝ²` is the probability measure with density
`e^{-f} / ∫ e^{-f}` for `f θ = ‖θ‖² / 2`. -/
theorem stdGaussian_eq_withDensity_quadratic :
    stdGaussian R2 = volume.withDensity
      (fun θ => ENNReal.ofReal (Real.exp (-quadratic θ) / ∫ u, Real.exp (-quadratic u))) := by
  have hZ : ∫ u : R2, Real.exp (-quadratic u) = 2 * Real.pi := by
    have h := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := R2) (b := 1 / 2) (by norm_num)
    simp only [finrank_euclideanSpace, Fintype.card_fin] at h
    have e : (fun u : R2 => Real.exp (-quadratic u)) = fun u => Real.exp (-(1 / 2) * ‖u‖ ^ 2) := by
      funext u
      simp only [quadratic, neg_mul]
    rw [e, h]
    norm_num
    ring
  rw [MetaMathlibExt.stdGaussian_eq_withDensity, hZ]
  congr 1
  funext θ
  congr 1
  simp only [MetaMathlibExt.stdGaussianPDFReal, Fintype.card_fin, quadratic]
  rw [Real.sq_sqrt (by positivity), show -(1 / 2 * ‖θ‖ ^ 2) = -‖θ‖ ^ 2 / 2 by ring]
  ring

/-- The standard Gaussian on `ℝ²`, as a probability measure. -/
noncomputable def gaussian : ProbabilityMeasure R2 := ⟨stdGaussian R2, inferInstance⟩

/-- The Langevin Monte Carlo chain for `f θ = ‖θ‖² / 2`, started at `x`. -/
noncomputable def chain (h : ℝ) (x : R2) : ℕ → ProbabilityMeasure R2
  | 0 => ⟨Measure.dirac x, inferInstance⟩
  | k + 1 => ⟨lmcStep quadratic h (chain h x k), inferInstance⟩

/-- The source's statement applies to the chain started at a point, whose law has a finite second
moment: all its hypotheses hold together. -/
example (h : ℝ) (hh : 0 < h) (hh1 : h ≤ 1) (x : R2) (K : ℕ) :
    wasserstein 2 (chain h x K) gaussian ≤
      ENNReal.ofReal ((1 - 1 * h) ^ K) * wasserstein 2 (chain h x 0) gaussian +
        ENNReal.ofReal (182 / 100 * (1 / 1) * Real.sqrt (h * (2 : ℕ))) := by
  refine wasserstein_lmc_le (by norm_num) one_pos one_pos differentiable_quadratic quadratic_conv
    quadratic_smooth hh (by norm_num; exact hh1) gaussian stdGaussian_eq_withDensity_quadratic
    (chain h x) ?_ (fun k => rfl) K
  change ∫⁻ θ, ‖θ‖ₑ ^ 2 ∂(Measure.dirac x) < ⊤
  rw [lintegral_dirac]
  exact ENNReal.pow_lt_top eNorm_lt_top

/-- The general form, at the step `h = 1 = 1 / m`: from the first step on, the bound no longer
depends on the initial law, which may be at infinite `W₂`-distance from the target, since
`0 · ∞ = 0` in `[0, ∞]`. -/
example (ν : ℕ → ProbabilityMeasure R2)
    (hν : ∀ k, (ν (k + 1) : Measure R2) = lmcStep quadratic 1 (ν k)) (K : ℕ) :
    wasserstein 2 (ν (K + 1)) gaussian ≤ ENNReal.ofReal (182 / 100 * Real.sqrt 2) := by
  have h := wasserstein_lmc_le' (by norm_num) one_pos one_pos differentiable_quadratic
    quadratic_conv quadratic_smooth one_pos (by norm_num) gaussian
    stdGaussian_eq_withDensity_quadratic ν hν (K + 1)
  simpa using h

end MathlibExtTest.LangevinMonteCarloWassersteinConvergence
