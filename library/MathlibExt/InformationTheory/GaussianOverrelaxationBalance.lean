/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real

namespace InformationTheory

open MeasureTheory ProbabilityTheory Real
open scoped NNReal

/-- **A Gaussian overrelaxation step satisfies detailed balance.**
Take a real mean $m$, a variance $v>0$, and a real coefficient $a$ strictly between $-1$ and
$1$. Given the current coordinate $x$, draw the next from the normal law with mean
$m+a(x-m)$ and variance $v(1-a^2)$. Multiplying this transition density by the target
$N(m,v)$ density gives the same value after exchanging the two coordinates. Integrating in
the starting coordinate recovers the target density at every destination. In particular this
holds for negative $a$, the overrelaxation regime.

Source: D. J. C. MacKay, *Information Theory, Inference, and Learning Algorithms* (§30.2, (30.8)
and Exercise 30.1, p. 391), Cambridge University Press (2003) (not read; unverified).

Source: A. M. Y. Rios de Sousa, H. Takayasu and M. Takayasu, “Measuring Statistical
Asymmetries of Stochastic Processes: Study of the Autoregressive Process,” *Entropy* 20
(2018), 511, §3, (7)–(9), <https://www.mdpi.com/1099-4300/20/7/511>, states time reversibility
of stationary Gaussian autoregressions. Detailed balance here is its two-time, order-one case,
translated to mean $m$ and written pointwise for the Gaussian densities. The proof is derived
here. -/
public theorem gaussian_overrelaxation_balance (m a : ℝ) (v : ℝ≥0) (hv : 0 < v)
    (ha : -1 < a) (hb : a < 1) :
    let w := v * Real.toNNReal (1 - a ^ 2)
    let target := gaussianPDFReal m v
    let step := fun x => gaussianPDFReal (m + a * (x - m)) w
    (∀ x y, target x * step x y = target y * step y x) ∧
      ∀ y, (∫ x, target x * step x y) = target y := by
  intro w target step
  have h : 0 < 1-a^2 := by nlinarith [mul_pos (sub_pos.mpr hb) (show 0<a+1 by linarith)]
  have wp : 0 < w := mul_pos hv (Real.toNNReal_pos.mpr h)
  have wc : (w : ℝ) = v*(1-a^2) := by simp [w, Real.toNNReal_of_nonneg h.le]
  have balance x y : target x * step x y = target y * step y x := by
    dsimp only [target, step, gaussianPDFReal_def]
    rw [mul_mul_mul_comm, mul_mul_mul_comm (√(2*π*(v:ℝ)))⁻¹ (exp _) (√(2*π*(w:ℝ)))⁻¹ (exp _),
      ← exp_add, ← exp_add]; congr 2
    rw [wc]; have v0 : (v:ℝ) ≠ 0 := (show 0 < (v:ℝ) from hv).ne'
    field_simp [v0,h.ne']; ring
  refine ⟨balance,fun y => ?_⟩
  simp_rw [balance _ y,integral_const_mul]; rw [integral_gaussianPDFReal_eq_one _ wp.ne',mul_one]

end InformationTheory
