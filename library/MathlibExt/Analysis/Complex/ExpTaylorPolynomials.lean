/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Uniform convergence of the Taylor polynomials of the exponential

For a natural number `n` let `E n z = ∑ k ∈ Finset.range (n + 1), z ^ k / k!`, the `n`-th Taylor
polynomial of the complex exponential at the origin. The polynomials `E n` converge to the
complex exponential uniformly on every closed disc centred at the origin.

## Main results

- `tendstoUniformlyOn_sum_range_pow_div_factorial_cexp`.

## References

* G. Cain, *Complex Analysis*, online text, 1999, 2001,
  <https://cain.math.gatech.edu/winter99/complex.html>, Chapter 11, §11.2, p. 11.5.
-/

public section

set_option autoImplicit false

namespace MathlibExt.Analysis.Complex.ExpTaylorPolynomials

open Filter

/-- **Uniform convergence of the exponential Taylor polynomials.** For a natural number $n$ let
$E_n(z) = \sum_{k=0}^{n} z^k / k!$. For every real number $R$, the polynomials $E_n$ converge to
the complex exponential uniformly on the closed disc $\{z \in \mathbb C : |z| \le R\}$ as
$n \to \infty$.

Source: G. Cain, *Complex Analysis*, online text, 1999, 2001,
<https://cain.math.gatech.edu/winter99/complex.html>, Chapter 11, §11.2, the example after
Hurwitz's theorem, p. 11.5, which states the uniform convergence on every bounded set. -/
theorem tendstoUniformlyOn_sum_range_pow_div_factorial_cexp (R : ℝ) :
    TendstoUniformlyOn (fun n z => ∑ k ∈ Finset.range (n + 1), z ^ k / (k.factorial : ℂ))
      Complex.exp atTop (Metric.closedBall (0 : ℂ) R) := by
  let r : NNReal := ⟨max R 0 + 1, by positivity⟩
  have h := (NormedSpace.exp_hasFPowerSeriesOnBall (𝕂 := ℂ) (𝔸 := ℂ)).tendstoUniformlyOn
    (r' := r) ENNReal.coe_lt_top
  have hsub : Metric.closedBall (0 : ℂ) R ⊆ Metric.ball 0 r :=
    Metric.closedBall_subset_ball (show R < max R 0 + 1 by linarith [le_max_left R 0])
  have key (m : ℕ) (z : ℂ) : (NormedSpace.expSeries ℂ ℂ).partialSum m z =
      ∑ k ∈ Finset.range m, z ^ k / (k.factorial : ℂ) := by
    simp only [FormalMultilinearSeries.partialSum, NormedSpace.expSeries_apply_eq_div]
  intro u hu
  filter_upwards [(tendsto_add_atTop_nat 1).eventually ((h.mono hsub) u hu)] with n hn z hz
  have hz' := hn z hz
  simp only [key, zero_add, ← Complex.exp_eq_exp_ℂ] at hz'
  exact hz'

end MathlibExt.Analysis.Complex.ExpTaylorPolynomials
