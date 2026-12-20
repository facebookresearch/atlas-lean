/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# A lower bound for the derivative of Axler's auxiliary function `Φ`

In his estimates for the $n$th prime, Axler uses, for real $x \ge 1$, the function
$\Phi(x) = e^x + x + \log\left(1 + \frac{x - 1}{e^x} + \frac{x - 2.1}{e^{2x}}\right)$.
Writing the argument of the logarithm as $N(x)/e^{2x}$ with
$N(x) = e^{2x} + (x - 1)e^x + x - 2.1 > 0$, the bound $\Phi'(x) \ge e^x + 3/4$ becomes
$e^{2x} - 3xe^x + 7e^x - 7x + 18.7 \ge 0$, which the quadratic lower bound for the exponential
gives.

## References

* C. Axler, *New estimates for the $n$th prime number*, arXiv:1706.03651v2 (2018), Section 6,
  the definition of $\Phi$ and Lemma 6.2.
-/

namespace MetaMathlibExt

@[expose] public section

/-- **A lower bound for the derivative of Axler's function $\Phi$.** For real $x \ge 1$ let
$\Phi(x) = e^x + x + \log\left(1 + \frac{x - 1}{e^x} + \frac{x - 2.1}{e^{2x}}\right)$.
Then $\Phi'(x) \ge e^x + \frac{3}{4}$ for every real $x \ge 1$. Here $\Phi'(x)$ is the derivative of
the same formula read on all of $\mathbb{R}$, taken to be $0$ where no derivative exists; the
bound therefore also shows that the derivative exists.

Source: C. Axler, *New estimates for the $n$th prime number*, arXiv:1706.03651v2 (2018),
Section 6, the definition of $\Phi$ and Lemma 6.2. -/
theorem axler_phi_deriv_ge (x : ℝ) (hx : 1 ≤ x) :
    Real.exp x + 3 / 4 ≤
      deriv (fun t : ℝ => Real.exp t + t +
        Real.log (1 + (t - 1) / Real.exp t + (t - 2.1) / Real.exp (2 * t))) x := by
  have hE0 : 0 < Real.exp x := Real.exp_pos x
  have hE1 : 1 + x + x ^ 2 / 2 ≤ Real.exp x := Real.quadratic_le_exp_of_nonneg (by linarith)
  have htwo : Real.exp (2 * x) = Real.exp x * Real.exp x := by
    rw [two_mul, Real.exp_add]
  have h1 : HasDerivAt (fun t : ℝ => (t - 1) / Real.exp t) ((2 - x) / Real.exp x) x := by
    have h := ((hasDerivAt_id x).sub_const 1).div (Real.hasDerivAt_exp x) hE0.ne'
    exact h.congr_deriv (by simp only [id]; field_simp; ring)
  have h2 : HasDerivAt (fun t : ℝ => (t - 2.1) / Real.exp (2 * t))
      ((5.2 - 2 * x) / Real.exp (2 * x)) x := by
    have hexp : HasDerivAt (fun t : ℝ => Real.exp (2 * t)) (Real.exp (2 * x) * 2) x := by
      have h := ((hasDerivAt_id x).const_mul 2).exp
      exact h.congr_deriv (by simp)
    have h := ((hasDerivAt_id x).sub_const 2.1).div hexp (Real.exp_pos _).ne'
    exact h.congr_deriv (by simp only [id]; field_simp; ring)
  have hg : HasDerivAt (fun t : ℝ => 1 + (t - 1) / Real.exp t + (t - 2.1) / Real.exp (2 * t))
      ((2 - x) / Real.exp x + (5.2 - 2 * x) / Real.exp (2 * x)) x := by
    exact (h1.const_add 1).add h2
  have hN : 0 < Real.exp x * Real.exp x + (x - 1) * Real.exp x + (x - 2.1) := by
    nlinarith
  have hgval : 1 + (x - 1) / Real.exp x + (x - 2.1) / Real.exp (2 * x) =
      (Real.exp x * Real.exp x + (x - 1) * Real.exp x + (x - 2.1)) /
        (Real.exp x * Real.exp x) := by
    rw [htwo]
    field_simp
  have hgpos : 0 < 1 + (x - 1) / Real.exp x + (x - 2.1) / Real.exp (2 * x) := by
    rw [hgval]
    positivity
  have hΦ := ((Real.hasDerivAt_exp x).add (hasDerivAt_id x)).add (hg.log hgpos.ne')
  have hderiv : deriv (fun t : ℝ => Real.exp t + t +
      Real.log (1 + (t - 1) / Real.exp t + (t - 2.1) / Real.exp (2 * t))) x =
      Real.exp x + 1 + ((2 - x) / Real.exp x + (5.2 - 2 * x) / Real.exp (2 * x)) /
        (1 + (x - 1) / Real.exp x + (x - 2.1) / Real.exp (2 * x)) :=
    hΦ.deriv
  have hratio : ((2 - x) / Real.exp x + (5.2 - 2 * x) / Real.exp (2 * x)) /
      (1 + (x - 1) / Real.exp x + (x - 2.1) / Real.exp (2 * x)) =
      ((2 - x) * Real.exp x + (5.2 - 2 * x)) /
        (Real.exp x * Real.exp x + (x - 1) * Real.exp x + (x - 2.1)) := by
    rw [htwo]
    field_simp
  rw [hderiv, hratio]
  have hkey : -(1 / 4 : ℝ) * (Real.exp x * Real.exp x + (x - 1) * Real.exp x + (x - 2.1)) ≤
      (2 - x) * Real.exp x + (5.2 - 2 * x) := by
    have hprod : Real.exp x * (x ^ 2 / 2 - 2 * x + 8) ≤
        Real.exp x * (Real.exp x + 7 - 3 * x) :=
      mul_le_mul_of_nonneg_left (by linarith) hE0.le
    nlinarith [sq_nonneg (x - 2)]
  have := (le_div_iff₀ hN).mpr hkey
  linarith

end

end MetaMathlibExt
