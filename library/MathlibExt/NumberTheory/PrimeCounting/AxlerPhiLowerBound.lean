/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# A lower bound for Axler's auxiliary function `Φ`

In his estimates for the $n$th prime, Axler uses, for real $x \ge 1$, the function
$\Phi(x) = e^x + x + \log\left(1 + \frac{x - 1}{e^x} + \frac{x - 2.1}{e^{2x}}\right)$.
The logarithm is nonnegative exactly when $(x - 1)e^x + x - 2.1 \ge 0$, which holds from
$x = 1.246$ on; the degree-six Taylor polynomial of the exponential bounds $e^{1.246}$ below.

## References

* C. Axler, *New estimates for the $n$th prime number*, arXiv:1706.03651v2 (2018), Section 6,
  the definition of $\Phi$ and Lemma 6.3.
-/

namespace MetaMathlibExt

@[expose] public section

/-- **A lower bound for Axler's function $\Phi$.** For real $x \ge 1$ let
$\Phi(x) = e^x + x + \log\left(1 + \frac{x - 1}{e^x} + \frac{x - 2.1}{e^{2x}}\right)$.
Then $\Phi(x) \ge e^x + x$ for every real $x \ge 1.246$.

Source: C. Axler, *New estimates for the $n$th prime number*, arXiv:1706.03651v2 (2018),
Section 6, the definition of $\Phi$ and Lemma 6.3, which states the bound for $x \ge 1.25$;
the threshold $1.246$ is derived here. -/
theorem axler_phi_ge_exp_add (x : ℝ) (hx : 1.246 ≤ x) :
    Real.exp x + x ≤
      Real.exp x + x + Real.log (1 + (x - 1) / Real.exp x + (x - 2.1) / Real.exp (2 * x)) := by
  have h1246 : (3.472 : ℝ) ≤ Real.exp 1.246 := by
    have h := Real.sum_le_exp_of_nonneg (x := (1.246 : ℝ)) (by norm_num) 7
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have hmono : Real.exp 1.246 ≤ Real.exp x := Real.exp_le_exp.mpr hx
  have hpos : 0 < Real.exp x := Real.exp_pos x
  have hnum : 0 ≤ (x - 1) * Real.exp x + (x - 2.1) := by nlinarith
  have htwo : Real.exp (2 * x) = Real.exp x * Real.exp x := by
    rw [two_mul, Real.exp_add]
  have hfrac : (x - 1) / Real.exp x + (x - 2.1) / Real.exp (2 * x) =
      ((x - 1) * Real.exp x + (x - 2.1)) / (Real.exp x * Real.exp x) := by
    rw [htwo]
    field_simp
  have hu : 0 ≤ (x - 1) / Real.exp x + (x - 2.1) / Real.exp (2 * x) := by
    rw [hfrac]
    exact div_nonneg hnum (mul_pos hpos hpos).le
  have hlog : 0 ≤ Real.log (1 + (x - 1) / Real.exp x + (x - 2.1) / Real.exp (2 * x)) := by
    apply Real.log_nonneg
    linarith
  linarith

end

end MetaMathlibExt
