/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Basic

/-!
# A pointwise bound for the sectorial remainder kernel

For a real number $\lambda$ and a complex number $z$ off the real axis,
$|\lambda / (\lambda - z)| \le |z| / |\operatorname{Im} z|$.

## Main results

* `MathlibExt.Analysis.Complex.norm_div_sub_le_norm_div_abs_im`: the bound.

## References

* [G. Teschl, *Mathematical Methods in Quantum Mechanics* (§3.4, p. 123)
  (not read; unverified)][teschl2014mathematical]
-/

@[expose] public section

namespace MathlibExt.Analysis.Complex

/-- **Pointwise bound for the sectorial remainder kernel.** Let $\lambda \in \mathbb{R}$ and
$z \in \mathbb{C}$ with $\operatorname{Im} z \ne 0$, where $\operatorname{Im}$ denotes the imaginary
part. Regard $\lambda$ as a complex number and write $|\cdot|$ for the complex modulus, which agrees
with the absolute value on real numbers. Then
$$\left|\frac{\lambda}{\lambda - z}\right| \le \frac{|z|}{|\operatorname{Im} z|}.$$

Source: [G. Teschl, *Mathematical Methods in Quantum Mechanics: With Applications to
Schrödinger Operators* (§3.4, p. 123, the unnumbered estimate in the proof of Corollary 3.21
for (3.100) (not read; unverified))][teschl2014mathematical]. -/
theorem norm_div_sub_le_norm_div_abs_im (lam : ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    ‖(lam : ℂ) / (lam - z)‖ ≤ ‖z‖ / |z.im| := by
  have him : ((lam : ℂ) - z).im = -z.im := by simp
  have hne : (lam : ℂ) - z ≠ 0 := fun h ↦ hz (by simpa [h] using him.symm)
  have hpos : 0 < ‖(lam : ℂ) - z‖ := norm_pos_iff.2 hne
  have h1 : ‖(lam : ℂ) - z‖ ^ 2 = (lam - z.re) ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im]
    ring
  have h2 : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have key : (|lam| * |z.im|) ^ 2 ≤ (‖z‖ * ‖(lam : ℂ) - z‖) ^ 2 := by
    rw [mul_pow, mul_pow, h1, h2, sq_abs, sq_abs]
    nlinarith [sq_nonneg (z.re * (lam - z.re) - z.im ^ 2)]
  have key' : |lam| * |z.im| ≤ ‖z‖ * ‖(lam : ℂ) - z‖ :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 key
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs,
    div_le_div_iff₀ hpos (abs_pos.2 hz)]
  linarith

end MathlibExt.Analysis.Complex
