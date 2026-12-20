/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Nonnegative Taylor coefficients place a modulus maximum at one

If $f$ is holomorphic on an open neighbourhood of the closed unit disc and every derivative
$f^{(n)}(0)$ is a nonnegative real number, then $|f(z)| \le f(1)$ on the closed unit disc.

## Main results

* `MathlibExt.Analysis.Complex.norm_le_re_one_of_iteratedDeriv_nonneg`: the bound.

## Implementation notes

The derivative $f^{(n)}(0)$ is `iteratedDeriv n f 0`. The proof takes a disc $|z| < R$ with
$R > 1$ inside the open neighbourhood $U$, on which $f$ is the sum of its Taylor series at $0$
(`Complex.hasSum_taylorSeries_on_ball`), and bounds that series termwise by its value at $1$
(`HasSum.norm_le_of_bounded`).

## References

* [J. Lebl, *Guide to Cultivating Complex Analysis: Working the Complex Field* (§8.2.1,
  Lemma 8.2.2, p. 200) (not read; unverified)][lebl2026gcca]
-/

@[expose] public section

open Metric Nat

namespace MathlibExt.Analysis.Complex

/-- **Nonnegative Taylor coefficients place a modulus maximum at one.** Let $f$ be holomorphic
on an open neighbourhood $U$ of the closed unit disc $\{z \in \mathbb{C} : |z| \le 1\}$. Suppose
for every integer $n \ge 0$ the number $f^{(n)}(0)$ is real and nonnegative; at $n = 0$ this means
$f(0) \ge 0$. Then $f(1)$ is real and
$$|f(z)| \le f(1) \qquad (|z| \le 1).$$
Thus $1$ is a point where the maximum modulus is attained. Here a complex number is real and
nonnegative when its imaginary part is zero and its real part is nonnegative.

Source: [J. Lebl, *Guide to Cultivating Complex Analysis: Working the Complex Field* (§8.2.1,
Lemma 8.2.2, p. 200) (not read; unverified)][lebl2026gcca]. -/
theorem norm_le_re_one_of_iteratedDeriv_nonneg {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hUd : closedBall (0 : ℂ) 1 ⊆ U) (hf : DifferentiableOn ℂ f U)
    (hpos : ∀ n : ℕ, (iteratedDeriv n f 0).im = 0 ∧ 0 ≤ (iteratedDeriv n f 0).re) :
    (f 1).im = 0 ∧ ∀ z : ℂ, ‖z‖ ≤ 1 → ‖f z‖ ≤ (f 1).re := by
  obtain ⟨δ, hδ, hsub⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_cthickening_subset_open hU hUd
  rw [cthickening_closedBall hδ.le zero_le_one] at hsub
  have hball : DifferentiableOn ℂ f (ball (0 : ℂ) (δ + 1)) :=
    hf.mono (ball_subset_closedBall.trans hsub)
  have hmem : ∀ z : ℂ, ‖z‖ ≤ 1 → z ∈ ball (0 : ℂ) (δ + 1) := fun z hz ↦ by
    rw [mem_ball, dist_zero_right]
    linarith
  set a : ℕ → ℝ := fun n ↦ (iteratedDeriv n f 0).re with ha
  have hcoef : ∀ n, iteratedDeriv n f 0 = (a n : ℂ) := fun n ↦
    Complex.ext (by simp [a]) (by simp [(hpos n).1])
  have hsum : ∀ z : ℂ, ‖z‖ ≤ 1 →
      HasSum (fun n : ℕ ↦ (n ! : ℂ)⁻¹ • (z - 0) ^ n • iteratedDeriv n f 0) (f z) :=
    fun z hz ↦ Complex.hasSum_taylorSeries_on_ball hball (hmem z hz)
  have h1 : HasSum (fun n : ℕ ↦ (((n ! : ℝ)⁻¹ * a n : ℝ) : ℂ)) (f 1) := by
    convert hsum 1 (by simp) using 1
    funext n
    rw [hcoef n]
    simp
  obtain ⟨h1re, h1im⟩ := (Complex.hasSum_iff _ _).1 h1
  simp only [Complex.ofReal_re, Complex.ofReal_im] at h1re h1im
  refine ⟨(hasSum_zero.unique h1im).symm, fun z hz ↦ ?_⟩
  refine (hsum z hz).norm_le_of_bounded h1re fun n ↦ ?_
  have hz' : ‖z‖ ^ n ≤ 1 := pow_le_one₀ (norm_nonneg _) hz
  have ha' : 0 ≤ a n := (hpos n).2
  rw [hcoef n, sub_zero, norm_smul, norm_smul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg ha', norm_inv, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left ha' hz') (by positivity)

end MathlibExt.Analysis.Complex
