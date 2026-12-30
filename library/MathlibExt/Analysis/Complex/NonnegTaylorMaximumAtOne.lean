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

/-!
# Nonnegative Taylor coefficients place a modulus maximum at one

If $f$ is holomorphic on a set containing the closed unit disc (no openness is assumed) and
every derivative $f^{(n)}(0)$ is a nonnegative real number, then $|f(z)| \le f(1)$ on the closed
unit disc. The source's setting, an open neighbourhood of the closed disc, is a special case.

## Main results

* `MathlibExt.Analysis.Complex.norm_le_re_one_of_iteratedDeriv_nonneg`: the bound.

## Implementation notes

The derivative $f^{(n)}(0)$ is `iteratedDeriv n f 0`. On the open unit disc $f$ is the sum of
its Taylor series at $0$ (`Complex.hasSum_taylorSeries_on_ball`). For $0 \le t < 1$ the value
$f(t)$ is the real series $\sum_n a_n t^n / n!$ with $a_n = f^{(n)}(0) \ge 0$; letting
$t \to 1^-$ (continuity of $f$ on the closed disc) bounds every partial sum of
$\sum_n a_n / n!$ by $\operatorname{Re} f(1)$. Hence that series is summable with sum at most
$\operatorname{Re} f(1)$, which bounds the Taylor series termwise inside the disc
(`HasSum.norm_le_of_bounded`); the boundary follows by the limit $f(tz) \to f(z)$.

## References

* [J. Lebl, *Guide to Cultivating Complex Analysis: Working the Complex Field* (§8.2.1,
  Lemma 8.2.2, p. 200) (not read; unverified)][lebl2026gcca]
-/

@[expose] public section

open Metric Nat Filter Topology

namespace MathlibExt.Analysis.Complex

/-- **Nonnegative Taylor coefficients place a modulus maximum at one.** Let $f$ be holomorphic
on a set $U$ containing the closed unit disc $\{z \in \mathbb{C} : |z| \le 1\}$ ($U$ need not
be open; the source's open neighbourhood is a special case, and $U$ may be the closed disc
itself). Suppose for every integer $n \ge 0$ the number $f^{(n)}(0)$ is real and nonnegative;
at $n = 0$ this means $f(0) \ge 0$. Then $f(1)$ is real and
$$|f(z)| \le f(1) \qquad (|z| \le 1).$$
Thus $1$ is a point where the maximum modulus is attained. Here a complex number is real and
nonnegative when its imaginary part is zero and its real part is nonnegative.

Source: [J. Lebl, *Guide to Cultivating Complex Analysis: Working the Complex Field* (§8.2.1,
Lemma 8.2.2, p. 200) (not read; unverified)][lebl2026gcca]. -/
theorem norm_le_re_one_of_iteratedDeriv_nonneg {f : ℂ → ℂ} {U : Set ℂ}
    (hUd : closedBall (0 : ℂ) 1 ⊆ U) (hf : DifferentiableOn ℂ f U)
    (hpos : ∀ n : ℕ, (iteratedDeriv n f 0).im = 0 ∧ 0 ≤ (iteratedDeriv n f 0).re) :
    (f 1).im = 0 ∧ ∀ z : ℂ, ‖z‖ ≤ 1 → ‖f z‖ ≤ (f 1).re := by
  have hcb : DifferentiableOn ℂ f (closedBall 0 1) := hf.mono hUd
  have hball : DifferentiableOn ℂ f (ball (0 : ℂ) 1) := hcb.mono ball_subset_closedBall
  have hcont : ContinuousOn f (closedBall 0 1) := hcb.continuousOn
  set a : ℕ → ℝ := fun n ↦ (iteratedDeriv n f 0).re with ha
  have ha0 : ∀ n, 0 ≤ a n := fun n ↦ (hpos n).2
  have hcoef : ∀ n, iteratedDeriv n f 0 = (a n : ℂ) := fun n ↦
    Complex.ext (by simp [a]) (by simp [(hpos n).1])
  have hsum : ∀ z : ℂ, ‖z‖ < 1 →
      HasSum (fun n : ℕ ↦ (n ! : ℂ)⁻¹ • (z - 0) ^ n • iteratedDeriv n f 0) (f z) :=
    fun z hz ↦ Complex.hasSum_taylorSeries_on_ball hball (by simpa using hz)
  -- Real series on `[0, 1)`.
  have hreal : ∀ t : ℝ, 0 ≤ t → t < 1 →
      HasSum (fun n : ℕ ↦ (((n ! : ℝ)⁻¹ * a n * t ^ n : ℝ) : ℂ)) (f t) := by
    intro t ht0 ht1
    convert hsum t (by rw [Complex.norm_real, Real.norm_of_nonneg ht0]; exact ht1) using 1
    funext n
    rw [hcoef n]
    push_cast
    simp only [smul_eq_mul, sub_zero]
    ring
  have hlt : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT (by norm_num)
  -- Paths `t ↦ t * z` approach `z` inside the closed disc.
  have hpath : ∀ z : ℂ, ‖z‖ ≤ 1 →
      Tendsto (fun t : ℝ ↦ (t : ℂ) * z) (𝓝[<] 1) (𝓝[closedBall 0 1] z) := by
    intro z hz
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have : Continuous (fun t : ℝ ↦ (t : ℂ) * z) := by fun_prop
      simpa using (this.tendsto 1).mono_left nhdsWithin_le_nhds
    · filter_upwards [hlt] with t ht
      rw [mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg ht.1.le]
      nlinarith [ht.1, ht.2, norm_nonneg z]
  have htend : ∀ z : ℂ, ‖z‖ ≤ 1 →
      Tendsto (fun t : ℝ ↦ f ((t : ℂ) * z)) (𝓝[<] 1) (𝓝 (f z)) := fun z hz ↦
    (hcont z (by simpa using hz)).tendsto.comp (hpath z hz)
  have htend1 : Tendsto (fun t : ℝ ↦ f (t : ℂ)) (𝓝[<] 1) (𝓝 (f 1)) := by
    simpa using htend 1 (by simp)
  -- Partial sums of `∑ a n / n!` are bounded by `(f 1).re`.
  have hP : ∀ N, ∑ n ∈ Finset.range N, (n ! : ℝ)⁻¹ * a n ≤ (f 1).re := by
    intro N
    have hc : Continuous (fun t : ℝ ↦ ∑ n ∈ Finset.range N, (n ! : ℝ)⁻¹ * a n * t ^ n) := by
      fun_prop
    have h1 : Tendsto (fun t : ℝ ↦ ∑ n ∈ Finset.range N, (n ! : ℝ)⁻¹ * a n * t ^ n) (𝓝[<] 1)
        (𝓝 (∑ n ∈ Finset.range N, (n ! : ℝ)⁻¹ * a n)) := by
      simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun t : ℝ ↦ (f (t : ℂ)).re) (𝓝[<] 1) (𝓝 (f 1).re) :=
      (Complex.continuous_re.tendsto _).comp htend1
    refine le_of_tendsto_of_tendsto h1 h2 ?_
    filter_upwards [hlt] with t ht
    have hre := ((Complex.hasSum_iff _ _).1 (hreal t ht.1.le ht.2)).1
    simp only [Complex.ofReal_re] at hre
    exact sum_le_hasSum _ (fun n _ ↦ by have := ha0 n; have := ht.1.le; positivity) hre
  have hnn : ∀ n, 0 ≤ (n ! : ℝ)⁻¹ * a n := fun n ↦ by have := ha0 n; positivity
  have hS : Summable (fun n : ℕ ↦ (n ! : ℝ)⁻¹ * a n) := summable_of_sum_range_le hnn hP
  have hSle : ∑' n, (n ! : ℝ)⁻¹ * a n ≤ (f 1).re := Real.tsum_le_of_sum_range_le hnn hP
  -- Interior bound.
  have hint : ∀ z : ℂ, ‖z‖ < 1 → ‖f z‖ ≤ (f 1).re := by
    intro z hz
    refine ((hsum z hz).norm_le_of_bounded hS.hasSum fun n ↦ ?_).trans hSle
    have hz' : ‖z‖ ^ n ≤ 1 := pow_le_one₀ (norm_nonneg _) hz.le
    have ha' : 0 ≤ a n := ha0 n
    rw [hcoef n, sub_zero, norm_smul, norm_smul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ha', norm_inv, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left ha' hz') (by positivity)
  refine ⟨?_, fun z hz ↦ ?_⟩
  · have h2 : Tendsto (fun t : ℝ ↦ (f (t : ℂ)).im) (𝓝[<] 1) (𝓝 (f 1).im) :=
      (Complex.continuous_im.tendsto _).comp htend1
    have h0 : Tendsto (fun t : ℝ ↦ (f (t : ℂ)).im) (𝓝[<] 1) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hlt] with t ht
      have him := ((Complex.hasSum_iff _ _).1 (hreal t ht.1.le ht.2)).2
      simp only [Complex.ofReal_im] at him
      exact hasSum_zero.unique him
    exact tendsto_nhds_unique h2 h0
  · have h2 : Tendsto (fun t : ℝ ↦ ‖f ((t : ℂ) * z)‖) (𝓝[<] 1) (𝓝 ‖f z‖) :=
      (continuous_norm.tendsto _).comp (htend z hz)
    refine le_of_tendsto h2 ?_
    filter_upwards [hlt] with t ht
    apply hint
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
    nlinarith [ht.1, ht.2, norm_nonneg z]

end MathlibExt.Analysis.Complex
