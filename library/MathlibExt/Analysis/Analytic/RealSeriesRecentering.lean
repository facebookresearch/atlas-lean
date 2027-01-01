/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Recentring real-variable power series from their partial sums

Convergence is assumed only for the ordinary sequence of partial sums, not a priori for all
reorderings or in the norm of the coefficients. To recover a radius bound, evaluate at a
positive increment strictly inside the interval and take differences of successive partial sums.
-/

public section

open Filter Topology Finset
open scoped ENNReal NNReal

namespace Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private noncomputable def scalarSeries (c : ℕ → E) : FormalMultilinearSeries ℝ ℝ E :=
  fun n ↦ ContinuousMultilinearMap.mkPiRing ℝ (Fin n) (c n)

private lemma scalarSeries_diag (c : ℕ → E) (n : ℕ) (y : ℝ) :
    scalarSeries c n (fun _ ↦ y) = y ^ n • c n := by
  simp [scalarSeries, ContinuousMultilinearMap.mkPiRing_apply]

variable [CompleteSpace E] {c : ℕ → E} {f : ℝ → E} {a b x ρ : ℝ}

omit [CompleteSpace E] in
private lemma hasFPowerSeriesOnBall_of_partial_sums (hρ : 0 < ρ)
    (h : ∀ y : ℝ, |y| < ρ →
      Tendsto (fun N ↦ ∑ n ∈ range N, y ^ n • c n) atTop (𝓝 (f (a + y)))) :
    HasFPowerSeriesOnBall f (scalarSeries c) a (ENNReal.ofReal ρ) := by
  have hr : ENNReal.ofReal ρ ≤ (scalarSeries c).radius := by
    by_contra! bad
    obtain ⟨r, hr₁, hr₂⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp bad
    have hrρ : (r : ℝ) < ρ := (ENNReal.ofReal_lt_ofReal_iff hρ).mp (by simpa using hr₂)
    have hs := h r (by simpa using hrρ)
    have hdiff := ((tendsto_add_atTop_iff_nat 1).mpr hs).sub hs
    have terms : Tendsto (fun k : ℕ ↦ (r : ℝ) ^ k • c k) atTop (𝓝 0) := by
      simpa [sum_range_succ] using hdiff
    apply hr₁.not_ge
    apply (scalarSeries c).le_radius_of_tendsto (l := 0)
    simpa [scalarSeries, ContinuousMultilinearMap.norm_mkPiRing, norm_smul, norm_pow,
      mul_comm] using terms.norm
  refine ⟨hr, ENNReal.ofReal_pos.mpr hρ, fun {y} hy ↦ ?_⟩
  have hyρ : |y| < ρ := by simpa [Metric.eball_ofReal, Real.dist_eq] using hy
  have hsum := (scalarSeries c).summable_norm_apply (Metric.eball_subset_eball hr hy)
  exact (hasSum_iff_tendsto_nat_of_summable_norm hsum).2 (by
    simpa only [scalarSeries_diag] using h y hyρ)

/-- **Derivatives at the center of a real-variable power series.** Let $E$ be a real Banach
space, $c_0,c_1,\ldots\in E$, $f:\mathbb R\to E$, $a\in\mathbb R$, and $\rho>0$. Suppose
that the partial sums of $\sum_{k\ge0}y^k c_k$ tend to $f(a+y)$ for each real $|y|<\rho$.
For each integer $n\ge0$, the $n$th derivative of $f$ at $a$ equals $n!c_n$, with the
zeroth derivative understood as the function itself.

Source: Jiří Lebl, [*Basic Analysis II*](https://www.jirka.org/ra/), v6.3, §11.3,
equation (11.1), p. 156, gives the formula
for complex coefficients and a real variable. The Banach-space version is derived here. -/
theorem iteratedDeriv_eq_factorial_smul_of_power_series (hρ : 0 < ρ)
    (h : ∀ y : ℝ, |y| < ρ →
      Tendsto (fun N ↦ ∑ k ∈ range N, y ^ k • c k) atTop (𝓝 (f (a + y)))) (n : ℕ) :
    iteratedDeriv n f a = n.factorial • c n := by
  simpa only [iteratedDeriv_eq_iteratedFDeriv, scalarSeries_diag, one_pow, one_smul] using
    ((hasFPowerSeriesOnBall_of_partial_sums hρ h).factorial_smul 1 n).symm

/-- **Interior analyticity of a real-variable power series.** Let $E$ be a real Banach space,
$c_n\in E$ for all integers $n\ge0$, $f:\mathbb R\to E$, and $a,\rho\in\mathbb R$.
If the partial sums of $\sum_{n\ge0} y^n c_n$ converge to $f(a+y)$ whenever $|y|<\rho$,
then $f$ is real analytic at each real point $b$ with $|b-a|<\rho$. No separate positivity
assumption on $\rho$ is needed: $\rho>0$ follows from $|b-a|<\rho$.

Source: Jiří Lebl, [*Basic Analysis II*](https://www.jirka.org/ra/), v6.3, §11.3,
Theorem 11.3.6, p. 158, and the discussion
after Corollary 11.3.7, p. 160, give this for scalar coefficients and $\rho>0$; that statement
is the special case of scalar coefficients. The extension to a real Banach space is derived
here. -/
theorem analyticAt_of_power_series_partial_sums
    (h : ∀ y : ℝ, |y| < ρ →
      Tendsto (fun N ↦ ∑ n ∈ range N, y ^ n • c n) atTop (𝓝 (f (a + y))))
    (hb : |b - a| < ρ) : AnalyticAt ℝ f b := by
  have hρ : 0 < ρ := (abs_nonneg _).trans_lt hb
  apply (hasFPowerSeriesOnBall_of_partial_sums hρ h).analyticAt_of_mem
  simpa [Metric.eball_ofReal, Real.dist_eq] using hb

/-- **Taylor expansion about an interior point of a real convergence interval.** Let $E$
be a real Banach space, $c_n\in E$ for integers $n\ge0$, $f:\mathbb R\to E$, and
$a,\rho\in\mathbb R$. Suppose the partial sums of $\sum_{n\ge0}y^n c_n$ converge to $f(a+y)$ for
each real $y$ with $|y|<\rho$. If $|b-a|<\rho$ and $|x-b|<\rho-|b-a|$, the series with
terms $(x-b)^n f^{(n)}(b)/n!$ has sum $f(x)$, with convergence over finite subsets of the
nonnegative integers. Here $f^{(0)}=f$. No separate positivity assumption on $\rho$ is
needed: $\rho>0$ follows from $|b-a|<\rho$.

Source: Jiří Lebl, [*Basic Analysis II*](https://www.jirka.org/ra/), v6.3, §11.3,
Theorem 11.3.6, pp. 158–159, gives the
scalar-valued expansion starting at $a=0$, with $\rho>0$, and proves absolute convergence;
that statement is the special case of scalar coefficients and $a=0$. The formulation for a
real Banach space and an arbitrary starting center is derived here. -/
theorem hasSum_taylor_of_power_series_partial_sums
    (h : ∀ y : ℝ, |y| < ρ →
      Tendsto (fun N ↦ ∑ n ∈ range N, y ^ n • c n) atTop (𝓝 (f (a + y))))
    (hb : |b - a| < ρ) (hx : |x - b| < ρ - |b - a|) :
    HasSum (fun n ↦ ((x - b) ^ n / n.factorial) • iteratedDeriv n f b) (f x) := by
  have hρ : 0 < ρ := (abs_nonneg _).trans_lt hb
  have hb' : (‖b - a‖₊ : ℝ≥0∞) < ENNReal.ofReal ρ := by
    rw [← eNorm_eq_nnNorm, ← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff hρ, Real.norm_eq_abs]
    exact hb
  have hrec := (hasFPowerSeriesOnBall_of_partial_sums hρ h).changeOrigin hb'
  rw [add_sub_cancel a b] at hrec
  have hy : x - b ∈ Metric.eball 0 (ENNReal.ofReal (ρ - |b - a|)) := by
    simpa [Metric.eball_ofReal, Real.dist_eq] using hx
  rw [ENNReal.ofReal_sub _ (abs_nonneg _), ← Real.norm_eq_abs, ofReal_norm,
    eNorm_eq_nnNorm] at hy
  have hs := hrec.hasSum_iteratedFDeriv hy
  rw [add_sub_cancel b x] at hs
  refine hs.congr_fun fun n ↦ ?_
  have hm := (iteratedFDeriv ℝ n f b).map_smul_univ (fun _ ↦ x - b) (fun _ ↦ 1)
  simp only [smul_eq_mul, mul_one, prod_const, card_univ, Fintype.card_fin] at hm
  rw [hm, smul_smul, ← iteratedDeriv_eq_iteratedFDeriv, div_eq_mul_inv, mul_comm]

end Real
