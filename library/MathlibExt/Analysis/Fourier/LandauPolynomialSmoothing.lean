/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.UniformSpace.HeineCantor
import MathlibExt.Analysis.SpecialFunctions.Gamma.BetaPowerProduct

/-!
# Polynomial smoothing of data vanishing at the endpoints

For a continuous complex function $f$ on $I=[-1/2,1/2]$ that vanishes at both endpoints, the
integrals of $f$ against the normalized polynomial kernels $(1-(x-y)^2)^n$ are polynomials in $x$
that converge to $f$ uniformly on $I$; the normalizing integrals have a closed form.

## Main results

* `MathlibExt.Analysis.Fourier.landau_polynomial_smoothing_of_one_le`: the page's statement, for
  $n\ge1$.
* `MathlibExt.Analysis.Fourier.landau_polynomial_smoothing`: the same for every $n\ge0$.

## Implementation notes

The function $f$ is a function `ℝ → ℂ` that is continuous on `Set.Icc (-1 / 2) (1 / 2)` and zero at
$\pm1/2$; only its values on $I$ enter the integrals and the uniform convergence, so its values off
$I$ do not matter. The normalizing integral $I_n$ and the smoothed function $P_n$ are written inline
with interval integrals, the real kernel acting on the complex values of $f$ by scalar
multiplication. That each $P_n$ is a polynomial in $x$ means that there is a polynomial
$p\in\mathbb C[X]$ with $P_n(x)=p(x)$ for every real $x$. Uniform convergence on $I$ is
`TendstoUniformlyOn` along `Filter.atTop`.

The page defines $I_n$ and $P_n$ for $n\ge1$. The closed form and the polynomial property also hold
for $n=0$, so `MathlibExt.Analysis.Fourier.landau_polynomial_smoothing` states all three parts for
every $n\ge0$, and the page's theorem keeps $n\ge1$ as an unused hypothesis in those two parts.

The substitution $t=2s-1$ turns $I_n$ into $2\cdot4^n\int_0^1s^n(1-s)^n\,ds$, and main's beta
integral `intervalIntegral.integral_pow_one_sub_pow`
(`MathlibExt/Analysis/SpecialFunctions/Gamma/BetaPowerProduct.lean`) evaluates the last integral as
$1/((2n+1)\binom{2n}{n})$. This gives the closed form, and with Mathlib's
`Nat.centralBinom_le_four_pow` the lower bound $I_n\ge2/(2n+1)$. The polynomial is read off the
coefficients, in $x$, of the bivariate polynomial $(1-(X-Y)^2)^n$. For the convergence, $f$ is
extended by zero; the extension is continuous because $f$ vanishes at the endpoints, and uniformly
continuous and bounded because it has compact support. For $x\in I$, the substitution $t=x-y$
turns the integral in $P_n(x)$ into the integral of $(1-t^2)^n$ against the extension at $x-t$ over
$[-1,1]$, and one pointwise bound on the difference with $f(x)$ gives the estimate.

The page's statement prerequisite, the Bochner integral `MeasureTheory.integral`, is reached
through `intervalIntegral`. Of the page's proof prerequisites, `UniformContinuousOn` is not used:
the proof applies `HasCompactSupport.uniformContinuous_of_continuous` to the zero extension of $f$.
`AbsolutelyContinuousOnInterval.integral_deriv_eq_sub` is not used: the closed form comes from the
beta integral instead of integration by parts. The estimate
applies `intervalIntegral.norm_integral_le_of_norm_le` rather than `MeasureTheory.integral_mono` and
`MeasureTheory.norm_integral_le_integral_norm` directly.

Mathlib's Weierstrass approximation theorem `polynomialFunctions_closure_eq_top` and the Bernstein
approximation `bernsteinApproximation_uniform` prove density of polynomials with other approximants,
so they do not give this kernel's convergence. Main's
`MathlibExt.Analysis.Fourier.ApproximateIdentityRealWanted.tendsto_eLpNorm_convolution_rescale_sub`
is $L^1$ convergence for the dilations of one integrable kernel on $\mathbb R$; the kernels here are
not dilations of one kernel and the convergence is uniform, so it is not used. Mathlib's
`tendsto_setIntegral_pow_smul_of_unique_maximum_of_isCompact_of_continuousOn`, applied with
$c(t)=1-t^2$ on $[-1,1]$ and the extension at $x-t$, gives $P_n(x)\to f(x)$ at each $x\in I$, but
not uniformly, so it is not used. Mathlib's `integral_sin_pow_odd_mul_cos_pow` and
`integral_sin_pow_odd` also evaluate $I_n$, after $t=\cos\theta$, as $2\prod_{i<n}(2i+2)/(2i+3)$;
the beta integral is used instead because it gives the factorial form directly. Physlib's
`Real.moment_eq` evaluates the moments of $(1-s^2)^n$; this library does not depend on Physlib, so
it is not used.

## References

* [Teschl, *Mathematical Methods in Quantum Mechanics* (2nd ed., §0.2, Lemma 0.19, (0.33)–(0.35),
  pp. 18–19; proof of Theorem 0.20, p. 19)][teschl2014mathematical] (not read; unverified).
-/

@[expose] public section

open Filter Topology Set Polynomial
open scoped Nat

namespace MathlibExt.Analysis.Fourier

/-- $I_n=2\cdot4^n/((2n+1)\binom{2n}{n})$, from main's beta integral after $t=2s-1$. -/
private lemma integral_one_sub_sq_pow_eq (n : ℕ) :
    ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ n =
      2 * 4 ^ n / ((2 * n + 1 : ℝ) * (Nat.choose (2 * n) n : ℝ)) := by
  have hsub := intervalIntegral.integral_comp_mul_sub (a := (0 : ℝ)) (b := 1)
    (fun t : ℝ => (1 - t ^ 2) ^ n) (two_ne_zero) (1 : ℝ)
  norm_num at hsub
  have hpt : ∀ s : ℝ, (1 - (2 * s - 1) ^ 2) ^ n = 4 ^ n * (s ^ n * (1 - s) ^ n) := by
    intro s
    rw [← mul_pow, ← mul_pow]
    congr 1
    ring
  simp_rw [hpt, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_pow_one_sub_pow] at hsub
  linear_combination (-2 : ℝ) * hsub

/-- The closed form of $I_n$. -/
private lemma integral_one_sub_sq_pow (n : ℕ) :
    ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ n = 2 ^ (2 * n + 1) * (n ! : ℝ) ^ 2 / ((2 * n + 1)! : ℝ) := by
  rw [integral_one_sub_sq_pow_eq, Nat.cast_choose ℝ (by omega : n ≤ 2 * n),
    show 2 * n - n = n by omega, Nat.factorial_succ (2 * n)]
  have h1 : (n ! : ℝ) ≠ 0 := by positivity
  have h2 : ((2 * n)! : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp
  rw [pow_succ, pow_mul]
  norm_num
  ring

/-- The lower bound $I_n\ge2/(2n+1)$. -/
private lemma two_div_le_integral_one_sub_sq_pow (n : ℕ) :
    2 / (2 * n + 1 : ℝ) ≤ ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ n := by
  rw [integral_one_sub_sq_pow_eq]
  have hc : (0 : ℝ) < (Nat.choose (2 * n) n : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  have hle : (Nat.choose (2 * n) n : ℝ) ≤ 4 ^ n := by
    have := Nat.centralBinom_le_four_pow n
    rw [Nat.centralBinom_eq_two_mul_choose] at this
    exact_mod_cast this
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [pow_pos (by norm_num : (0 : ℝ) < 4) n]

/-- Each $P_n$ is a polynomial. -/
private lemma exists_polynomial_eval_eq (f : ℝ → ℂ) (hf : ContinuousOn f (Icc (-1 / 2) (1 / 2)))
    (n : ℕ) : ∃ p : ℂ[X], ∀ x : ℝ,
      (∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ n)⁻¹ •
          ∫ y in (-1 / 2 : ℝ)..(1 / 2), (1 - (x - y) ^ 2) ^ n • f y = p.eval (x : ℂ) := by
  set Q : ℝ[X][X] := (1 - (X - C X) ^ 2) ^ n with hQ
  have hexp : ∀ x y : ℝ, (1 - (x - y) ^ 2) ^ n =
      ∑ k ∈ Finset.range (Q.natDegree + 1), (Q.coeff k).eval y * x ^ k := by
    intro x y
    have h1 : (Q.map (evalRingHom y)).eval x = (1 - (x - y) ^ 2) ^ n := by
      simp [Q, Polynomial.map_pow, Polynomial.map_sub]
    rw [← h1, eval_eq_sum_range' (Nat.lt_succ_of_le natDegree_map_le)]
    simp [coeff_map]
  refine ⟨∑ k ∈ Finset.range (Q.natDegree + 1),
    C ((∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ n)⁻¹ •
      ∫ y in (-1 / 2 : ℝ)..(1 / 2), (Q.coeff k).eval y • f y) * X ^ k, fun x => ?_⟩
  have hint : ∀ k ∈ Finset.range (Q.natDegree + 1), IntervalIntegrable
      (fun y => ((Q.coeff k).eval y * x ^ k) • f y) MeasureTheory.volume (-1 / 2) (1 / 2) := by
    intro k _
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (by norm_num)]
    exact ((Polynomial.continuous _).mul continuous_const).continuousOn.smul hf
  simp_rw [hexp x, Finset.sum_smul]
  rw [intervalIntegral.integral_finsetSum hint, Finset.smul_sum, eval_finsetSum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [eval_mul, eval_C, eval_pow, eval_X]
  have e : ∀ y : ℝ, ((Q.coeff k).eval y * x ^ k) • f y = (x ^ k) • ((Q.coeff k).eval y • f y) := by
    intro y
    rw [mul_comm, mul_smul]
  simp_rw [e, intervalIntegral.integral_smul, smul_comm _ (x ^ k), Complex.real_smul (x := x ^ k)]
  push_cast
  ring

/-- $P_n\to f$ uniformly on $I$. -/
private lemma tendstoUniformlyOn_landau (f : ℝ → ℂ) (hf : ContinuousOn f (Icc (-1 / 2) (1 / 2)))
    (hf₁ : f (-1 / 2) = 0) (hf₂ : f (1 / 2) = 0) :
    TendstoUniformlyOn
      (fun (n : ℕ) (x : ℝ) => (∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ n)⁻¹ •
        ∫ y in (-1 / 2 : ℝ)..(1 / 2), (1 - (x - y) ^ 2) ^ n • f y)
      f atTop (Icc (-1 / 2) (1 / 2)) := by
  -- the zero extension of `f`
  set g : ℝ → ℂ := (Icc (-1 / 2 : ℝ) (1 / 2)).indicator f with hg
  have hgc : Continuous g := by
    apply continuous_indicator
    · rw [frontier_Icc (by norm_num)]
      rintro a (rfl | rfl)
      · exact hf₁
      · exact hf₂
    · rwa [closure_Icc]
  have hgs : HasCompactSupport g :=
    HasCompactSupport.intro isCompact_Icc fun x hx => indicator_of_notMem hx f
  have hgu : UniformContinuous g := hgs.uniformContinuous_of_continuous hgc
  obtain ⟨M, hM⟩ := hgc.bounded_above_of_compact_support hgs
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hgf : ∀ y ∈ Icc (-1 / 2 : ℝ) (1 / 2), g y = f y := fun y hy => indicator_of_mem hy f
  have hgl : ∀ y ≤ (-1 / 2 : ℝ), g y = 0 := by
    intro y hy
    rcases hy.lt_or_eq with h | h
    · exact indicator_of_notMem (fun h' => by linarith [h'.1]) f
    · rw [h, hgf _ ⟨le_rfl, by norm_num⟩, hf₁]
  have hgr : ∀ y, (1 / 2 : ℝ) ≤ y → g y = 0 := by
    intro y hy
    rcases hy.lt_or_eq with h | h
    · exact indicator_of_notMem (fun h' => by linarith [h'.2]) f
    · rw [← h, hgf _ ⟨by norm_num, le_rfl⟩, hf₂]
  -- for `x ∈ I`, the truncated integral is the full kernel integral of `g (x - t)`
  have hrep : ∀ n : ℕ, ∀ x ∈ Icc (-1 / 2 : ℝ) (1 / 2),
      ∫ y in (-1 / 2 : ℝ)..(1 / 2), (1 - (x - y) ^ 2) ^ n • f y =
        ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ n • g (x - t) := by
    intro n x hx
    have hcont : Continuous fun y : ℝ => (1 - (x - y) ^ 2) ^ n • g y := by fun_prop
    have e1 : ∫ y in (-1 / 2 : ℝ)..(1 / 2), (1 - (x - y) ^ 2) ^ n • f y =
        ∫ y in (-1 / 2 : ℝ)..(1 / 2), (1 - (x - y) ^ 2) ^ n • g y := by
      refine intervalIntegral.integral_congr fun y hy => ?_
      rw [uIcc_of_le (by norm_num)] at hy
      simp only [hgf y hy]
    have hl : ∫ y in (x - 1)..(-1 / 2), (1 - (x - y) ^ 2) ^ n • g y = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℂ))]
      · simp
      intro y hy
      rw [uIcc_of_le (by linarith [hx.2])] at hy
      simp only [hgl y hy.2, smul_zero]
    have hr : ∫ y in (1 / 2 : ℝ)..(x + 1), (1 - (x - y) ^ 2) ^ n • g y = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℂ))]
      · simp
      intro y hy
      rw [uIcc_of_le (by linarith [hx.1])] at hy
      simp only [hgr y hy.1, smul_zero]
    have e2 : ∫ y in (x - 1)..(x + 1), (1 - (x - y) ^ 2) ^ n • g y =
        ∫ y in (-1 / 2 : ℝ)..(1 / 2), (1 - (x - y) ^ 2) ^ n • g y := by
      rw [← intervalIntegral.integral_add_adjacent_intervals (b := -1 / 2)
          (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _),
        ← intervalIntegral.integral_add_adjacent_intervals (a := -1 / 2) (b := 1 / 2)
          (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _), hl, hr]
      simp
    have e3 : ∫ y in (x - 1)..(x + 1), (1 - (x - y) ^ 2) ^ n • g y =
        ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ n • g (x - t) := by
      have h := intervalIntegral.integral_comp_sub_left
        (fun t => (1 - t ^ 2) ^ n • g (x - t)) x (a := x - 1) (b := x + 1)
      simp only [sub_sub_cancel] at h
      rw [h, show x - (x + 1) = -1 by ring]
    rw [e1, ← e2, e3]
  -- the estimate
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨δ, hδ, hδg⟩ := Metric.uniformContinuous_iff.mp hgu (ε / 2) (half_pos hε)
  set δ₁ := min δ 1 with hδ₁def
  have hδ₁ : 0 < δ₁ := lt_min hδ one_pos
  have hδ₁1 : δ₁ ≤ 1 := min_le_right _ _
  have hδ₁δ : δ₁ ≤ δ := min_le_left _ _
  set q : ℝ := 1 - δ₁ ^ 2 with hqdef
  have hq0 : 0 ≤ q := by nlinarith
  have hq1 : q < 1 := by nlinarith
  have htail : Tendsto (fun n : ℕ => 2 * M * (2 * n + 1) * q ^ n) atTop (𝓝 0) := by
    have h1 := (tendsto_self_mul_const_pow_of_lt_one hq0 hq1).const_mul (4 * M)
    have h2 := (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul (2 * M)
    have h3 := h1.add h2
    simp only [mul_zero, add_zero] at h3
    exact h3.congr fun n => by ring
  filter_upwards [htail.eventually (gt_mem_nhds (half_pos hε))] with n hn x hx
  set J : ℝ := ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ n with hJdef
  have hJlow : 2 / (2 * n + 1 : ℝ) ≤ J := two_div_le_integral_one_sub_sq_pow n
  have hJpos : 0 < J := lt_of_lt_of_le (by positivity) hJlow
  have hKc : Continuous fun t : ℝ => (1 - t ^ 2) ^ n := by fun_prop
  have hfx : f x = J⁻¹ • ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ n • g x := by
    rw [intervalIntegral.integral_smul_const, ← hJdef, smul_smul, inv_mul_cancel₀ hJpos.ne',
      one_smul, hgf x hx]
  have hi1 : IntervalIntegrable (fun t : ℝ => (1 - t ^ 2) ^ n • g x) MeasureTheory.volume (-1) 1 :=
    (by fun_prop : Continuous fun t : ℝ => (1 - t ^ 2) ^ n • g x).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun t : ℝ => (1 - t ^ 2) ^ n • g (x - t))
      MeasureTheory.volume (-1) 1 :=
    (by fun_prop : Continuous fun t : ℝ => (1 - t ^ 2) ^ n • g (x - t)).intervalIntegrable _ _
  have hsplit : ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ n • (g x - g (x - t)) =
      (∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ n • g x) -
        ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ n • g (x - t) := by
    simp_rw [smul_sub]
    exact intervalIntegral.integral_sub hi1 hi2
  have hdiff : f x - J⁻¹ • ∫ y in (-1 / 2 : ℝ)..(1 / 2), (1 - (x - y) ^ 2) ^ n • f y =
      J⁻¹ • ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ n • (g x - g (x - t)) := by
    rw [hrep n x hx, hfx, ← smul_sub, hsplit]
  have hbound : ∀ t ∈ Ioc (-1 : ℝ) 1,
      ‖(1 - t ^ 2) ^ n • (g x - g (x - t))‖ ≤ ε / 2 * (1 - t ^ 2) ^ n + 2 * M * q ^ n := by
    intro t ht
    have ht2 : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have hK0 : 0 ≤ (1 - t ^ 2) ^ n := pow_nonneg ht2 n
    rw [norm_smul, Real.norm_of_nonneg hK0]
    by_cases hts : |t| < δ₁
    · have hd : dist (g x) (g (x - t)) < ε / 2 :=
        hδg (by rw [Real.dist_eq, sub_sub_cancel]; exact hts.trans_le hδ₁δ)
      rw [dist_eq_norm] at hd
      have : (1 - t ^ 2) ^ n * ‖g x - g (x - t)‖ ≤ ε / 2 * (1 - t ^ 2) ^ n := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right hd.le hK0
      have : 0 ≤ 2 * M * q ^ n := by positivity
      linarith
    · have hts' : δ₁ ≤ |t| := not_lt.mp hts
      have hsq : δ₁ ^ 2 ≤ t ^ 2 := by
        rw [← sq_abs t]; exact pow_le_pow_left₀ hδ₁.le hts' 2
      have hKq : (1 - t ^ 2) ^ n ≤ q ^ n := pow_le_pow_left₀ ht2 (by linarith) n
      have hg2 : ‖g x - g (x - t)‖ ≤ 2 * M := by
        have := norm_sub_le (g x) (g (x - t))
        linarith [hM x, hM (x - t)]
      have : (1 - t ^ 2) ^ n * ‖g x - g (x - t)‖ ≤ q ^ n * (2 * M) :=
        mul_le_mul hKq hg2 (norm_nonneg _) (pow_nonneg hq0 n)
      have : 0 ≤ ε / 2 * (1 - t ^ 2) ^ n := by positivity
      nlinarith
  have hint : ‖∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ n • (g x - g (x - t))‖ ≤
      ε / 2 * J + 2 * (2 * M * q ^ n) := by
    refine (intervalIntegral.norm_integral_le_of_norm_le (by norm_num)
      (MeasureTheory.ae_of_all _ hbound)
      (((hKc.const_mul _).add continuous_const).intervalIntegrable _ _)).trans (le_of_eq ?_)
    rw [intervalIntegral.integral_add ((hKc.const_mul _).intervalIntegrable _ _)
      intervalIntegrable_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, ← hJdef]
    norm_num
  rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hJpos.le)]
  have hJinv : J⁻¹ ≤ (2 * n + 1) / 2 := by
    rw [inv_le_comm₀ hJpos (by positivity), inv_div]
    exact hJlow
  calc J⁻¹ * ‖∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ n • (g x - g (x - t))‖
      ≤ J⁻¹ * (ε / 2 * J + 2 * (2 * M * q ^ n)) :=
        mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr hJpos.le)
    _ = ε / 2 + J⁻¹ * (4 * M * q ^ n) := by field_simp; ring
    _ ≤ ε / 2 + (2 * n + 1) / 2 * (4 * M * q ^ n) := by
        gcongr
    _ = ε / 2 + 2 * M * (2 * n + 1) * q ^ n := by ring
    _ < ε / 2 + ε / 2 := by linarith
    _ = ε := by ring

/-- **Polynomial smoothing of data vanishing at the endpoints, for every $n\ge0$.** Let
$I=[-1/2,1/2]$ and let $f:I\to\mathbb C$ be continuous and zero at both endpoints. For $n\ge0$
define

$$
I_n=\int_{-1}^{1}(1-t^2)^n\,dt=\frac{2^{2n+1}(n!)^2}{(2n+1)!},\qquad
P_n(x)=\frac1{I_n}\int_{-1/2}^{1/2}(1-(x-y)^2)^n f(y)\,dy.
$$

Each $P_n$ is a polynomial in $x$, and $P_n\to f$ uniformly on $I$.

The page takes $n\ge1$. Only the $n=0$ cases of the closed form and of the polynomial property are
added here.

Source: [Teschl, *Mathematical Methods in Quantum Mechanics* (2nd ed., §0.2, Lemma 0.19,
(0.33)–(0.35), pp. 18–19; proof of Theorem 0.20, p. 19)][teschl2014mathematical]
(not read; unverified). -/
theorem landau_polynomial_smoothing (f : ℝ → ℂ) (hf : ContinuousOn f (Icc (-1 / 2) (1 / 2)))
    (hf₁ : f (-1 / 2) = 0) (hf₂ : f (1 / 2) = 0) :
    (∀ n : ℕ, ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ n =
      2 ^ (2 * n + 1) * (n ! : ℝ) ^ 2 / ((2 * n + 1)! : ℝ)) ∧
    (∀ n : ℕ, ∃ p : ℂ[X], ∀ x : ℝ,
      (∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ n)⁻¹ •
          ∫ y in (-1 / 2 : ℝ)..(1 / 2), (1 - (x - y) ^ 2) ^ n • f y = p.eval (x : ℂ)) ∧
    TendstoUniformlyOn
      (fun (n : ℕ) (x : ℝ) => (∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ n)⁻¹ •
        ∫ y in (-1 / 2 : ℝ)..(1 / 2), (1 - (x - y) ^ 2) ^ n • f y)
      f atTop (Icc (-1 / 2) (1 / 2)) :=
  ⟨integral_one_sub_sq_pow, exists_polynomial_eval_eq f hf,
    tendstoUniformlyOn_landau f hf hf₁ hf₂⟩

/-- **Polynomial smoothing of data vanishing at the endpoints.** Let $I=[-1/2,1/2]$ and let
$f:I\to\mathbb C$ be continuous and zero at both endpoints. For $n\ge1$ define

$$
I_n=\int_{-1}^{1}(1-t^2)^n\,dt=\frac{2^{2n+1}(n!)^2}{(2n+1)!},\qquad
P_n(x)=\frac1{I_n}\int_{-1/2}^{1/2}(1-(x-y)^2)^n f(y)\,dy.
$$

Each $P_n$ is a polynomial in $x$, and $P_n\to f$ uniformly on $I$. The normalization is over
$[-1,1]$, the interval of differences of points of $I$; it is not a normalization of the truncated
integral separately at each $x$.

The closed form of $I_n$ and the polynomial property also hold for $n=0$.

This is `MathlibExt.Analysis.Fourier.landau_polynomial_smoothing` for $n\ge1$.

Source: [Teschl, *Mathematical Methods in Quantum Mechanics* (2nd ed., §0.2, Lemma 0.19,
(0.33)–(0.35), pp. 18–19; proof of Theorem 0.20, p. 19)][teschl2014mathematical]
(not read; unverified). -/
theorem landau_polynomial_smoothing_of_one_le (f : ℝ → ℂ)
    (hf : ContinuousOn f (Icc (-1 / 2) (1 / 2))) (hf₁ : f (-1 / 2) = 0) (hf₂ : f (1 / 2) = 0) :
    (∀ (n : ℕ) (_hn : 1 ≤ n), ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ n =
      2 ^ (2 * n + 1) * (n ! : ℝ) ^ 2 / ((2 * n + 1)! : ℝ)) ∧
    (∀ (n : ℕ) (_hn : 1 ≤ n), ∃ p : ℂ[X], ∀ x : ℝ,
      (∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ n)⁻¹ •
          ∫ y in (-1 / 2 : ℝ)..(1 / 2), (1 - (x - y) ^ 2) ^ n • f y = p.eval (x : ℂ)) ∧
    TendstoUniformlyOn
      (fun (n : ℕ) (x : ℝ) => (∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ n)⁻¹ •
        ∫ y in (-1 / 2 : ℝ)..(1 / 2), (1 - (x - y) ^ 2) ^ n • f y)
      f atTop (Icc (-1 / 2) (1 / 2)) :=
  let h := landau_polynomial_smoothing f hf hf₁ hf₂
  ⟨fun n _ => h.1 n, fun n _ => h.2.1 n, h.2.2⟩

end MathlibExt.Analysis.Fourier
