/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Order.Filter.ENNReal
import MathlibExt.Probability.LawIteratedLogarithm

/-!
# Repeated significance tests on accumulating data

For independent, identically distributed, square-integrable real random variables with mean zero
and positive variance, with partial sums $S_n$, the statistic $S_n / \sqrt{n}$ exceeds every fixed
level for infinitely many $n$, almost surely, and a one-sided test that rejects as soon as it
exceeds a fixed level rejects with probability one.

## Main statements

* `Real.frequently_lt_div_sqrt_of_limsup_div_sqrt_two_mul_log_log_eq_one`
* `ProbabilityTheory.ae_forall_frequently_lt_sum_div_sqrt`
* `ProbabilityTheory.measure_exists_lt_sum_div_sqrt_eq_one`
-/

@[expose] public section

open MeasureTheory Filter
open scoped ProbabilityTheory

namespace Real

/--
**Ratios $u_n / \sqrt{n}$ under a unit iterated-logarithm limsup.** If a real sequence
$u_0, u_1, \dots$ satisfies $\limsup_{n \to \infty} u_n / \sqrt{2 n \log \log n} = 1$, then for
every real $z$ the inequality $z < u_n / \sqrt{n}$ holds for infinitely many $n$.

This is an elementary statement about an arbitrary real sequence and involves no probability; no
source is cited for it.
-/
theorem frequently_lt_div_sqrt_of_limsup_div_sqrt_two_mul_log_log_eq_one {u : ℕ → ℝ}
    (h : limsup (fun n : ℕ ↦ u n / √(2 * (n : ℝ) * log (log (n : ℝ)))) atTop = 1)
    (z : ℝ) :
    ∃ᶠ n in atTop, z < u n / √(n : ℝ) := by
  set v : ℕ → ℝ := fun n ↦ u n / √(2 * (n : ℝ) * log (log (n : ℝ))) with hv
  have hcob : IsCoboundedUnder (· ≤ ·) atTop v := by
    by_contra hc
    rw [Real.limsup_of_not_isCoboundedUnder hc] at h
    norm_num at h
  have hfreq : ∃ᶠ n in atTop, (1 / 2 : ℝ) < v n :=
    frequently_lt_of_lt_limsup hcob (by rw [h]; norm_num)
  have hloglog : Tendsto (fun n : ℕ ↦ log (log (n : ℝ))) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hev : ∀ᶠ n : ℕ in atTop, 2 * z ^ 2 + 1 ≤ log (log (n : ℝ)) ∧ 1 ≤ n :=
    (hloglog.eventually_ge_atTop _).and (eventually_ge_atTop 1)
  refine (hfreq.and_eventually hev).mono ?_
  rintro n ⟨hvn, hL, hn⟩
  have hLpos : 0 < log (log (n : ℝ)) := by nlinarith [sq_nonneg z]
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hsq : √(2 * (n : ℝ) * log (log (n : ℝ))) = √(n : ℝ) * √(2 * log (log (n : ℝ))) := by
    rw [show 2 * (n : ℝ) * log (log (n : ℝ)) = n * (2 * log (log (n : ℝ))) by ring,
      sqrt_mul hnpos.le]
  have hsn : 0 < √(n : ℝ) := sqrt_pos.2 hnpos
  have hs2 : 0 < √(2 * log (log (n : ℝ))) := sqrt_pos.2 (by linarith)
  have hkey : u n / √(n : ℝ) = v n * √(2 * log (log (n : ℝ))) := by
    simp only [hv, hsq]
    field_simp
  have hbig : 2 * |z| < √(2 * log (log (n : ℝ))) := by
    rw [lt_sqrt (by positivity)]
    nlinarith [sq_abs z]
  rw [hkey]
  calc z ≤ |z| := le_abs_self z
    _ < (1 / 2) * √(2 * log (log (n : ℝ))) := by linarith
    _ ≤ v n * √(2 * log (log (n : ℝ))) := mul_le_mul_of_nonneg_right hvn.le hs2.le

end Real

namespace ProbabilityTheory

/--
**Normalized sums of i.i.d. variables exceed every level infinitely often.** Let
$X_0, X_1, \dots$ be independent, identically distributed, measurable real random variables on a
probability space with $\mathbb{E}[X_0^2] < \infty$, $\mathbb{E}[X_0] = 0$ and
$\operatorname{Var}(X_0) > 0$, and let $S_n = X_0 + \dots + X_{n-1}$. Then almost surely, for
every real $z$, the inequality $z < S_n / \sqrt{n}$ holds for infinitely many $n$.

Source: R. Durrett, *Probability: Theory and Examples*, 5th ed., Cambridge University Press,
2019, <https://doi.org/10.1017/9781108591034>; read in the author's version 5 of January 11,
2019, <https://services.math.duke.edu/~rtd/PTE/PTE5_011119.pdf>, Exercise 3.4.2(a), p. 147
(states $\limsup_{n \to \infty} S_n / \sqrt{n} = \infty$ almost surely for i.i.d.
$X_1, X_2, \dots$ with $\mathbb{E} X_i = 0$ and $0 < \operatorname{var}(X_i) < \infty$, where
$S_n = X_1 + \dots + X_n$).

Source: H. Robbins, Some aspects of the sequential design of experiments, Bull. Amer. Math. Soc.
58(5) (1952), 527–535; read in the Project Euclid copy
<https://projecteuclid.org/journals/bulletin-of-the-american-mathematical-society/volume-58/issue-5/Some-aspects-of-the-sequential-design-of-experiments/bams/1183517370.pdf>,
Section 4, p. 534 (states, as a consequence of the law of the iterated logarithm, for
independent normal observations with mean $0$ and variance $1$, that with probability $1$ the
inequality $S_n > a n^{1/2}$ holds for infinitely many $n$, however large the constant $a$).
-/
theorem ae_forall_frequently_lt_sum_div_sqrt
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℝ) (hMeas : ∀ n, Measurable (X n)) (hIndep : iIndepFun X μ)
    (hIdent : ∀ i, IdentDistrib (X i) (X 0) μ μ) (hMemLp : MemLp (X 0) 2 μ)
    (hMean : μ[X 0] = 0) (hVar : 0 < Var[X 0; μ]) :
    ∀ᵐ ω ∂μ, ∀ z : ℝ, ∃ᶠ n in atTop, z < (∑ i ∈ Finset.range n, X i ω) / √(n : ℝ) := by
  set σ : ℝ := √(Var[X 0; μ]) with hσ
  have hσpos : 0 < σ := Real.sqrt_pos.2 hVar
  let Y : ℕ → Ω → ℝ := fun n ω ↦ σ⁻¹ * X n ω
  have hYmeas : ∀ n, Measurable (Y n) := fun n ↦ (hMeas n).const_mul _
  have hYindep : iIndepFun Y μ :=
    hIndep.comp (fun _ x ↦ σ⁻¹ * x) (fun _ ↦ measurable_id.const_mul _)
  have hYident : ∀ i, IdentDistrib (Y i) (Y 0) μ μ :=
    fun i ↦ (hIdent i).comp (measurable_id.const_mul σ⁻¹)
  have hYmemLp : MemLp (Y 0) 2 μ := hMemLp.const_mul σ⁻¹
  have hYmean : μ[Y 0] = 0 := by
    simp only [Y, integral_const_mul, hMean, mul_zero]
  have hYvar : Var[Y 0; μ] = 1 := by
    simp only [Y]
    rw [variance_const_mul, inv_pow, hσ, Real.sq_sqrt hVar.le, inv_mul_cancel₀ hVar.ne']
  have hLIL :=
    MathlibExt.Probability.LawIteratedLogarithmWanted.law_of_the_iterated_logarithm_of_memLp
      Y hYmeas hYindep hYident hYmemLp hYmean hYvar
  filter_upwards [hLIL] with ω hω z
  refine (Real.frequently_lt_div_sqrt_of_limsup_div_sqrt_two_mul_log_log_eq_one hω.1
    (σ⁻¹ * z)).mono fun n hn ↦ ?_
  have hsum : ∑ i ∈ Finset.range n, Y i ω = σ⁻¹ * ∑ i ∈ Finset.range n, X i ω := by
    simp only [Y, Finset.mul_sum]
  rw [hsum, mul_div_assoc] at hn
  exact (mul_lt_mul_iff_of_pos_left (inv_pos.2 hσpos)).1 hn

/--
**A repeated one-sided significance test rejects with probability one.** Let $X_0, X_1, \dots$
be independent, identically distributed, measurable real random variables on a probability space
with $\mathbb{E}[X_0^2] < \infty$, $\mathbb{E}[X_0] = 0$ and $\operatorname{Var}(X_0) > 0$, and
let $S_n = X_0 + \dots + X_{n-1}$. Then for every real $z$, the event that $z < S_n / \sqrt{n}$
for some $n \ge 1$ has probability $1$.

Source: H. Robbins, Some aspects of the sequential design of experiments, Bull. Amer. Math. Soc.
58(5) (1952), 527–535; read in the Project Euclid copy
<https://projecteuclid.org/journals/bulletin-of-the-american-mathematical-society/volume-58/issue-5/Some-aspects-of-the-sequential-design-of-experiments/bams/1183517370.pdf>,
Section 4, p. 534 (states, as a consequence of the law of the iterated logarithm, for
independent normal observations with mean $0$ and variance $1$, that an experimenter who samples
until $S_n > a n^{1/2}$ is sure to reach such an $n$, with probability $1$, however large the
constant $a$); the source does not state the case of other laws or variances.
-/
theorem measure_exists_lt_sum_div_sqrt_eq_one
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℝ) (hMeas : ∀ n, Measurable (X n)) (hIndep : iIndepFun X μ)
    (hIdent : ∀ i, IdentDistrib (X i) (X 0) μ μ) (hMemLp : MemLp (X 0) 2 μ)
    (hMean : μ[X 0] = 0) (hVar : 0 < Var[X 0; μ]) (z : ℝ) :
    μ {ω | ∃ n, 1 ≤ n ∧ z < (∑ i ∈ Finset.range n, X i ω) / √(n : ℝ)} = 1 := by
  have hae : ∀ᵐ ω ∂μ, ∃ n, 1 ≤ n ∧ z < (∑ i ∈ Finset.range n, X i ω) / √(n : ℝ) := by
    filter_upwards [ae_forall_frequently_lt_sum_div_sqrt X hMeas hIndep hIdent hMemLp hMean hVar]
      with ω hω
    obtain ⟨n, hn, hn1⟩ := ((hω z).and_eventually (eventually_ge_atTop 1)).exists
    exact ⟨n, hn1, hn⟩
  rw [measure_congr (ae_eq_univ.2 (ae_iff.1 hae)), measure_univ]

end ProbabilityTheory
