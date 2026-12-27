/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Pi.Chudnovsky
public import MathlibExt.Analysis.SpecialFunctions.GeneralizedHypergeometric
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The hypergeometric series behind Chudnovsky's formula

Mathlib's `chudnovskySum` is
$$
\frac{12}{640320^{3/2}} \sum_{n \ge 0}
  \frac{(-1)^n (6n)!\,(13591409 + 545140134 n)}{(3n)!\,(n!)^3\,640320^{3n}}.
$$
Write $c_n = (6n)!/((3n)!\,(n!)^3)$, an integer, and
$F(w) = \sum_{n \ge 0} c_n w^n$. Since
$c_n = 1728^n (1/6)_n (1/2)_n (5/6)_n / (n!)^3$, the function $F$ is
${}_3F_2(1/6, 1/2, 5/6; 1, 1; 1728 w)$, a power series of radius $1/1728$. At
$w_0 = -1/640320^3$ the series in `chudnovskySum` is $13591409\,F(w_0) + 545140134\,w_0 F'(w_0)$.

## Main results

* `chudnovskyCoeff_eq_pochhammer`: the rising-factorial form of $c_n$.
* `radius_chudnovskyPowerSeries`, `hasFPowerSeriesOnBall_chudnovskyF`: $F$ is the sum of a
  power series of radius exactly $1/1728$, over `ℝ` or `ℂ`.
* `hasDerivAt_chudnovskyF`: termwise differentiation on the disc $|w| < 1/1728$.
* `chudnovskySum_eq`: `chudnovskySum` through $F$ and $F'$ at $w_0$.
* `chudnovsky_tail_bound`, `abs_chudnovskySum_sub_lt`: a geometric tail bound and a rational
  enclosure of `chudnovskySum` to within $10^{-30}$.

## References

* D. V. Chudnovsky and G. V. Chudnovsky, *Approximations and complex multiplication according
  to Ramanujan*, in *Ramanujan Revisited* (Academic Press, 1988).
* J. Guillera, *Proof of Chudnovskys' series for 1/π*, arXiv:2003.06668.
-/

namespace MathlibExt.Analysis.Ramanujan.Chudnovsky

open MetaMathlibExt.GeneralizedHypergeometric

/-! ### The coefficients -/

/-- **The Chudnovsky coefficient.** For $n \ge 0$, $c_n = (6n)!/((3n)!\,(n!)^3)$. The division
is exact (`chudnovskyCoeff_mul`). -/
@[expose] public def chudnovskyCoeff (n : ℕ) : ℕ :=
  (6 * n).factorial / ((3 * n).factorial * n.factorial ^ 3)

-- `(6n)! = C(6n,3n) C(3n,n) C(2n,n) (3n)! (n!)³`.
private lemma factorial_eq_choose_mul (n : ℕ) :
    (6 * n).factorial = (6 * n).choose (3 * n) * (3 * n).choose n * (2 * n).choose n *
      ((3 * n).factorial * n.factorial ^ 3) := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (show 3 * n ≤ 6 * n by omega)
  have h2 := Nat.choose_mul_factorial_mul_factorial (show n ≤ 3 * n by omega)
  have h3 := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
  rw [show 6 * n - 3 * n = 3 * n by omega] at h1
  rw [show 3 * n - n = 2 * n by omega] at h2
  rw [show 2 * n - n = n by omega] at h3
  rw [← h1]
  nth_rewrite 2 [← h2]
  rw [← h3]
  ring

/-- **The Chudnovsky coefficient is a factorial quotient.** For $n \ge 0$,
$c_n \cdot (3n)!\,(n!)^3 = (6n)!$. -/
public theorem chudnovskyCoeff_mul (n : ℕ) :
    chudnovskyCoeff n * ((3 * n).factorial * n.factorial ^ 3) = (6 * n).factorial := by
  rw [chudnovskyCoeff, factorial_eq_choose_mul, Nat.mul_div_cancel _ (by positivity)]

/-- **Positivity of the Chudnovsky coefficients.** For $n \ge 0$, $c_n > 0$. -/
public theorem chudnovskyCoeff_pos (n : ℕ) : 0 < chudnovskyCoeff n := by
  have h := chudnovskyCoeff_mul n
  rcases Nat.eq_zero_or_pos (chudnovskyCoeff n) with h0 | h0
  · rw [h0, zero_mul] at h
    exact absurd h.symm (Nat.factorial_ne_zero _)
  · exact h0

/-- **The Chudnovsky coefficient in a field.** In a field $K$ of characteristic zero,
$c_n = (6n)!/((3n)!\,(n!)^3)$. -/
public theorem cast_chudnovskyCoeff {K : Type*} [Field K] [CharZero K] (n : ℕ) :
    (chudnovskyCoeff n : K) =
      (6 * n).factorial / ((3 * n).factorial * (n.factorial : K) ^ 3) := by
  have h3 : ((3 * n).factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h1 : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [eq_div_iff (by simp [h3, h1]), ← chudnovskyCoeff_mul]
  push_cast
  ring

private lemma factorial_six_succ (n : ℕ) :
    (6 * (n + 1)).factorial =
      (6 * n + 6) * (6 * n + 5) * (6 * n + 4) * (6 * n + 3) * (6 * n + 2) * (6 * n + 1) *
        (6 * n).factorial := by
  rw [show 6 * (n + 1) = 6 * n + 1 + 1 + 1 + 1 + 1 + 1 by omega]
  simp only [Nat.factorial_succ]
  ring

private lemma factorial_three_succ (n : ℕ) :
    (3 * (n + 1)).factorial = (3 * n + 3) * (3 * n + 2) * (3 * n + 1) * (3 * n).factorial := by
  rw [show 3 * (n + 1) = 3 * n + 1 + 1 + 1 by omega]
  simp only [Nat.factorial_succ]
  ring

/-- **The ratio of consecutive Chudnovsky coefficients.** For $n \ge 0$,
$c_{n+1}(n+1)^3 = 8(6n+1)(6n+3)(6n+5)\,c_n$, that is,
$c_{n+1}(n+1)^3 = 1728\,(n+1/6)(n+1/2)(n+5/6)\,c_n$. -/
public theorem chudnovskyCoeff_succ_mul (n : ℕ) :
    chudnovskyCoeff (n + 1) * (n + 1) ^ 3 =
      8 * (6 * n + 1) * (6 * n + 3) * (6 * n + 5) * chudnovskyCoeff n := by
  have h0 := chudnovskyCoeff_mul n
  have h1 := chudnovskyCoeff_mul (n + 1)
  rw [factorial_six_succ, factorial_three_succ, Nat.factorial_succ] at h1
  have hpos :
      0 < (3 * n + 3) * (3 * n + 2) * (3 * n + 1) * ((3 * n).factorial * n.factorial ^ 3) := by
    positivity
  apply Nat.eq_of_mul_eq_mul_right hpos
  rw [← h0] at h1
  linear_combination h1

/-- **Growth of the Chudnovsky coefficients.** For $n \ge 0$, $c_n \le 1728^n$. -/
public theorem chudnovskyCoeff_le (n : ℕ) : chudnovskyCoeff n ≤ 1728 ^ n := by
  induction n with
  | zero => simp [chudnovskyCoeff]
  | succ n ih =>
    have h := chudnovskyCoeff_succ_mul n
    have hp : 0 < (n + 1) ^ 3 := by positivity
    refine Nat.le_of_mul_le_mul_right ?_ hp
    rw [h, pow_succ]
    have : 8 * (6 * n + 1) * (6 * n + 3) * (6 * n + 5) ≤ 1728 * (n + 1) ^ 3 := by
      ring_nf
      omega
    calc 8 * (6 * n + 1) * (6 * n + 3) * (6 * n + 5) * chudnovskyCoeff n
        ≤ 1728 * (n + 1) ^ 3 * 1728 ^ n := Nat.mul_le_mul this ih
      _ = _ := by ring

/-- **The Chudnovsky coefficient through rising factorials.** In a field $K$ of characteristic
zero, for $n \ge 0$,
$$
c_n = 1728^n\,\frac{(1/6)_n\,(1/2)_n\,(5/6)_n}{(n!)^3},
$$
where $(a)_n$ is the rising factorial, with $(a)_0 = 1$. -/
public theorem chudnovskyCoeff_eq_pochhammer {K : Type*} [Field K] [CharZero K] (n : ℕ) :
    (chudnovskyCoeff n : K) = 1728 ^ n * ((ascPochhammer K n).eval (1 / 6) *
      (ascPochhammer K n).eval (1 / 2) * (ascPochhammer K n).eval (5 / 6)) /
        (n.factorial : K) ^ 3 := by
  induction n with
  | zero => simp [chudnovskyCoeff]
  | succ n ih =>
    have h : (chudnovskyCoeff (n + 1) : K) * ((n : K) + 1) ^ 3 =
        8 * (6 * n + 1) * (6 * n + 3) * (6 * n + 5) * chudnovskyCoeff n := by
      exact_mod_cast chudnovskyCoeff_succ_mul n
    have hn : ((n : K) + 1) ≠ 0 := Nat.cast_add_one_ne_zero n
    have hf : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [← eq_div_iff (pow_ne_zero 3 hn), ih] at h
    rw [h]
    simp only [ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    field_simp
    ring

/-- **The Chudnovsky coefficient as a hypergeometric coefficient.** In a field $K$ of
characteristic zero, for $n \ge 0$, $c_n = 1728^n\,a_n$, where $a_n$ is the coefficient of $z^n$
in ${}_3F_2(1/6, 1/2, 5/6; 1, 1; z)$ (upper parameters $\{1/6, 1/2, 5/6\}$, lower parameters
$\{1, 1\}$). -/
public theorem chudnovskyCoeff_eq_generalizedHypergeometricCoefficient
    {K : Type*} [Field K] [CharZero K] (n : ℕ) :
    (chudnovskyCoeff n : K) = 1728 ^ n *
      generalizedHypergeometricCoefficient ({1 / 6, 1 / 2, 5 / 6} : Multiset K)
        ({1, 1} : Multiset K) n := by
  have h1 : (ascPochhammer K n).eval (1 : K) = n.factorial := ascPochhammer_eval_one K n
  have hn : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [chudnovskyCoeff_eq_pochhammer]
  simp only [generalizedHypergeometricCoefficient, Multiset.insert_eq_cons, Multiset.map_cons,
    Multiset.map_singleton, Multiset.prod_cons, Multiset.prod_singleton, h1]
  field_simp

/-! ### The generating function -/

section Series

variable {𝕜 : Type*} [RCLike 𝕜]

variable (𝕜) in
/-- **The Chudnovsky power series.** Over $\mathbb{K} = \mathbb{R}$ or $\mathbb{C}$, the formal
power series $\sum_{n \ge 0} c_n w^n$ with $c_n = (6n)!/((3n)!\,(n!)^3)$. -/
@[expose] public noncomputable def chudnovskyPowerSeries : FormalMultilinearSeries 𝕜 𝕜 𝕜 :=
  FormalMultilinearSeries.ofScalars 𝕜 fun n => (chudnovskyCoeff n : 𝕜)

/-- **The Chudnovsky generating function.** Over $\mathbb{K} = \mathbb{R}$ or $\mathbb{C}$,
$F(w) = \sum_{n \ge 0} c_n w^n$ with $c_n = (6n)!/((3n)!\,(n!)^3)$; it equals
${}_3F_2(1/6, 1/2, 5/6; 1, 1; 1728 w)$ (`chudnovskyF_eq_generalizedHypergeometricSeries_sum`).
The series converges for $|w| < 1/1728$ (`hasSum_chudnovskyF`). -/
@[expose] public noncomputable def chudnovskyF (w : 𝕜) : 𝕜 :=
  ∑' n : ℕ, (chudnovskyCoeff n : 𝕜) * w ^ n

-- `|c_{n+1}| / |c_n| = 8 (6n+1)(6n+3)(6n+5)/(n+1)³ → 1728`.
private lemma ratio_tendsto :
    Filter.Tendsto (fun n : ℕ => ‖(chudnovskyCoeff n.succ : 𝕜)‖ / ‖(chudnovskyCoeff n : 𝕜)‖)
      Filter.atTop (nhds ((1728 : NNReal) : ℝ)) := by
  have hu : Filter.Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h6 : Filter.Tendsto (fun _ : ℕ => (6 : ℝ)) Filter.atTop (nhds 6) := tendsto_const_nhds
  have h := ((h6.sub (hu.const_mul 5)).mul (h6.sub (hu.const_mul 3))).mul (h6.sub hu)
    |>.const_mul 8
  norm_num at h
  refine h.congr fun n => ?_
  have hpos : (0 : ℝ) < chudnovskyCoeff n := by exact_mod_cast chudnovskyCoeff_pos n
  rw [RCLike.norm_natCast, RCLike.norm_natCast, eq_div_iff hpos.ne']
  have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hc : (chudnovskyCoeff (n + 1) : ℝ) * ((n : ℝ) + 1) ^ 3 =
      8 * (6 * n + 1) * (6 * n + 3) * (6 * n + 5) * chudnovskyCoeff n := by
    exact_mod_cast chudnovskyCoeff_succ_mul n
  rw [← eq_div_iff (pow_ne_zero 3 hn)] at hc
  rw [Nat.succ_eq_add_one, hc]
  field_simp
  ring

/-- **Radius of the Chudnovsky power series.** The power series $\sum_{n \ge 0} c_n w^n$ has
radius of convergence exactly $1/1728$. -/
public theorem radius_chudnovskyPowerSeries :
    (chudnovskyPowerSeries 𝕜).radius = (1728 : ENNReal)⁻¹ := by
  rw [chudnovskyPowerSeries,
    FormalMultilinearSeries.ofScalars_radius_eq_inv_of_tendsto 𝕜 _ (by norm_num) ratio_tendsto,
    ENNReal.coe_inv (by norm_num)]
  rfl

private lemma norm_term_le (n : ℕ) (w : 𝕜) :
    ‖(chudnovskyCoeff n : 𝕜) * w ^ n‖ ≤ (1728 * ‖w‖) ^ n := by
  rw [norm_mul, norm_pow, RCLike.norm_natCast, mul_pow]
  gcongr
  exact_mod_cast chudnovskyCoeff_le n

/-- **Absolute convergence of the Chudnovsky series.** If $|w| < 1/1728$, then
$\sum_{n \ge 0} |c_n w^n|$ converges. -/
public theorem summable_norm_chudnovskyF {w : 𝕜} (hw : ‖w‖ < 1728⁻¹) :
    Summable fun n : ℕ => ‖(chudnovskyCoeff n : 𝕜) * w ^ n‖ := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => norm_term_le n w)
    (summable_geometric_of_lt_one (by positivity) ?_)
  have h : (1728 : ℝ)⁻¹ = 1 / 1728 := by norm_num
  linarith

/-- **The Chudnovsky series converges to $F$.** If $|w| < 1/1728$, then
$\sum_{n \ge 0} c_n w^n = F(w)$. -/
public theorem hasSum_chudnovskyF {w : 𝕜} (hw : ‖w‖ < 1728⁻¹) :
    HasSum (fun n : ℕ => (chudnovskyCoeff n : 𝕜) * w ^ n) (chudnovskyF w) :=
  (summable_norm_chudnovskyF hw).of_norm.hasSum

/-- **$F$ is the sum of the Chudnovsky power series.** -/
public theorem chudnovskyPowerSeries_sum : (chudnovskyPowerSeries 𝕜).sum = chudnovskyF := by
  funext w
  simp only [FormalMultilinearSeries.sum, chudnovskyPowerSeries,
    FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, chudnovskyF]

/-- **$F$ has a power series expansion on the disc of radius $1/1728$.** -/
public theorem hasFPowerSeriesOnBall_chudnovskyF :
    HasFPowerSeriesOnBall chudnovskyF (chudnovskyPowerSeries 𝕜) 0 (1728 : ENNReal)⁻¹ := by
  have h := (chudnovskyPowerSeries 𝕜).hasFPowerSeriesOnBall
    (by rw [radius_chudnovskyPowerSeries]; norm_num)
  rwa [radius_chudnovskyPowerSeries, chudnovskyPowerSeries_sum] at h

/-- **$F$ is analytic at each point of its disc.** If $|w| < 1/1728$, then $F$ is analytic
at $w$. -/
public theorem analyticAt_chudnovskyF {w : 𝕜} (hw : ‖w‖ < 1728⁻¹) :
    AnalyticAt 𝕜 chudnovskyF w := by
  refine hasFPowerSeriesOnBall_chudnovskyF.analyticAt_of_mem ?_
  rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm,
    show (1728 : ENNReal)⁻¹ = ENNReal.ofReal 1728⁻¹ by
      rw [ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num]
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 hw

/-- **$F$ is analytic on its disc.** $F$ is analytic on the open disc $|w| < 1/1728$. -/
public theorem analyticOnNhd_chudnovskyF :
    AnalyticOnNhd 𝕜 chudnovskyF (Metric.ball (0 : 𝕜) 1728⁻¹) :=
  fun _ hw => analyticAt_chudnovskyF (by simpa using hw)

-- The termwise derivative `c_n n y^(n-1)` is bounded on `‖y‖ < r` by a summable majorant.
private lemma norm_dterm_le {r : ℝ} (hr : 0 < r) {y : 𝕜} (hy : ‖y‖ < r) (n : ℕ) :
    ‖(chudnovskyCoeff n : 𝕜) * ((n : 𝕜) * y ^ (n - 1))‖ ≤ r⁻¹ * ((n : ℝ) * (1728 * r) ^ n) := by
  cases n with
  | zero => simp
  | succ k =>
    rw [norm_mul, norm_mul, norm_pow, RCLike.norm_natCast, RCLike.norm_natCast, Nat.add_sub_cancel]
    have hc : (chudnovskyCoeff (k + 1) : ℝ) ≤ 1728 ^ (k + 1) := by
      exact_mod_cast chudnovskyCoeff_le _
    calc (chudnovskyCoeff (k + 1) : ℝ) * (((k + 1 : ℕ) : ℝ) * ‖y‖ ^ k)
        ≤ 1728 ^ (k + 1) * (((k + 1 : ℕ) : ℝ) * r ^ k) := by gcongr
      _ = _ := by field_simp; ring

private lemma hasDerivAt_aux {w : 𝕜} (hw : ‖w‖ < 1728⁻¹) :
    HasDerivAt chudnovskyF (∑' n : ℕ, (chudnovskyCoeff n : 𝕜) * ((n : 𝕜) * w ^ (n - 1))) w ∧
      Summable fun n : ℕ => (chudnovskyCoeff n : 𝕜) * ((n : 𝕜) * w ^ (n - 1)) := by
  obtain ⟨r, hwr, hr⟩ : ∃ r : ℝ, ‖w‖ < r ∧ r < 1728⁻¹ :=
    ⟨(‖w‖ + 1728⁻¹) / 2, by linarith, by linarith⟩
  have hr0 : 0 < r := (norm_nonneg w).trans_lt hwr
  have hr1 : ‖(1728 * r : ℝ)‖ < 1 := by
    have h : (1728 : ℝ)⁻¹ = 1 / 1728 := by norm_num
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    linarith
  have hu : Summable fun n : ℕ => r⁻¹ * ((n : ℝ) * (1728 * r) ^ n) :=
    (hasSum_coe_mul_geometric_of_norm_lt_one hr1).summable.mul_left _
  have hwball : w ∈ Metric.ball (0 : 𝕜) r := by simpa using hwr
  refine ⟨hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball (0 : 𝕜) r).isPreconnected (fun n y _ => (hasDerivAt_pow n y).const_mul _)
    (fun n y hy => norm_dterm_le hr0 (by simpa using hy) n) hwball
    (hasSum_chudnovskyF hw).summable hwball, ?_⟩
  exact Summable.of_norm_bounded hu (fun n => norm_dterm_le hr0 hwr n)

private lemma tsum_dterm_eq {w : 𝕜}
    (hs : Summable fun n : ℕ => (chudnovskyCoeff n : 𝕜) * ((n : 𝕜) * w ^ (n - 1))) :
    ∑' n : ℕ, (chudnovskyCoeff n : 𝕜) * ((n : 𝕜) * w ^ (n - 1)) =
      ∑' n : ℕ, ((n : 𝕜) + 1) * chudnovskyCoeff (n + 1) * w ^ n := by
  rw [hs.tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add, Nat.add_sub_cancel, Nat.cast_add,
    Nat.cast_one]
  exact tsum_congr fun n => by ring

/-- **Termwise differentiation of $F$.** If $|w| < 1/1728$, then $F$ has derivative
$\sum_{n \ge 0} (n+1)\,c_{n+1} w^n$ at $w$. -/
public theorem hasDerivAt_chudnovskyF {w : 𝕜} (hw : ‖w‖ < 1728⁻¹) :
    HasDerivAt chudnovskyF (∑' n : ℕ, ((n : 𝕜) + 1) * chudnovskyCoeff (n + 1) * w ^ n) w := by
  obtain ⟨h, hs⟩ := hasDerivAt_aux hw
  rwa [tsum_dterm_eq hs] at h

/-- **The derivative of $F$.** If $|w| < 1/1728$, then
$F'(w) = \sum_{n \ge 0} (n+1)\,c_{n+1} w^n$. -/
public theorem deriv_chudnovskyF {w : 𝕜} (hw : ‖w‖ < 1728⁻¹) :
    deriv chudnovskyF w = ∑' n : ℕ, ((n : 𝕜) + 1) * chudnovskyCoeff (n + 1) * w ^ n :=
  (hasDerivAt_chudnovskyF hw).deriv

/-- **The Euler operator on $F$.** If $|w| < 1/1728$, then
$\sum_{n \ge 0} n\,c_n w^n = w\,F'(w)$. -/
public theorem hasSum_mul_deriv_chudnovskyF {w : 𝕜} (hw : ‖w‖ < 1728⁻¹) :
    HasSum (fun n : ℕ => (n : 𝕜) * chudnovskyCoeff n * w ^ n) (w * deriv chudnovskyF w) := by
  obtain ⟨h, hs⟩ := hasDerivAt_aux hw
  rw [h.deriv]
  refine (hs.hasSum.mul_left w).congr_fun fun n => ?_
  rcases n with _ | n
  · simp
  · simp [pow_succ]
    ring

/-- **Linear weights on the Chudnovsky series.** If $|w| < 1/1728$, then for all $a, b$,
$\sum_{n \ge 0} (a + b n)\,c_n w^n = a\,F(w) + b\,w\,F'(w)$. -/
public theorem hasSum_linear_chudnovskyF {w : 𝕜} (hw : ‖w‖ < 1728⁻¹) (a b : 𝕜) :
    HasSum (fun n : ℕ => (a + b * n) * chudnovskyCoeff n * w ^ n)
      (a * chudnovskyF w + b * (w * deriv chudnovskyF w)) := by
  refine (((hasSum_chudnovskyF hw).mul_left a).add
    ((hasSum_mul_deriv_chudnovskyF hw).mul_left b)).congr_fun fun n => ?_
  ring

/-- **$F$ as a generalized hypergeometric function.** For every $w$,
$F(w) = {}_3F_2(1/6, 1/2, 5/6; 1, 1; 1728 w)$, the sum of the generalized hypergeometric series
with upper parameters $\{1/6, 1/2, 5/6\}$ and lower parameters $\{1, 1\}$. -/
public theorem chudnovskyF_eq_generalizedHypergeometricSeries_sum (w : 𝕜) :
    chudnovskyF w = (generalizedHypergeometricSeries (A := 𝕜)
      ({1 / 6, 1 / 2, 5 / 6} : Multiset ℝ) ({1, 1} : Multiset ℝ)).sum (1728 * w) := by
  simp only [FormalMultilinearSeries.sum, generalizedHypergeometricSeries_apply_eq, chudnovskyF,
    RCLike.real_smul_eq_coe_mul]
  refine tsum_congr fun n => ?_
  rw [← RCLike.ofReal_natCast, chudnovskyCoeff_eq_generalizedHypergeometricCoefficient,
    RCLike.ofReal_mul, RCLike.ofReal_pow, mul_pow]
  push_cast
  ring

end Series

/-! ### Chudnovsky's series through $F$ -/

private lemma chudnovskyTerm_eq (n : ℕ) :
    (chudnovskyTerm n : ℝ) =
      (13591409 + 545140134 * (n : ℝ)) * chudnovskyCoeff n * (-1 / 640320 ^ 3) ^ n := by
  rw [cast_chudnovskyCoeff, chudnovskyTerm, chudnovskyNum, chudnovskyDenom]
  push_cast
  rw [div_pow, ← pow_mul]
  field_simp
  ring

/-- **Chudnovsky's series through $F$ and $F'$.** Let $w_0 = -1/640320^3$. The terms of
Chudnovsky's series sum to $13591409\,F(w_0) + 545140134\,w_0 F'(w_0)$. -/
public theorem hasSum_chudnovskyTerm :
    HasSum (fun n : ℕ => (chudnovskyTerm n : ℝ))
      (13591409 * chudnovskyF (-1 / 640320 ^ 3 : ℝ) +
        545140134 * ((-1 / 640320 ^ 3 : ℝ) * deriv chudnovskyF (-1 / 640320 ^ 3 : ℝ))) := by
  have hw : ‖(-1 / 640320 ^ 3 : ℝ)‖ < 1728⁻¹ := by norm_num [Real.norm_eq_abs, abs_div]
  refine (hasSum_linear_chudnovskyF hw 13591409 545140134).congr_fun fun n => ?_
  rw [chudnovskyTerm_eq]

/-- **Chudnovsky's series converges.** -/
public theorem summable_chudnovskyTerm : Summable fun n : ℕ => (chudnovskyTerm n : ℝ) :=
  hasSum_chudnovskyTerm.summable

/-- **`chudnovskySum` through $F$ and $F'$.** Let $w_0 = -1/640320^3$. Then
$$
\mathtt{chudnovskySum} = \frac{12}{640320^{3/2}}
  \bigl(13591409\,F(w_0) + 545140134\,w_0 F'(w_0)\bigr).
$$ -/
public theorem chudnovskySum_eq :
    chudnovskySum = 12 / (640320 : ℝ) ^ (3 / 2 : ℝ) *
      (13591409 * chudnovskyF (-1 / 640320 ^ 3 : ℝ) +
        545140134 * ((-1 / 640320 ^ 3 : ℝ) * deriv chudnovskyF (-1 / 640320 ^ 3 : ℝ))) := by
  rw [chudnovskySum, hasSum_chudnovskyTerm.tsum_eq]

/-! ### Numerical bounds -/

/-- **A termwise bound for Chudnovsky's series.** For $n \ge 0$, the $n$-th term $t_n$ of
Chudnovsky's series satisfies $|t_n| \le (13591409 + 545140134 n)\,(1728/640320^3)^n$. -/
public theorem abs_chudnovskyTerm_le (n : ℕ) :
    |(chudnovskyTerm n : ℝ)| ≤ (13591409 + 545140134 * (n : ℝ)) * (1728 / 640320 ^ 3) ^ n := by
  have hc : (chudnovskyCoeff n : ℝ) ≤ 1728 ^ n := by exact_mod_cast chudnovskyCoeff_le n
  rw [chudnovskyTerm_eq, abs_mul, abs_mul, abs_pow, abs_of_pos (by positivity), Nat.abs_cast,
    show |(-1 / 640320 ^ 3 : ℝ)| = 1 / 640320 ^ 3 by norm_num [abs_div],
    show (1728 / 640320 ^ 3 : ℝ) = 1728 * (1 / 640320 ^ 3) by ring, mul_pow, ← mul_assoc]
  gcongr

/-- **The tail of Chudnovsky's series.** Let $t_n$ be the $n$-th term of Chudnovsky's series
and $q = 1728/640320^3$. After the first $N$ terms,
$$
\left|\sum_{n=N}^{\infty} t_n\right| \le
  q^N\left(\frac{13591409 + 545140134 N}{1-q} + \frac{545140134\,q}{(1-q)^2}\right).
$$ -/
public theorem chudnovsky_tail_bound (N : ℕ) :
    let q : ℝ := 1728 / 640320 ^ 3
    |∑' n : ℕ, (chudnovskyTerm (n + N) : ℝ)| ≤
      q ^ N * ((13591409 + 545140134 * (N : ℝ)) / (1 - q) + 545140134 * q / (1 - q) ^ 2) := by
  intro q
  have hq : ‖q‖ < 1 := by norm_num [q, Real.norm_eq_abs]
  have hg := (hasSum_geometric_of_norm_lt_one hq).mul_left (13591409 + 545140134 * (N : ℝ))
  have hn := (hasSum_coe_mul_geometric_of_norm_lt_one hq).mul_left 545140134
  have h := (hg.add hn).mul_left (q ^ N)
  have hbound (n : ℕ) : ‖(chudnovskyTerm (n + N) : ℝ)‖ ≤
      q ^ N * ((13591409 + 545140134 * (N : ℝ)) * q ^ n + 545140134 * ((n : ℝ) * q ^ n)) := by
    rw [Real.norm_eq_abs]
    apply (abs_chudnovskyTerm_le (n + N)).trans_eq
    rw [pow_add, Nat.cast_add]
    ring
  have hs : Summable fun n : ℕ => ‖(chudnovskyTerm (n + N) : ℝ)‖ :=
    .of_nonneg_of_le (fun _ => norm_nonneg _) hbound h.summable
  rw [← Real.norm_eq_abs]
  calc _ ≤ ∑' n : ℕ, ‖(chudnovskyTerm (n + N) : ℝ)‖ := norm_tsum_le_tsum_norm hs
    _ ≤ _ := (hs.tsum_le_tsum hbound h.summable).trans_eq (h.tsum_eq.trans (by ring))

/-- **The scaling constant of Chudnovsky's formula.** $640320^{3/2} = 640320\sqrt{640320}$. -/
public theorem rpow_640320_three_halves :
    (640320 : ℝ) ^ (3 / 2 : ℝ) = 640320 * √640320 := by
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num), Real.rpow_one,
    Real.sqrt_eq_rpow]

private lemma partial_sum_three : ∑ i ∈ Finset.range 3, (chudnovskyTerm i : ℝ) =
    13591409 - 558731543 / 2187811772006400 +
      84998119129 / 63820271329730452995755212800000 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [chudnovskyTerm, chudnovskyNum, chudnovskyDenom, Nat.factorial]

/-- **A rational enclosure of `chudnovskySum`.** `chudnovskySum` lies within $10^{-30}$ of
$0.318309886183790671537767526745$. -/
public theorem abs_chudnovskySum_sub_lt :
    |chudnovskySum - 318309886183790671537767526745 / 10 ^ 30| < 1 / 10 ^ 30 := by
  have htail : |∑' n : ℕ, (chudnovskyTerm (n + 3) : ℝ)| ≤ 1 / 10 ^ 33 :=
    (chudnovsky_tail_bound 3).trans (by norm_num)
  obtain ⟨hl, hu⟩ := abs_le.mp htail
  have hT := summable_chudnovskyTerm.sum_add_tsum_nat_add 3
  rw [partial_sum_three] at hT
  have ha : (800199975006248047558337503010862 / 10 ^ 30 : ℝ) ≤ √640320 :=
    (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  have hb : √640320 ≤ (800199975006248047558337503010863 / 10 ^ 30 : ℝ) :=
    (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
  have hs : 0 < √(640320 : ℝ) := by positivity
  rw [chudnovskySum, rpow_640320_three_halves, ← hT]
  set t := ∑' n : ℕ, (chudnovskyTerm (n + 3) : ℝ)
  set P : ℝ := 13591409 - 558731543 / 2187811772006400 +
    84998119129 / 63820271329730452995755212800000 with hP
  have hP0 : 1 / 10 ^ 33 ≤ P := by norm_num [hP]
  clear_value t P
  have k1 : 12 / (640320 * √640320) ≤
      12 / (640320 * (800199975006248047558337503010862 / 10 ^ 30 : ℝ)) := by gcongr
  have k2 : 12 / (640320 * (800199975006248047558337503010863 / 10 ^ 30 : ℝ)) ≤
      12 / (640320 * √640320) := by gcongr
  have up := mul_le_mul k1 (show P + t ≤ P + 1 / 10 ^ 33 by linarith) (by linarith)
    (by positivity)
  have lo := mul_le_mul k2 (show P - 1 / 10 ^ 33 ≤ P + t by linarith) (by linarith)
    (by positivity)
  have n1 : 12 / (640320 * (800199975006248047558337503010862 / 10 ^ 30 : ℝ)) *
      (P + 1 / 10 ^ 33) < 318309886183790671537767526745 / 10 ^ 30 + 1 / 10 ^ 30 := by
    norm_num [hP]
  have n2 : 318309886183790671537767526745 / 10 ^ 30 - 1 / 10 ^ 30 <
      12 / (640320 * (800199975006248047558337503010863 / 10 ^ 30 : ℝ)) *
        (P - 1 / 10 ^ 33) := by
    norm_num [hP]
  rw [abs_sub_lt_iff]
  constructor <;> linarith

end MathlibExt.Analysis.Ramanujan.Chudnovsky
