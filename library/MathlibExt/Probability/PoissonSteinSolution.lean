/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Poisson.Basic
public import MathlibExt.Probability.Distributions.PoissonGamma
public import MathlibExt.Probability.Statistics.PoissonLikelihood

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Stirling
import MathlibExt.Probability.Statistics.PoissonRateMLE

/-!
# The solution of the Poisson Stein equation and its size

For a mean `r > 0` and a function `u : ℕ → ℝ`, the Poisson Stein equation asks for `f : ℕ → ℝ`
with `r f(x + 1) - x f(x) = u(x) - E u(Z)` for every `x`, where `Z` is Poisson of mean `r`.
Here the weighted mean `E u(Z)` is taken to be zero if its defining series is not summable.
The Poisson weights `w_r(n) = e^{-r} r^n / n!` are the repository's `poissonLik r n`
(`MathlibExt.Probability.Statistics.PoissonLikelihood`), with its positivity, nonnegativity and
recursion lemmas; for `r ≥ 0` they are the masses of `ProbabilityTheory.poissonMeasure`
(`poissonMeasure_real_singleton`). The lower tail `P(Z ≤ k)` is the repository's
`ProbabilityTheory.poissonCDF r k` (`MathlibExt.Probability.Distributions.PoissonGamma`), with
its positivity lemma. This module defines the solution `poissonSteinSolution r u`
with `f(0) = 0`, and for `u` with values in `[0, 1]` it proves `|f| ≤ 1 ∧ 1.4 r^{-1/2}`, the
bound on the size of the solution in Lemma 1 of Arratia, Goldstein and Gordon.

## Main statements

* `succ_mul_poissonLik_succ`, `hasSum_poissonLik`: the weights satisfy
  `(n + 1) w(n + 1) = r w(n)` and sum to `1`, for every real `r`.
* `summable_poissonLik_mul`, `sum_range_poissonLik_mul_mem_Icc`,
  `tsum_poissonLik_mul_nat_add_mem_Icc`: for `u : ℕ → [0, 1]` and `r ≥ 0`, the series
  `∑ w(n) u(n)` converges, and its partial sums and tails lie between `0` and those of the weights
  (`poissonCDF` for the partial sums).
* `Stirling.factorial_le_exp_one_mul_sqrt_mul_div_pow`: the upper Stirling bound
  `n! ≤ e √n (n / e)^n` for `n ≥ 1`.
* `poissonCDF_add_tsum`: the two weight sums add to `1` for every real `r`. They are the
  probabilities `P(Z ≤ k)` and `P(Z > k)` only for `r ≥ 0`.
* `sub_mul_poissonCDF_le`, `sub_mul_tsum_poissonLik_le`: for `Z` Poisson of mean `r ≥ 0`,
  `(r - k) P(Z ≤ k) ≤ r P(Z = k)` and `(k + 1 - r) P(Z > k) ≤ r P(Z = k)`.
* `poissonCDF_mul_tsum_le`: `P(Z ≤ k) P(Z > k) ≤ (1 ∧ 1.4 r^{-1/2}) r P(Z = k)`.
* `poissonSteinSolution_succ`: `f(x + 1) = (∑_{v ≤ x} w(v) u(v) - E u(Z) P(Z ≤ x)) / (r P(Z = x))`.
* `poissonSteinSolution_eq`: the solution satisfies the Stein equation.
* `abs_poissonSteinSolution_le`: `|f| ≤ 1 ∧ 1.4 r^{-1/2}` for `u` with values in `[0, 1]`.

## Implementation notes

The source refers to Barbour and Eagleson (1983) for the proof of its Lemma 1; the argument here
is a different, elementary one. For `0 ≤ u ≤ 1`, the value `r P(Z = x) f(x + 1)` is the sum of
`(u(v) - E u(Z)) P(Z = v)` over `v ≤ x`, which is at most `P(Z ≤ x) P(Z > x)` in absolute value.
That product is at most `r P(Z = x)`, by the two tail inequalities above, and at most
`1.4 √r P(Z = x)` when `r ≥ 1.96`: away from the mean by the same inequalities, and near it by the
upper Stirling bound, which gives `P(Z = x) ≥ 1 / (5.6 √r)`.

## References

* [R. Arratia, L. Goldstein and L. Gordon, *Two Moments Suffice for Poisson Approximations: The
  Chen-Stein Method* (Lemma 1, p. 20)][arratia1989two]
-/

@[expose] public section

open Real Finset
open MathlibExt.Probability.Statistics.PoissonLikelihood
open scoped Nat NNReal

namespace Stirling

/-- **An upper Stirling bound for the factorial.** For every natural number $n \ge 1$,
$n! \le e \sqrt{n} \, (n / e)^n$. -/
theorem factorial_le_exp_one_mul_sqrt_mul_div_pow {n : ℕ} (hn : n ≠ 0) :
    (n ! : ℝ) ≤ exp 1 * √n * (n / exp 1) ^ n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h := Stirling.stirlingSeq'_antitone (Nat.zero_le m)
  simp only [Function.comp_apply, Nat.succ_eq_add_one, zero_add, Stirling.stirlingSeq_one] at h
  rw [Stirling.stirlingSeq] at h
  have hpos : 0 < √(2 * ((m + 1 : ℕ) : ℝ)) * (((m + 1 : ℕ) : ℝ) / exp 1) ^ (m + 1) := by
    positivity
  rw [div_le_iff₀ hpos] at h
  refine h.trans (le_of_eq ?_)
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have : (0 : ℝ) < √2 := by positivity
  field_simp

end Stirling

namespace ProbabilityTheory

section Weights

/-- **Recursion of the Poisson weights, in product form.** For every real number $r$ and every
natural number $n$, the weights $w_r(n) = e^{-r} r^n / n!$ satisfy
$(n + 1) \, w_r(n + 1) = r \, w_r(n)$. -/
theorem succ_mul_poissonLik_succ (r : ℝ) (n : ℕ) :
    ((n : ℝ) + 1) * poissonLik r (n + 1) = r * poissonLik r n := by
  rw [poissonLik_succ]
  field_simp

/-- **The Poisson weights sum to one.** For every real number $r$, including negative ones, the
family of the numbers $e^{-r} r^n / n!$, $n \ge 0$, is summable with sum $1$. -/
theorem hasSum_poissonLik (r : ℝ) : HasSum (poissonLik r) 1 := by
  convert (NormedSpace.expSeries_div_hasSum_exp r).mul_left (exp (-r)) using 1
  · funext n
    rw [poissonLik, mul_div_assoc]
  · simp [← exp_eq_exp_ℝ, ← exp_add]

/-- **The Poisson mean of a function with values in $[0, 1]$ is a convergent series.** For every
real $r \ge 0$ and every function $u$ from the natural numbers to $[0, 1]$, the family of the
numbers $w_r(n) \, u(n)$, $n \ge 0$, where $w_r(n) = e^{-r} r^n / n!$, is summable. -/
theorem summable_poissonLik_mul {r : ℝ} (hr : 0 ≤ r) {u : ℕ → ℝ}
    (hu : ∀ n, u n ∈ Set.Icc (0 : ℝ) 1) : Summable fun n => poissonLik r n * u n :=
  (hasSum_poissonLik r).summable.of_nonneg_of_le
    (fun n => mul_nonneg (poissonLik_nonneg hr n) (hu n).1)
    fun n => mul_le_of_le_one_right (poissonLik_nonneg hr n) (hu n).2

/-- **Partial sums of the Poisson mean of a function with values in $[0, 1]$.** For every real
$r \ge 0$, every function $u$ from the natural numbers to $[0, 1]$ and every natural number $n$,
with $w_r(v) = e^{-r} r^v / v!$ and $F_r(n) = \sum_{v = 0}^{n} w_r(v)$, which is $P(Z \le n)$ for
$Z$ Poisson of mean $r$,

$$0 \le \sum_{v = 0}^{n} w_r(v) \, u(v) \le F_r(n).$$ -/
theorem sum_range_poissonLik_mul_mem_Icc {r : ℝ} (hr : 0 ≤ r) {u : ℕ → ℝ}
    (hu : ∀ n, u n ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    ∑ v ∈ range (n + 1), poissonLik r v * u v ∈ Set.Icc 0 (poissonCDF r n) :=
  ⟨sum_nonneg fun v _ => mul_nonneg (poissonLik_nonneg hr v) (hu v).1,
    sum_le_sum fun v _ => mul_le_of_le_one_right (poissonLik_nonneg hr v) (hu v).2⟩

/-- **Tails of the Poisson mean of a function with values in $[0, 1]$.** For every real $r \ge 0$,
every function $u$ from the natural numbers to $[0, 1]$ and every natural number $n$, with
$w_r(v) = e^{-r} r^v / v!$,

$$0 \le \sum_{v \ge n} w_r(v) \, u(v) \le \sum_{v \ge n} w_r(v).$$ -/
theorem tsum_poissonLik_mul_nat_add_mem_Icc {r : ℝ} (hr : 0 ≤ r) {u : ℕ → ℝ}
    (hu : ∀ n, u n ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    ∑' v, poissonLik r (v + n) * u (v + n) ∈ Set.Icc 0 (∑' v, poissonLik r (v + n)) :=
  ⟨tsum_nonneg fun _ => mul_nonneg (poissonLik_nonneg hr _) (hu _).1,
    Summable.tsum_le_tsum (fun _ => mul_le_of_le_one_right (poissonLik_nonneg hr _) (hu _).2)
      ((summable_nat_add_iff n).2 (summable_poissonLik_mul hr hu))
      ((summable_nat_add_iff n).2 (hasSum_poissonLik r).summable)⟩

end Weights

section Tails

/-- **The two tails of the Poisson law add up to one.** For every real number $r$ and every natural
number $k$, with $w_r(n) = e^{-r} r^n / n!$ and $F_r(k) = \sum_{n = 0}^{k} w_r(n)$,

$$F_r(k) + \sum_{n > k} w_r(n) = 1;$$

for $r \ge 0$ this is $P(Z \le k) + P(Z > k) = 1$ for $Z$ Poisson of mean $r$. -/
theorem poissonCDF_add_tsum (r : ℝ) (k : ℕ) :
    poissonCDF r k + ∑' n, poissonLik r (n + (k + 1)) = 1 := by
  change ∑ n ∈ range (k + 1), poissonLik r n + _ = 1
  rw [(hasSum_poissonLik r).summable.sum_add_tsum_nat_add, (hasSum_poissonLik r).tsum_eq]

/-- `r P(Z ≤ x) = E(Z; Z ≤ x) + r P(Z = x)`. -/
private theorem mul_poissonCDF_eq (r : ℝ) (x : ℕ) :
    r * poissonCDF r x =
      ∑ v ∈ range (x + 1), (v : ℝ) * poissonLik r v + r * poissonLik r x := by
  change r * ∑ v ∈ range (x + 1), poissonLik r v = _
  induction x with
  | zero => simp
  | succ x ih =>
    rw [sum_range_succ, mul_add, ih, sum_range_succ _ (x + 1), ← succ_mul_poissonLik_succ]
    push_cast
    ring

/-- **A lower-tail inequality for the Poisson law.** For every real $r \ge 0$ and every natural
number $k$, with $w_r(n) = e^{-r} r^n / n!$ and $F_r(k) = \sum_{n = 0}^{k} w_r(n)$,
$(r - k) \, F_r(k) \le r \, w_r(k)$; that is, $(r - k) P(Z \le k) \le r P(Z = k)$ for $Z$ Poisson
of mean $r$. -/
theorem sub_mul_poissonCDF_le {r : ℝ} (hr : 0 ≤ r) (k : ℕ) :
    (r - k) * poissonCDF r k ≤ r * poissonLik r k := by
  have h := mul_poissonCDF_eq r k
  have hle : ∑ v ∈ range (k + 1), (v : ℝ) * poissonLik r v ≤ (k : ℝ) * poissonCDF r k := by
    change _ ≤ (k : ℝ) * ∑ v ∈ range (k + 1), poissonLik r v
    rw [mul_sum]
    refine sum_le_sum fun v hv => ?_
    have : (v : ℝ) ≤ k := by
      exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hv)
    exact mul_le_mul_of_nonneg_right this (poissonLik_nonneg hr v)
  nlinarith

/-- **An upper-tail inequality for the Poisson law.** For every real $r \ge 0$ and every natural
number $k$, with $w_r(n) = e^{-r} r^n / n!$,
$(k + 1 - r) \sum_{n > k} w_r(n) \le r \, w_r(k)$; that is,
$(k + 1 - r) P(Z > k) \le r P(Z = k)$ for $Z$ Poisson of mean $r$. -/
theorem sub_mul_tsum_poissonLik_le {r : ℝ} (hr : 0 ≤ r) (k : ℕ) :
    ((k : ℝ) + 1 - r) * ∑' n, poissonLik r (n + (k + 1)) ≤ r * poissonLik r k := by
  rcases le_or_gt ((k : ℝ) + 1 - r) 0 with h | h
  · exact (mul_nonpos_of_nonpos_of_nonneg h (tsum_nonneg fun _ => poissonLik_nonneg hr _)).trans
      (mul_nonneg hr (poissonLik_nonneg hr k))
  have key : ∀ N : ℕ, ((k : ℝ) + 1 - r) * ∑ v ∈ range N, poissonLik r (v + (k + 1)) +
      ((N : ℝ) + k + 1) * poissonLik r (N + (k + 1)) ≤
        ((k : ℝ) + 1) * poissonLik r (k + 1) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_range_succ]
      have h1 := succ_mul_poissonLik_succ r (N + (k + 1))
      have h2 := poissonLik_nonneg hr (N + (k + 1))
      have h3 : N + 1 + (k + 1) = N + (k + 1) + 1 := by ring
      rw [h3]
      push_cast at h1 ⊢
      nlinarith
  have hsum : ∑' v, ((k : ℝ) + 1 - r) * poissonLik r (v + (k + 1)) ≤
      r * poissonLik r k := by
    refine Real.tsum_le_of_sum_range_le (fun v => mul_nonneg h.le (poissonLik_nonneg hr _))
      fun N => ?_
    rw [← mul_sum]
    have := key N
    have h4 := succ_mul_poissonLik_succ r k
    have h5 : 0 ≤ ((N : ℝ) + k + 1) * poissonLik r (N + (k + 1)) :=
      mul_nonneg (by positivity) (poissonLik_nonneg hr _)
    linarith
  rwa [tsum_mul_left] at hsum

/-- `P(Z ≤ x) P(Z > x) ≤ r P(Z = x)`. -/
private theorem poissonCDF_mul_tsum_le_mul {r : ℝ} (hr : 0 ≤ r) (x : ℕ) :
    poissonCDF r x * ∑' v, poissonLik r (v + (x + 1)) ≤ r * poissonLik r x := by
  set F := poissonCDF r x
  set T := ∑' v, poissonLik r (v + (x + 1))
  have h1 : (r - x) * F ≤ r * poissonLik r x := sub_mul_poissonCDF_le hr x
  have h2 : ((x : ℝ) + 1 - r) * T ≤ r * poissonLik r x := sub_mul_tsum_poissonLik_le hr x
  have hs : F + T = 1 := poissonCDF_add_tsum r x
  have hQ : 0 ≤ F := (poissonCDF_pos hr x).le
  have hT : 0 ≤ T := tsum_nonneg fun _ => poissonLik_nonneg hr _
  have e : F * T = ((r - x) * F) * T + (((x : ℝ) + 1 - r) * T) * F := by ring
  rw [e]
  calc ((r - x) * F) * T + (((x : ℝ) + 1 - r) * T) * F
      ≤ (r * poissonLik r x) * T + (r * poissonLik r x) * F := by gcongr
    _ = r * poissonLik r x := by rw [← mul_add, add_comm, hs, mul_one]

/-- For `r ≥ 1.96` and `x` with `r - x < √r / 1.4` and `x + 1 - r < √r / 1.4`, the Poisson weight
of `x` is at least `1 / (5.6 √r)`. -/
private theorem one_le_mul_poissonLik {r : ℝ} (hr : 1.96 ≤ r) {x : ℕ}
    (h1 : r - x < √r / 1.4) (h2 : (x : ℝ) + 1 - r < √r / 1.4) :
    1 ≤ 5.6 * √r * poissonLik r x := by
  set s := √r with hs_def
  clear_value s
  have hr0 : 0 < r := by linarith
  have hs0 : 0 < s := by rw [hs_def]; exact Real.sqrt_pos.2 hr0
  have hss : s * s = r := by rw [hs_def]; exact Real.mul_self_sqrt hr0.le
  have hs14 : 1.4 ≤ s := by
    rw [hs_def, show (1.4 : ℝ) = √(1.4 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num; linarith)
  have hx0 : (0 : ℝ) < x := by
    have : s / 1.4 < r := by
      rw [← hss]
      have : s / 1.4 ≤ s := div_le_self hs0.le (by norm_num)
      nlinarith
    linarith
  have hx1 : x ≠ 0 := by
    rintro rfl
    simp at hx0
  set y : ℝ := x - r with hy_def
  clear_value y
  -- Stirling and the elementary bounds `√x ≤ s exp(y / (2r))`, `x^x ≤ r^x exp(x y / r)`.
  have hst := Stirling.factorial_le_exp_one_mul_sqrt_mul_div_pow hx1
  have hsqrt : √(x : ℝ) ≤ s * exp (y / (2 * r)) := by
    have hxs : √(x : ℝ) * √(x : ℝ) = x := Real.mul_self_sqrt hx0.le
    have hxs0 : 0 ≤ √(x : ℝ) := Real.sqrt_nonneg _
    have h3 : 1 + y / (2 * r) ≤ exp (y / (2 * r)) := by
      linarith [Real.add_one_le_exp (y / (2 * r))]
    have h4 : √(x : ℝ) ≤ s * (1 + y / (2 * r)) := by
      have e : s * (1 + y / (2 * r)) = (x + r) / (2 * s) := by
        rw [hy_def]; field_simp; nlinarith
      rw [e, le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (√(x : ℝ) - s)]
    exact h4.trans (mul_le_mul_of_nonneg_left h3 hs0.le)
  have hpow : (x : ℝ) ^ x ≤ r ^ x * exp (x * (y / r)) := by
    have e : (x : ℝ) = r * (1 + y / r) := by rw [hy_def]; field_simp; ring
    have h0 : 0 ≤ 1 + y / r := by
      have : 1 + y / r = x / r := by rw [hy_def]; field_simp; ring
      rw [this]; positivity
    calc (x : ℝ) ^ x = r ^ x * (1 + y / r) ^ x := by
          conv_lhs => rw [e]
          rw [mul_pow]
      _ ≤ r ^ x * (exp (y / r)) ^ x := by
          gcongr
          linarith [Real.add_one_le_exp (y / r)]
      _ = r ^ x * exp (x * (y / r)) := by rw [← Real.exp_nat_mul]
  -- The exponent is at most `1 + 1 / 1.96`.
  have hquad : y / (2 * r) + x * (y / r) - y ≤ 1 / 1.96 := by
    have e : y / (2 * r) + x * (y / r) - y = (2 * y ^ 2 + y) / (2 * r) := by
      rw [hy_def]; field_simp; ring
    rw [e, div_le_iff₀ (by positivity)]
    have hτ : 1 ≤ s / 1.4 := by rw [le_div_iff₀ (by norm_num)]; linarith
    have hy1 : -(s / 1.4) < y := by rw [hy_def]; linarith
    have hy2 : y < s / 1.4 - 1 := by rw [hy_def]; linarith
    have hprod := mul_pos (by linarith : 0 < y + s / 1.4) (by linarith : 0 < s / 1.4 - 1 - y)
    have hexpand : (y + s / 1.4) * (s / 1.4 - 1 - y) = -y ^ 2 - y + s * s / 1.96 - s / 1.4 := by
      ring
    rw [hexpand, hss] at hprod
    norm_num at hprod hy1 ⊢
    linarith
  have hexp : exp (1 + 1 / 1.96) ≤ 5.6 := by
    rw [Real.exp_add]
    have h5 := Real.exp_bound_div_one_sub_of_interval' (x := 1 / 1.96) (by norm_num) (by norm_num)
    have h6 := Real.exp_one_lt_d9
    calc exp 1 * exp (1 / 1.96) ≤ 2.7182818286 * (1 / (1 - 1 / 1.96)) := by
          gcongr
      _ ≤ 5.6 := by norm_num
  -- Assemble.
  have hfac : (x ! : ℝ) ≤ 5.6 * s * (exp (-r) * r ^ x) := by
    refine hst.trans ?_
    have e1 : exp 1 * √(x : ℝ) * ((x : ℝ) / exp 1) ^ x =
        exp 1 * √(x : ℝ) * (x : ℝ) ^ x * exp (-x) := by
      rw [div_pow, ← Real.exp_nat_mul, mul_one, Real.exp_neg]
      ring
    rw [e1]
    have hxr : exp (-(x : ℝ)) = exp (-r) * exp (-y) := by
      rw [← Real.exp_add]; congr 1; rw [hy_def]; ring
    calc exp 1 * √(x : ℝ) * (x : ℝ) ^ x * exp (-x)
        ≤ exp 1 * (s * exp (y / (2 * r))) * (r ^ x * exp (x * (y / r))) * exp (-x) := by
          gcongr
      _ = s * (exp (-r) * r ^ x) * exp (1 + (y / (2 * r) + x * (y / r) - y)) := by
          rw [hxr, show 1 + (y / (2 * r) + x * (y / r) - y) = 1 + y / (2 * r) + x * (y / r) + -y
            by ring, Real.exp_add, Real.exp_add, Real.exp_add]
          ring
      _ ≤ s * (exp (-r) * r ^ x) * exp (1 + 1 / 1.96) := by
          gcongr
      _ ≤ s * (exp (-r) * r ^ x) * 5.6 := by gcongr
      _ = 5.6 * s * (exp (-r) * r ^ x) := by ring
  have hfac0 : (0 : ℝ) < x ! := by positivity
  have e2 : 5.6 * s * poissonLik r x = 5.6 * s * (exp (-r) * r ^ x) / (Nat.factorial x : ℝ) := by
    rw [poissonLik]; ring
  rw [e2, le_div_iff₀ hfac0, one_mul]
  exact hfac

/-- **A bound on the product of the two tails of the Poisson law.** For every real $r > 0$ and
every natural number $k$, with $w_r(n) = e^{-r} r^n / n!$ and $F_r(k) = \sum_{n = 0}^{k} w_r(n)$,

$$F_r(k) \Bigl(\sum_{n > k} w_r(n)\Bigr) \le \min\bigl(1, 1.4 / \sqrt{r}\bigr) \, r \, w_r(k);$$

that is, $P(Z \le k) \, P(Z > k) \le \min(1, 1.4 r^{-1/2}) \, r P(Z = k)$ for $Z$ Poisson of
mean $r$. -/
theorem poissonCDF_mul_tsum_le {r : ℝ} (hr : 0 < r) (k : ℕ) :
    poissonCDF r k * ∑' n, poissonLik r (n + (k + 1)) ≤
      min 1 (1.4 / √r) * (r * poissonLik r k) := by
  set F := poissonCDF r k
  set T := ∑' n, poissonLik r (n + (k + 1))
  have hs0 : 0 < √r := Real.sqrt_pos.2 hr
  have hss : √r * √r = r := Real.mul_self_sqrt hr.le
  rcases le_or_gt r 1.96 with hr2 | hr2
  · have hs : √r ≤ 1.4 := by
      rw [show (1.4 : ℝ) = √(1.4 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by norm_num; linarith)
    have : min 1 (1.4 / √r) = 1 := min_eq_left (by rw [le_div_iff₀ hs0]; linarith)
    rw [this, one_mul]
    exact poissonCDF_mul_tsum_le_mul hr.le k
  have hs : 1.4 ≤ √r := by
    rw [show (1.4 : ℝ) = √(1.4 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num; linarith)
  have hmin : min 1 (1.4 / √r) = 1.4 / √r := min_eq_right (by rw [div_le_iff₀ hs0]; linarith)
  rw [hmin]
  have e : 1.4 / √r * (r * poissonLik r k) = 1.4 * √r * poissonLik r k := by
    rw [div_mul_eq_mul_div, div_eq_iff hs0.ne']
    linear_combination (-(1.4 * poissonLik r k)) * hss
  rw [e]
  have hQ : 0 ≤ F := (poissonCDF_pos hr.le k).le
  have hT : 0 ≤ T := tsum_nonneg fun _ => poissonLik_nonneg hr.le _
  have hQT : F + T = 1 := poissonCDF_add_tsum r k
  have hp := poissonLik_pos hr k
  have h1 : (r - k) * F ≤ r * poissonLik r k := sub_mul_poissonCDF_le hr.le k
  have h2 : ((k : ℝ) + 1 - r) * T ≤ r * poissonLik r k := sub_mul_tsum_poissonLik_le hr.le k
  have h6 : √r * (1.4 * √r * poissonLik r k) = 1.4 * (r * poissonLik r k) := by
    linear_combination (1.4 * poissonLik r k) * hss
  by_cases hA : √r / 1.4 ≤ r - k
  · have hQ' : F ≤ 1.4 * √r * poissonLik r k := by
      have h4 : √r / 1.4 * F ≤ r * poissonLik r k :=
        (mul_le_mul_of_nonneg_right hA hQ).trans h1
      have h5 : √r * F = 1.4 * (√r / 1.4 * F) := by ring
      have h3 : √r * F ≤ √r * (1.4 * √r * poissonLik r k) := by
        rw [h5, h6]; linarith
      exact le_of_mul_le_mul_left h3 hs0
    nlinarith
  by_cases hB : √r / 1.4 ≤ (k : ℝ) + 1 - r
  · have hT' : T ≤ 1.4 * √r * poissonLik r k := by
      have h4 : √r / 1.4 * T ≤ r * poissonLik r k :=
        (mul_le_mul_of_nonneg_right hB hT).trans h2
      have h5 : √r * T = 1.4 * (√r / 1.4 * T) := by ring
      have h3 : √r * T ≤ √r * (1.4 * √r * poissonLik r k) := by
        rw [h5, h6]; linarith
      exact le_of_mul_le_mul_left h3 hs0
    nlinarith
  have hM := one_le_mul_poissonLik hr2.le (not_le.mp hA) (not_le.mp hB)
  nlinarith [sq_nonneg (F - T)]

end Tails

section Stein

/-- **The Poisson Stein solution for positive rates.** For real $r$ and a function $u$ from
the natural numbers to the real numbers, let $w_r(n) = e^{-r} r^n / n!$ and
$\bar u = \sum_{n \ge 0} w_r(n) \, u(n)$, where a family that is not summable has sum $0$.
For $r>0$ the function $f$ defined below solves the Stein equation. For all real rates the
formula sets $f(0) = 0$ and

$$f(x + 1) = \frac{1}{r \, w_r(x)} \sum_{v = 0}^{x} \bigl(u(v) - \bar u\bigr) \, w_r(v)$$

for every natural number $x$, where division by $0$ gives $0$. -/
noncomputable def poissonSteinSolution (r : ℝ) (u : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | x + 1 => (∑ v ∈ range (x + 1), (u v - ∑' n, poissonLik r n * u n) * poissonLik r v) /
      (r * poissonLik r x)

/-- **The solution of the Poisson Stein equation, through the distribution function.** For a real
number $r$, a function $u$ from the natural numbers to the real numbers and a natural number $x$,
let $w_r(n) = e^{-r} r^n / n!$, let $\bar u = \sum_{n \ge 0} w_r(n) \, u(n)$, where a family that
is not summable has sum $0$, and let $F_r(x) = \sum_{v = 0}^{x} w_r(v)$. The function $f$ with
$f(0) = 0$ and $f(x + 1) = (r \, w_r(x))^{-1} \sum_{v = 0}^{x} (u(v) - \bar u) \, w_r(v)$ satisfies

$$f(x + 1) = \frac{\sum_{v = 0}^{x} w_r(v) \, u(v) - \bar u \, F_r(x)}{r \, w_r(x)},$$

where division by $0$ gives $0$. -/
theorem poissonSteinSolution_succ (r : ℝ) (u : ℕ → ℝ) (x : ℕ) :
    poissonSteinSolution r u (x + 1) =
      (∑ v ∈ range (x + 1), poissonLik r v * u v - (∑' n, poissonLik r n * u n) * poissonCDF r x) /
        (r * poissonLik r x) := by
  simp only [poissonSteinSolution]
  congr 1
  change _ = _ - _ * ∑ v ∈ range (x + 1), poissonLik r v
  rw [mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun v _ => by ring

/-- **The Poisson Stein equation.** Let $r > 0$, let $u$ be a function from the natural numbers to
the real numbers, let $w_r(n) = e^{-r} r^n / n!$ and $\bar u = \sum_{n \ge 0} w_r(n) \, u(n)$,
where a family that is not summable has sum $0$, and let $f$ be the function with $f(0) = 0$ and
$f(x + 1) = (r \, w_r(x))^{-1} \sum_{v = 0}^{x} (u(v) - \bar u) \, w_r(v)$. Then for every natural
number $x$,

$$r f(x + 1) - x f(x) = u(x) - \bar u.$$ -/
theorem poissonSteinSolution_eq {r : ℝ} (hr : 0 < r) (u : ℕ → ℝ) (x : ℕ) :
    r * poissonSteinSolution r u (x + 1) - x * poissonSteinSolution r u x =
      u x - ∑' n, poissonLik r n * u n := by
  have hp := poissonLik_pos hr
  cases x with
  | zero =>
    simp only [poissonSteinSolution, zero_add, range_one, sum_singleton, CharP.cast_eq_zero,
      zero_mul, sub_zero]
    field_simp [(hp 0).ne']
  | succ y =>
    simp only [poissonSteinSolution]
    rw [sum_range_succ _ (y + 1), ← succ_mul_poissonLik_succ r y]
    have := (hp y).ne'
    have := (hp (y + 1)).ne'
    field_simp
    push_cast
    ring

/-- `|E(u(Z); Z ≤ x) - E u(Z) P(Z ≤ x)| ≤ P(Z ≤ x) P(Z > x)` for `u` with values in `[0, 1]`. -/
private theorem abs_sum_range_sub_mul_le {r : ℝ} (hr : 0 ≤ r) {u : ℕ → ℝ}
    (hu : ∀ n, u n ∈ Set.Icc (0 : ℝ) 1) (x : ℕ) :
    |∑ v ∈ range (x + 1), poissonLik r v * u v - (∑' n, poissonLik r n * u n) * poissonCDF r x| ≤
      poissonCDF r x * ∑' v, poissonLik r (v + (x + 1)) := by
  have hm := ((summable_poissonLik_mul hr hu).sum_add_tsum_nat_add (x + 1)).symm
  set a := ∑ v ∈ range (x + 1), poissonLik r v * u v with ha_def
  set b := ∑' v, poissonLik r (v + (x + 1)) * u (v + (x + 1)) with hb_def
  set F := poissonCDF r x
  set T := ∑' v, poissonLik r (v + (x + 1))
  have ha0 : 0 ≤ a := (sum_range_poissonLik_mul_mem_Icc hr hu x).1
  have haQ : a ≤ F := (sum_range_poissonLik_mul_mem_Icc hr hu x).2
  have hb0 : 0 ≤ b := (tsum_poissonLik_mul_nat_add_mem_Icc hr hu (x + 1)).1
  have hbT : b ≤ T := (tsum_poissonLik_mul_nat_add_mem_Icc hr hu (x + 1)).2
  have hQT : F + T = 1 := poissonCDF_add_tsum r x
  have hN : a - (∑' n, poissonLik r n * u n) * F = a * T - b * F := by
    rw [hm]
    have : T = 1 - F := by linarith
    rw [this]
    ring
  rw [hN, abs_le]
  have hQ : 0 ≤ F := (poissonCDF_pos hr x).le
  have hT : 0 ≤ T := tsum_nonneg fun _ => poissonLik_nonneg hr _
  constructor <;> nlinarith [mul_le_mul_of_nonneg_right haQ hT, mul_le_mul_of_nonneg_right hbT hQ,
    mul_nonneg ha0 hT, mul_nonneg hb0 hQ]

/-- **Bound on the solution of the Poisson Stein equation.** Let $r > 0$, let $u$ be a function
from the natural numbers to $[0, 1]$, let $w_r(n) = e^{-r} r^n / n!$ and
$\bar u = \sum_{n \ge 0} w_r(n) \, u(n)$, and let $f$ be the function with $f(0) = 0$ and
$f(x + 1) = (r \, w_r(x))^{-1} \sum_{v = 0}^{x} (u(v) - \bar u) \, w_r(v)$, which solves
$r f(x + 1) - x f(x) = u(x) - \bar u$. Then for every natural number $x$,

$$|f(x)| \le \min\bigl(1, 1.4 / \sqrt{r}\bigr).$$

Source: [R. Arratia, L. Goldstein and L. Gordon, *Two Moments Suffice for Poisson
Approximations: The Chen-Stein Method* (Lemma 1, p. 20)][arratia1989two]. Its Lemma 1 bounds the
supremum of the absolute value of the solution of the equation with the opposite sign, which is
$-f$, by $\min(1, 1.4 r^{-1/2})$; this theorem is that bound, and the proof is derived here. The
same lemma also bounds the differences $f(x + 1) - f(x)$, which this theorem does not state. -/
theorem abs_poissonSteinSolution_le {r : ℝ} (hr : 0 < r) {u : ℕ → ℝ}
    (hu : ∀ n, u n ∈ Set.Icc (0 : ℝ) 1) (x : ℕ) :
    |poissonSteinSolution r u x| ≤ min 1 (1.4 / √r) := by
  cases x with
  | zero =>
    simp only [poissonSteinSolution, abs_zero]
    exact le_min zero_le_one (by positivity)
  | succ x =>
    rw [poissonSteinSolution_succ]
    have hpos := mul_pos hr (poissonLik_pos hr x)
    rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
    exact (abs_sum_range_sub_mul_le hr.le hu x).trans (poissonCDF_mul_tsum_le hr x)

end Stein

end ProbabilityTheory
