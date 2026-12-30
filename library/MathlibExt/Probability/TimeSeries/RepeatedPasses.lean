/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.SpecificLimits.Basic
import MathlibExt.Algebra.AffineRecurrence
import MathlibExt.Probability.Statistics.EstimationRisk

/-!
# Going through the same samples again and again

An estimate $x$ moves towards each sample $y$ by a step $a$: $x \leftarrow x + a(y - x)$. With few
samples one goes through them several times, in the same order. What does the estimate converge to,
and is it better to go on or to stop?

Let $y_0, \dots, y_{n-1}$ be the samples ($n \ge 1$), visited in this order again and again, so
that the $t$-th step uses the sample $y_{t \bmod n}$; let $0 < a < 1$, $q = 1 - a$, and let $x_0$
be the start.

* `repeatedPass_weightedMean`: after $K$ passes the estimate is
  $q^{Kn} x_0 + (1 - q^{Kn}) \sum_i w_i y_i$ with the weights $w_i = a q^{n-1-i}/(1 - q^n)$. They
  are positive, sum to $1$ and increase strictly along the pass. So the estimate at the ends of the
  passes tends to $\sum_i w_i y_i$, which is the mean of the samples for every choice of samples
  only when $n = 1$. Moreover $\sum_i w_i^2 = a(1 + q^n)/((2 - a)(1 - q^n)) \ge 1/n$, with equality
  exactly for $n = 1$.
* `tendsto_passWeight`: each $w_i$ tends to $1/n$ as $a > 0$ tends to $0$.
* `repeatedPass_meanSquaredError`: for random samples that are uncorrelated, with mean $\mu$ and
  variance $v$, the mean squared error after $K$ passes is $q^{2Kn} B + (1 - q^{Kn})^2 V$ with
  $B = (x_0 - \mu)^2$ and $V = v \sum_i w_i^2$. If $v > 0$, it is below its limit $V$ exactly after
  the passes $K$ with $q^{Kn} < 2V/(B + V)$, hence after every large enough number of passes, and
  it is never below $BV/(B + V)$.

**Reading.** With each pass the squared bias $q^{2Kn} B$ decreases and the variance
$(1 - q^{Kn})^2 V$ grows: the estimate forgets its start and learns the noise of these samples. For
$v > 0$ the mean squared error comes to its limit $V$ from below, so stopping after some finite
number of passes is better on average than going on for ever. This is a statement on the mean; no
rule for choosing the number of passes from the data is given. Within a pass the estimate keeps
moving, so only its values at the ends of the passes converge in general. Nothing is claimed on a
new order at each pass, on decreasing steps, or on several parameters.

## References

The results are derived here.
-/

@[expose] public section

open Filter Topology Finset MeasureTheory ProbabilityTheory
open MathlibExt.Probability.Statistics

namespace MathlibExt.Probability.TimeSeries.RepeatedPasses

-- The estimate `x` goes through the samples `y 0, …, y (n - 1)` in this order again and again,
-- moving at each step towards the current sample by the step `a`.
@[nolint docBlame]
def IsRepeatedPass (a : ℝ) (n : ℕ) (y x : ℕ → ℝ) : Prop :=
  ∀ t, x (t + 1) = x t + a * (y (t % n) - x t)

-- The weight of the sample `y i` in the limit of the passes.
@[nolint docBlame]
noncomputable def passWeight (a : ℝ) (n i : ℕ) : ℝ :=
  a * (1 - a) ^ (n - 1 - i) / (1 - (1 - a) ^ n)

-- Within a pass, the estimate after `j ≤ n` steps.
private theorem IsRepeatedPass.within {a : ℝ} {n : ℕ} {y x : ℕ → ℝ} (h : IsRepeatedPass a n y x)
    (K : ℕ) {j : ℕ} (hj : j ≤ n) :
    x (K * n + j) = (1 - a) ^ j * x (K * n) + ∑ i ∈ range j, a * (1 - a) ^ (j - 1 - i) * y i := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← add_assoc, h, ih (by omega), Nat.mul_add_mod_of_lt (by omega), sum_range_succ,
      show j + 1 - 1 - j = 0 by omega, pow_zero, mul_one, pow_succ]
    have e : ∀ i ∈ range j, (1 - a) * (a * (1 - a) ^ (j - 1 - i) * y i) =
        a * (1 - a) ^ (j + 1 - 1 - i) * y i := by
      intro i hi
      rw [mem_range] at hi
      rw [show j + 1 - 1 - i = j - 1 - i + 1 by omega, pow_succ]
      ring
    rw [← sum_congr rfl e, ← mul_sum]
    ring

-- The geometric sum `a * ∑_{j<n} (1 - a)^j = 1 - (1 - a)^n`.
private theorem mul_geom_sum_one_sub (a : ℝ) (n : ℕ) :
    a * ∑ j ∈ range n, (1 - a) ^ j = 1 - (1 - a) ^ n := by
  have := geom_sum_mul (1 - a) n
  linarith

-- The weights sum, in reflected order, to the geometric sum.
private theorem sum_passWeight_num (a : ℝ) (n : ℕ) :
    ∑ i ∈ range n, a * (1 - a) ^ (n - 1 - i) = 1 - (1 - a) ^ n := by
  rw [sum_range_reflect (fun i ↦ a * (1 - a) ^ i) n, ← mul_sum, mul_geom_sum_one_sub]

/-- **For $0 < a < 1$ and $n \ge 1$, after $K$ passes through $y_0, \dots, y_{n-1}$ with
$x \leftarrow x + a(y - x)$ the estimate is $q^{Kn} x_0 + (1 - q^{Kn}) \sum_i w_i y_i$ with
$q = 1 - a$ and $w_i = a q^{n-1-i}/(1 - q^n)$; it tends to $\sum_i w_i y_i$; the weights are
positive, sum to $1$ and increase strictly; $\sum_i w_i y_i$ is the mean of the samples for all
samples only when $n = 1$; and $\sum_i w_i^2 = a(1 + q^n)/((2 - a)(1 - q^n)) \ge 1/n$, with
equality exactly when $n = 1$.** Let $0 < a < 1$, $q = 1 - a$, $n \ge 1$ and
$w_i = a q^{n-1-i}/(1 - q^n)$ for $0 \le i < n$. Let $y_0, y_1, \dots$ and $x_0, x_1, \dots$ be
real sequences with $x_{t+1} = x_t + a(y_{t \bmod n} - x_t)$ for every $t$. Then:

1. $x_{Kn} = q^{Kn} x_0 + (1 - q^{Kn}) \sum_{i<n} w_i y_i$ for every $K$, and
   $x_{Kn} \to \sum_{i<n} w_i y_i$ as $K \to \infty$;
2. $w_i > 0$ for $i < n$, $\sum_{i<n} w_i = 1$, and $w_i < w_{i+1}$ for $i + 1 < n$;
3. $\sum_{i<n} w_i y_i = \frac1n \sum_{i<n} y_i$ for every real sequence $y$ if and only if
   $n = 1$;
4. $\sum_{i<n} w_i^2 = a(1 + q^n)/((2 - a)(1 - q^n))$, $1/n \le \sum_{i<n} w_i^2$, and equality
   holds if and only if $n = 1$.

Source: derived here. -/
theorem repeatedPass_weightedMean {a : ℝ} (ha : 0 < a) (ha1 : a < 1) {n : ℕ} (hn : 0 < n) :
    (∀ y x : ℕ → ℝ, IsRepeatedPass a n y x → ∀ K : ℕ,
      x (K * n) = (1 - a) ^ (K * n) * x 0 +
        (1 - (1 - a) ^ (K * n)) * ∑ i ∈ range n, passWeight a n i * y i) ∧
    (∀ y x : ℕ → ℝ, IsRepeatedPass a n y x →
      Tendsto (fun K ↦ x (K * n)) atTop (𝓝 (∑ i ∈ range n, passWeight a n i * y i))) ∧
    (∀ i < n, 0 < passWeight a n i) ∧ ∑ i ∈ range n, passWeight a n i = 1 ∧
    (∀ i, i + 1 < n → passWeight a n i < passWeight a n (i + 1)) ∧
    ((∀ y : ℕ → ℝ, ∑ i ∈ range n, passWeight a n i * y i = (∑ i ∈ range n, y i) / n) ↔
      n = 1) ∧
    ∑ i ∈ range n, passWeight a n i ^ 2 = a * (1 + (1 - a) ^ n) / ((2 - a) * (1 - (1 - a) ^ n)) ∧
    1 / (n : ℝ) ≤ ∑ i ∈ range n, passWeight a n i ^ 2 ∧
    (∑ i ∈ range n, passWeight a n i ^ 2 = 1 / n ↔ n = 1) := by
  set q := 1 - a with hq
  have hq0 : 0 < q := by linarith
  have hq1 : q < 1 := by linarith
  have hqn : q ^ n < 1 := pow_lt_one₀ hq0.le hq1 hn.ne'
  have hD : 0 < 1 - q ^ n := by linarith
  -- The formula after `K` passes.
  have hform : ∀ y x : ℕ → ℝ, IsRepeatedPass a n y x → ∀ K : ℕ,
      x (K * n) = q ^ (K * n) * x 0 +
        (1 - q ^ (K * n)) * ∑ i ∈ range n, passWeight a n i * y i := by
    intro y x hx K
    have hS : ∑ i ∈ range n, a * q ^ (n - 1 - i) * y i =
        (1 - q ^ n) * ∑ i ∈ range n, passWeight a n i * y i := by
      rw [mul_sum]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [passWeight, ← hq]
      field_simp
    -- The values at the ends of the passes solve a first-order affine recurrence.
    have hrec : MathlibExt.AffineRecurrence.IsAffineRecurrence (q ^ n)
        ((1 - q ^ n) * ∑ i ∈ range n, passWeight a n i * y i) fun K ↦ x (K * n) := fun K ↦ by
      change x ((K + 1) * n) = q ^ n * x (K * n) + _
      rw [show (K + 1) * n = K * n + n by ring, hx.within K (le_refl n), hS]
    have h := hrec.eq_fixedPoint_add hqn.ne K
    rw [mul_div_cancel_left₀ _ hD.ne'] at h
    simp only [zero_mul] at h
    rw [h, mul_comm K n, pow_mul]
    ring
  have hpos : ∀ i < n, 0 < passWeight a n i := fun i _ ↦ by
    rw [passWeight, ← hq]
    positivity
  have hsum : ∑ i ∈ range n, passWeight a n i = 1 := by
    simp only [passWeight, ← hq, ← sum_div]
    rw [hq, sum_passWeight_num, ← hq]
    exact div_self hD.ne'
  have hinc : ∀ i, i + 1 < n → passWeight a n i < passWeight a n (i + 1) := by
    intro i hi
    simp only [passWeight, ← hq]
    rw [show n - 1 - i = n - 1 - (i + 1) + 1 by omega, pow_succ]
    have : 0 < q ^ (n - 1 - (i + 1)) := by positivity
    apply div_lt_div_of_pos_right _ hD
    nlinarith [mul_pos (mul_pos ha this) (by linarith : (0 : ℝ) < 1 - q)]
  -- The sum of the squared weights.
  have hsq : ∑ i ∈ range n, passWeight a n i ^ 2 =
      a * (1 + q ^ n) / ((2 - a) * (1 - q ^ n)) := by
    have h1 : ∑ i ∈ range n, passWeight a n i ^ 2 =
        a ^ 2 * (∑ j ∈ range n, (q ^ 2) ^ j) / (1 - q ^ n) ^ 2 := by
      simp only [passWeight, ← hq, div_pow, mul_pow, ← sum_div, ← mul_sum]
      congr 2
      rw [← sum_range_reflect (fun j ↦ (q ^ 2) ^ j) n]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [← pow_mul, ← pow_mul, mul_comm]
    have h2 : (∑ j ∈ range n, (q ^ 2) ^ j) * (1 - q ^ 2) = 1 - (q ^ n) ^ 2 := by
      have := geom_sum_mul (q ^ 2) n
      rw [← pow_mul, mul_comm 2 n, pow_mul] at this
      linarith
    have h3 : 0 < 2 - a := by linarith
    rw [h1, div_eq_div_iff (by positivity) (by positivity)]
    have h4 : 1 - q ^ 2 = a * (2 - a) := by rw [hq]; ring
    rw [h4] at h2
    have : a ^ 2 * (∑ j ∈ range n, (q ^ 2) ^ j) * ((2 - a) * (1 - q ^ n)) =
        a * (1 - q ^ n) * ((∑ j ∈ range n, (q ^ 2) ^ j) * (a * (2 - a))) := by ring
    rw [this, h2]
    ring
  -- The squared weights exceed `1 / n` by the squared deviations from `1 / n`.
  have hdev : ∑ i ∈ range n, passWeight a n i ^ 2 =
      1 / n + ∑ i ∈ range n, (passWeight a n i - 1 / n) ^ 2 := by
    have hn' : (n : ℝ) ≠ 0 := by positivity
    have : ∑ i ∈ range n, (passWeight a n i - 1 / n) ^ 2 =
        ∑ i ∈ range n, passWeight a n i ^ 2 - 2 / n * ∑ i ∈ range n, passWeight a n i +
          n * (1 / n) ^ 2 := by
      simp only [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul,
        mul_sum]
      congr 1
      congr 1
      refine sum_congr rfl fun i _ ↦ ?_
      ring
    rw [this, hsum]
    field_simp
    ring
  have hw0 : n = 1 → passWeight a n 0 = 1 := by
    rintro rfl
    simp only [passWeight, ← hq, pow_one, Nat.sub_self, pow_zero, mul_one]
    rw [hq, show (1 : ℝ) - (1 - a) = a by ring]
    exact div_self ha.ne'
  refine ⟨hform, fun y x hx ↦ ?_, hpos, hsum, hinc, ⟨fun hall ↦ ?_, ?_⟩, hsq, ?_, ⟨fun h ↦ ?_, ?_⟩⟩
  · have hlim : Tendsto (fun K : ℕ ↦ q ^ (K * n)) atTop (𝓝 0) := by
      simp only [mul_comm _ n, pow_mul]
      exact tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hqn
    have := ((hlim.mul_const (x 0)).add
      (((tendsto_const_nhds (x := (1 : ℝ))).sub hlim).mul_const
        (∑ i ∈ range n, passWeight a n i * y i)))
    simp only [zero_mul, sub_zero, one_mul, zero_add] at this
    exact this.congr fun K ↦ (hform y x hx K).symm
  · by_contra hne
    have h2 : 1 < n := by omega
    have e : ∀ k < n, passWeight a n k = 1 / n := by
      intro k hk
      have := hall (fun i ↦ if i = k then 1 else 0)
      simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_range, hk, ite_true] at this
      rw [this]
    have := hinc 0 h2
    rw [e 0 hn, e 1 h2] at this
    exact lt_irrefl _ this
  · rintro rfl y
    simp [hw0 rfl]
  · rw [hdev]
    have := sum_nonneg fun i (_ : i ∈ range n) ↦ sq_nonneg (passWeight a n i - 1 / n)
    linarith
  · by_contra hne
    have h2 : 1 < n := by omega
    rw [hdev, add_eq_left] at h
    have h0 := (sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg _).mp h
    have e0 := h0 0 (mem_range.mpr hn)
    have e1 := h0 1 (mem_range.mpr h2)
    rw [sq_eq_zero_iff, sub_eq_zero] at e0 e1
    have := hinc 0 h2
    rw [e0, e1] at this
    exact lt_irrefl _ this
  · rintro rfl
    simp [hw0 rfl]

/-- **For $i < n$, the weight $a(1 - a)^{n-1-i}/(1 - (1 - a)^n)$ tends to $1/n$ as $a$ tends to
$0$ from above.** Let $i < n$ be natural numbers. As the real number $a > 0$ tends to $0$,
$a(1 - a)^{n-1-i}/(1 - (1 - a)^n) \to 1/n$.

Source: derived here. -/
theorem tendsto_passWeight {n i : ℕ} (hi : i < n) :
    Tendsto (fun a ↦ passWeight a n i) (𝓝[>] 0) (𝓝 (1 / n)) := by
  -- Away from `a = 0`, the weight is `(1 - a)^(n-1-i) / ∑_{j<n} (1 - a)^j`.
  have heq : ∀ a : ℝ, a ≠ 0 →
      passWeight a n i = (1 - a) ^ (n - 1 - i) / ∑ j ∈ range n, (1 - a) ^ j := by
    intro a ha
    rw [passWeight, ← mul_geom_sum_one_sub, mul_div_mul_left _ _ ha]
  have hn : (n : ℝ) ≠ 0 := by
    have : 0 < n := by omega
    positivity
  have hc : ContinuousAt (fun a : ℝ ↦ (1 - a) ^ (n - 1 - i) / ∑ j ∈ range n, (1 - a) ^ j) 0 := by
    apply ContinuousAt.div (by fun_prop) (by fun_prop)
    simpa using hn
  have hlim := hc.tendsto
  simp only [sub_zero, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one] at hlim
  exact (tendsto_nhdsWithin_of_tendsto_nhds hlim).congr'
    (eventually_nhdsWithin_of_forall fun a ha ↦ (heq a (ne_of_gt ha)).symm)

/-- **For $0 < a < 1$, $n \ge 1$ and uncorrelated samples with mean $\mu$ and variance $v$, the
mean squared error after $K$ passes is $q^{2Kn}(x_0 - \mu)^2 + (1 - q^{Kn})^2 V$ with $q = 1 - a$
and $V = v\sum_i w_i^2$; if $v > 0$, with $B = (x_0 - \mu)^2$, it is below $V$ exactly when
$q^{Kn} < 2V/(B + V)$, it is below $V$ for every large enough $K$, it tends to $V$, and it is at
least $BV/(B + V)$, with equality exactly when $q^{Kn} = V/(B + V)$.** Let $0 < a < 1$,
$q = 1 - a$, $n \ge 1$ and $w_i = a q^{n-1-i}/(1 - q^n)$. On a probability space let
$Y_0, Y_1, \dots$ be real random variables such that, for $i, j < n$, $Y_i$ has a finite second
moment, mean $\mu$ and variance $v$, and $Y_i$ and $Y_j$ are uncorrelated when $i \ne j$. Let
$X_0, X_1, \dots$ be real random variables with $X_0 = x_0$ and
$X_{t+1} = X_t + a(Y_{t \bmod n} - X_t)$ for every $t$, at every outcome. Let
$E_K = \mathbb{E}[(X_{Kn} - \mu)^2]$, $V = v \sum_{i<n} w_i^2$ and $B = (x_0 - \mu)^2$. Then:

1. $E_K = q^{2Kn} B + (1 - q^{Kn})^2 V$ for every $K$;
2. if $v > 0$, then for every $K$, $E_K < V$ if and only if $q^{Kn} < 2V/(B + V)$;
3. if $v > 0$, then $E_K < V$ for every large enough $K$;
4. $E_K \to V$ as $K \to \infty$;
5. if $v > 0$, then $BV/(B + V) \le E_K$ for every $K$, with equality if and only if
   $q^{Kn} = V/(B + V)$.

Source: derived here. -/
theorem repeatedPass_meanSquaredError {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {a : ℝ} (ha : 0 < a) (ha1 : a < 1) {n : ℕ} (hn : 0 < n)
    {Y X : ℕ → Ω → ℝ} {μ v x₀ : ℝ} (hY : ∀ i < n, MemLp (Y i) 2 P)
    (hmean : ∀ i < n, ∫ ω, Y i ω ∂P = μ) (hvar : ∀ i < n, variance (Y i) P = v)
    (hcov : ∀ i < n, ∀ j < n, i ≠ j → covariance (Y i) (Y j) P = 0)
    (hX : ∀ ω, IsRepeatedPass a n (fun i ↦ Y i ω) (fun t ↦ X t ω)) (hX0 : ∀ ω, X 0 ω = x₀) :
    (∀ K : ℕ, ∫ ω, (X (K * n) ω - μ) ^ 2 ∂P =
      ((1 - a) ^ (K * n)) ^ 2 * (x₀ - μ) ^ 2 +
        (1 - (1 - a) ^ (K * n)) ^ 2 * (v * ∑ i ∈ range n, passWeight a n i ^ 2)) ∧
    (0 < v → ∀ K : ℕ,
      (∫ ω, (X (K * n) ω - μ) ^ 2 ∂P < v * ∑ i ∈ range n, passWeight a n i ^ 2 ↔
        (1 - a) ^ (K * n) < 2 * (v * ∑ i ∈ range n, passWeight a n i ^ 2) /
          ((x₀ - μ) ^ 2 + v * ∑ i ∈ range n, passWeight a n i ^ 2))) ∧
    (0 < v → ∀ᶠ K in atTop,
      ∫ ω, (X (K * n) ω - μ) ^ 2 ∂P < v * ∑ i ∈ range n, passWeight a n i ^ 2) ∧
    Tendsto (fun K ↦ ∫ ω, (X (K * n) ω - μ) ^ 2 ∂P) atTop
      (𝓝 (v * ∑ i ∈ range n, passWeight a n i ^ 2)) ∧
    (0 < v → ∀ K : ℕ,
      (x₀ - μ) ^ 2 * (v * ∑ i ∈ range n, passWeight a n i ^ 2) /
          ((x₀ - μ) ^ 2 + v * ∑ i ∈ range n, passWeight a n i ^ 2) ≤
        ∫ ω, (X (K * n) ω - μ) ^ 2 ∂P ∧
      (∫ ω, (X (K * n) ω - μ) ^ 2 ∂P =
          (x₀ - μ) ^ 2 * (v * ∑ i ∈ range n, passWeight a n i ^ 2) /
            ((x₀ - μ) ^ 2 + v * ∑ i ∈ range n, passWeight a n i ^ 2) ↔
        (1 - a) ^ (K * n) = (v * ∑ i ∈ range n, passWeight a n i ^ 2) /
          ((x₀ - μ) ^ 2 + v * ∑ i ∈ range n, passWeight a n i ^ 2))) := by
  obtain ⟨hform, -, -, hsum, -, -, -, hge, -⟩ := repeatedPass_weightedMean ha ha1 hn
  set V := v * ∑ i ∈ range n, passWeight a n i ^ 2 with hV
  set B := (x₀ - μ) ^ 2 with hB
  -- The mean squared error after `K` passes.
  have hE : ∀ K : ℕ, ∫ ω, (X (K * n) ω - μ) ^ 2 ∂P =
      ((1 - a) ^ (K * n)) ^ 2 * B + (1 - (1 - a) ^ (K * n)) ^ 2 * V := by
    intro K
    set u := (1 - a) ^ (K * n) with hu
    set Z : Ω → ℝ := fun ω ↦ ∑ i ∈ range n, passWeight a n i * Y i ω with hZdef
    have hXK : ∀ ω, X (K * n) ω = (1 - u) * Z ω + u * x₀ := by
      intro ω
      rw [hform _ _ (hX ω) K, hX0 ω]
      ring
    have hZ : MemLp Z 2 P :=
      memLp_finsetSum _ fun i hi ↦ (hY i (mem_range.mp hi)).const_mul _
    have hW : MemLp (fun ω ↦ X (K * n) ω) 2 P := by
      simp_rw [hXK]
      exact (hZ.const_mul _).add (memLp_const _)
    have hmse : ∫ ω, (X (K * n) ω - μ) ^ 2 ∂P =
        variance (fun ω ↦ X (K * n) ω) P + ((∫ ω, X (K * n) ω ∂P) - μ) ^ 2 := by
      have := EstimationRisk.meanSquaredError_eq_variance_add_sq_expectation_sub
        (μ := (⟨P, inferInstance⟩ : ProbabilityMeasure Ω)) (θ := μ) hW
      exact this
    have hvarZ : variance Z P = V := by
      rw [hZdef, variance_fun_sum' (X := fun i ω ↦ passWeight a n i * Y i ω)
        (fun i hi ↦ (hY i (mem_range.mp hi)).const_mul _), hV, mul_sum]
      refine sum_congr rfl fun i hi ↦ ?_
      have hi' := mem_range.mp hi
      rw [sum_eq_single i]
      · rw [covariance_const_mul_left, covariance_const_mul_right,
          covariance_self (hY i hi').aemeasurable, hvar i hi']
        ring
      · intro j hj hji
        rw [covariance_const_mul_left, covariance_const_mul_right,
          hcov i hi' j (mem_range.mp hj) (Ne.symm hji)]
        ring
      · intro h
        exact absurd hi h
    have hvarW : variance (fun ω ↦ X (K * n) ω) P = (1 - u) ^ 2 * V := by
      simp_rw [hXK]
      rw [variance_add_const (hZ.const_mul _).aestronglyMeasurable, variance_const_mul, hvarZ]
    have hintZ : ∫ ω, Z ω ∂P = μ := by
      rw [hZdef, integral_finsetSum _ fun i hi ↦
        ((hY i (mem_range.mp hi)).integrable one_le_two).const_mul _]
      simp_rw [integral_const_mul]
      rw [sum_congr rfl fun i hi ↦ by rw [hmean i (mem_range.mp hi)], ← sum_mul, hsum, one_mul]
    have hint : ∫ ω, X (K * n) ω ∂P = (1 - u) * μ + u * x₀ := by
      simp_rw [hXK]
      rw [integral_add ((hZ.integrable one_le_two).const_mul _) (integrable_const _),
        integral_const_mul, hintZ, integral_const]
      simp
    rw [hmse, hvarW, hint, hB]
    ring
  have hu0 : ∀ K : ℕ, 0 < (1 - a) ^ (K * n) := fun K ↦ pow_pos (by linarith) _
  have hlim : Tendsto (fun K : ℕ ↦ (1 - a) ^ (K * n)) atTop (𝓝 0) := by
    simp only [mul_comm _ n, pow_mul]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      (pow_lt_one₀ (by linarith) (by linarith) hn.ne')
  have hsq0 : 0 < ∑ i ∈ range n, passWeight a n i ^ 2 :=
    lt_of_lt_of_le (by positivity) hge
  -- Below the limit exactly for small `q ^ (K n)`.
  have hbelow : 0 < v → ∀ K : ℕ, (∫ ω, (X (K * n) ω - μ) ^ 2 ∂P < V ↔
      (1 - a) ^ (K * n) < 2 * V / (B + V)) := by
    intro hv K
    have hV0 : 0 < V := mul_pos hv hsq0
    have hBV : 0 < B + V := by positivity
    have key : ∫ ω, (X (K * n) ω - μ) ^ 2 ∂P - V =
        (1 - a) ^ (K * n) * ((1 - a) ^ (K * n) * (B + V) - 2 * V) := by
      rw [hE K]
      ring
    rw [lt_div_iff₀ hBV]
    constructor
    · intro h
      by_contra h'
      push Not at h'
      nlinarith [mul_nonneg (hu0 K).le (by linarith : 0 ≤ (1 - a) ^ (K * n) * (B + V) - 2 * V)]
    · intro h
      have := mul_neg_of_pos_of_neg (hu0 K) (by linarith : (1 - a) ^ (K * n) * (B + V) - 2 * V < 0)
      linarith
  refine ⟨hE, hbelow, fun hv ↦ ?_, ?_, fun hv K ↦ ?_⟩
  · have hV0 : 0 < V := mul_pos hv hsq0
    have hpos : 0 < 2 * V / (B + V) := by positivity
    exact (hlim.eventually (gt_mem_nhds hpos)).mono fun K hK ↦ (hbelow hv K).mpr hK
  · have := ((hlim.pow 2).mul_const B).add
      ((((tendsto_const_nhds (x := (1 : ℝ))).sub hlim).pow 2).mul_const V)
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, sub_zero,
      one_pow, one_mul, zero_add] at this
    exact this.congr fun K ↦ (hE K).symm
  · have hV0 : 0 < V := mul_pos hv hsq0
    have hBV : 0 < B + V := by positivity
    have key : ∫ ω, (X (K * n) ω - μ) ^ 2 ∂P - B * V / (B + V) =
        ((1 - a) ^ (K * n) * (B + V) - V) ^ 2 / (B + V) := by
      rw [hE K]
      field_simp
      ring
    constructor
    · have := div_nonneg (sq_nonneg ((1 - a) ^ (K * n) * (B + V) - V)) hBV.le
      linarith
    · rw [← sub_eq_zero, key, div_eq_zero_iff, eq_div_iff hBV.ne']
      constructor
      · rintro (h | h)
        · have := (pow_eq_zero_iff (n := 2) two_ne_zero).mp h
          linarith
        · exact absurd h hBV.ne'
      · intro h
        left
        rw [h, sub_self]
        ring

end MathlibExt.Probability.TimeSeries.RepeatedPasses
