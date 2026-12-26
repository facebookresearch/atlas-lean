/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Concentration.Bernstein
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Probability.Independence.Integration

/-!
# Two-stage stratified sampling

The mean $\mu = \sum_i w_i \mu_i$ of an integrand over $K$ strata of weights $w_i$ is estimated
with $n$ samples. With $t_i$ samples of a stratum whose samples have variance $\sigma_i^2$, the
stratified estimate has variance $\sum_i w_i^2 \sigma_i^2 / t_i$, at least $\Sigma_w^2/n$ with
$\Sigma_w = \sum_i w_i \sigma_i$, and an allocation close to this bound needs the unknown
$\sigma_i$. A two-stage procedure takes $m \approx (n/K)^{2/3}$ pilot samples of each stratum,
estimates the standard deviations, allocates the remaining budget in proportion to $w_i$ times an
upper confidence bound on $\sigma_i$, and averages the second-stage samples only. Its mean squared
error is at most $\Sigma_w^2/n + 8\sqrt{\log n}\, K^{1/3}/n^{4/3}$. When $\Sigma_w > 0$, the extra
term is smaller than $\Sigma_w^2/n$ for (very) large $n$ (not formalized).

## Main statements

* `twoStage_stratified_sampling`: the budget, the mean and the mean squared error of the
  two-stage estimate, and the lower bound $\Sigma_w^2/n$ for fixed allocations.

## Proof

* **Independence.** The allocation $T$ is a function of the pilot samples and takes finitely many
  values $t$; the estimate $S_t$ for a fixed allocation is a function of the second-stage samples.
  The two are independent, so the mean of the estimate is $\mu$ and its mean squared error is the
  mean of $\sum_i w_i^2 \sigma_i^2 / T_i$.
* **Deviations.** By Bernstein's inequality, with $s = \sqrt{2 \log n / m}$, the average of the
  pilot samples of a stratum and their mean square deviation from $\mu_i$ are within
  $\sqrt2\,\sigma_i s + \frac23 s^2$ of $\mu_i$ and $\sigma_i^2$, except with probability $4/n^2$.
  Then the empirical standard deviation is within $r = 3s$ of $\sigma_i$.
* **Allocation.** On this event $w_i \sigma_i \le q_i$ and $Q \le \Sigma_w + 2r$, so
  $\sum_i w_i^2 \sigma_i^2 / T_i \le \Sigma_w (\Sigma_w + 2r)/N$; otherwise the sum is at most
  $1/4$.
* **Constants.** With $a = (n/K)^{1/3} \ge 3$: $m \ge a^2$, $K(m + 1) \le \frac{11}{9a} n$,
  $N \ge \frac{16}{27} n$, and the three contributions are at most $0.516$, $7.16\sqrt{\log n}$ and
  $0.112$ times $1/(an) = K^{1/3}/n^{4/3}$.

## References

* A. Carpentier and R. Munos, *Finite Time Analysis of Stratified Sampling for Monte Carlo*,
  NIPS 2011 (not read; unverified).
* A. Carpentier and R. Munos, *Minimax Number of Strata for Online Stratified Sampling: The Case
  of Noisy Samples*, Theoretical Computer Science 558, 2014 (not read; unverified).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace Cslib.MachineLearning.Bandit

/-! ### The procedure -/

-- The number `⌈(n/K)^(2/3)⌉` of pilot samples of each stratum.
@[nolint docBlame]
noncomputable def pilotSize (K n : ℕ) : ℕ := ⌈((n : ℝ) / K) ^ ((2 : ℝ) / 3)⌉₊

-- The empirical standard deviation `√((1/m) Σ_{j<m} (x_j - x̄)²)` of `x_0, …, x_{m-1}`, with
-- `x̄ = (1/m) Σ_{j<m} x_j`.
@[nolint docBlame]
noncomputable def empiricalStd (m : ℕ) (x : ℕ → ℝ) : ℝ :=
  √((m : ℝ)⁻¹ * ∑ j ∈ range m, (x j - (m : ℝ)⁻¹ * ∑ l ∈ range m, x l) ^ 2)

-- The allocation `T_i = 1 + ⌊N q_i / Q⌋` of the second stage for estimated standard deviations
-- `sd`, with `q_i = w_i (sd_i + r)`, `Q = Σ_l q_l`, the radius `r = 3 √(2 log n / m)`, the
-- number `m` of pilot samples of each stratum and `N = n - K (m + 1)`.
@[nolint docBlame]
noncomputable def secondStageAllocation (K n : ℕ) (w sd : Fin K → ℝ) : Fin K → ℕ :=
  fun i ↦ 1 + ⌊((n - K * (pilotSize K n + 1) : ℕ) : ℝ) *
    (w i * (sd i + 3 * √(2 * Real.log n / pilotSize K n))) /
      ∑ l, w l * (sd l + 3 * √(2 * Real.log n / pilotSize K n))⌋₊

-- The two-stage estimate on the outcome `ω`: the weighted sum of the means of the second-stage
-- samples `X i m, …, X i (m + T_i - 1)` of the strata, where `T` is the allocation computed from
-- the empirical standard deviations of the pilot samples `X i 0, …, X i (m - 1)`.
@[nolint docBlame]
noncomputable def twoStageEstimate {Ω : Type*} (K n : ℕ) (w : Fin K → ℝ) (X : Fin K → ℕ → Ω → ℝ)
    (ω : Ω) : ℝ :=
  ∑ i, w i * (((secondStageAllocation K n w
      (fun i ↦ empiricalStd (pilotSize K n) (fun j ↦ X i j ω)) i : ℕ) : ℝ)⁻¹ *
    ∑ l ∈ range (secondStageAllocation K n w
      (fun i ↦ empiricalStd (pilotSize K n) (fun j ↦ X i j ω)) i), X i (pilotSize K n + l) ω)

/-! ### The empirical standard deviation -/

-- The empirical variance is the mean square deviation from any `μ` minus the square of the
-- deviation of the average from `μ`.
private theorem empiricalVar_eq {m : ℕ} (hm : 0 < m) (x : ℕ → ℝ) (μ : ℝ) :
    (m : ℝ)⁻¹ * ∑ j ∈ range m, (x j - (m : ℝ)⁻¹ * ∑ l ∈ range m, x l) ^ 2 =
      (m : ℝ)⁻¹ * ∑ j ∈ range m, (x j - μ) ^ 2 - ((m : ℝ)⁻¹ * ∑ l ∈ range m, x l - μ) ^ 2 := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  set a := (m : ℝ)⁻¹ * ∑ l ∈ range m, x l with ha
  have hsum : ∑ j ∈ range m, (x j - μ) = m * (a - μ) := by
    rw [Finset.sum_sub_distrib, ha, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp
  have e : ∀ j, (x j - a) ^ 2 = (x j - μ) ^ 2 - 2 * (a - μ) * (x j - μ) + (a - μ) ^ 2 := by
    intro j
    ring
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp
  ring

-- The empirical standard deviation depends only on the first `m` values.
private theorem empiricalStd_congr {m : ℕ} {x y : ℕ → ℝ} (h : ∀ j < m, x j = y j) :
    empiricalStd m x = empiricalStd m y := by
  have hs : ∑ l ∈ range m, x l = ∑ l ∈ range m, y l :=
    Finset.sum_congr rfl fun l hl ↦ h l (Finset.mem_range.1 hl)
  simp only [empiricalStd, hs]
  congr 2
  exact Finset.sum_congr rfl fun j hj ↦ by rw [h j (Finset.mem_range.1 hj)]

-- If the average and the mean square deviation from `μ` are within `d = √2 σ s + (2/3) s²` of
-- `μ` and `σ²`, with `0 ≤ σ ≤ 1/2`, then the empirical standard deviation is within `3s` of `σ`.
private theorem abs_empiricalStd_sub_le {m : ℕ} (hm : 0 < m) (x : ℕ → ℝ) {μ σ s : ℝ}
    (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1 / 2) (hs : 0 ≤ s)
    (h1 : |(m : ℝ)⁻¹ * ∑ l ∈ range m, x l - μ| ≤ √2 * σ * s + 2 / 3 * s ^ 2)
    (h2 : |(m : ℝ)⁻¹ * ∑ j ∈ range m, (x j - μ) ^ 2 - σ ^ 2| ≤ √2 * σ * s + 2 / 3 * s ^ 2) :
    |empiricalStd m x - σ| ≤ 3 * s := by
  set A := (m : ℝ)⁻¹ * ∑ l ∈ range m, x l - μ with hA
  set V := (m : ℝ)⁻¹ * ∑ j ∈ range m, (x j - μ) ^ 2 with hV
  set a := √2 with ha
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have haa : a ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have ha1 : a ≤ 1.415 := by nlinarith
  have hvar : empiricalStd m x = √(V - A ^ 2) := by
    rw [empiricalStd, empiricalVar_eq hm x μ]
  rw [hvar]
  set d := a * σ * s + 2 / 3 * s ^ 2 with hd
  have hd0 : 0 ≤ d := by positivity
  have hA2 : A ^ 2 ≤ d ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  obtain ⟨hV1, hV2⟩ := abs_le.1 h2
  rw [abs_le]
  constructor
  · -- the lower bound
    rcases le_or_gt σ (3 * s) with hσs | hσs
    · have := Real.sqrt_nonneg (V - A ^ 2)
      linarith
    · have hs6 : s ≤ 1 / 6 := by linarith
      set e := a * σ + 2 / 3 * s with he
      have he0 : 0 ≤ e := by positivity
      have he1 : e ≤ 0.82 := by nlinarith
      have hse : s * e ^ 2 ≤ 0.68 * s := by
        have : e ^ 2 ≤ 0.68 := by nlinarith
        nlinarith
      have hkey : 0 ≤ 6 * σ - 9 * s - e - s * e ^ 2 := by nlinarith
      have hde : d = s * e := by rw [hd, he]; ring
      have hlow : (σ - 3 * s) ^ 2 ≤ V - A ^ 2 := by
        have : (σ - 3 * s) ^ 2 ≤ σ ^ 2 - d - d ^ 2 := by
          rw [hde]
          nlinarith [mul_nonneg hs hkey]
        linarith
      have := Real.sqrt_le_sqrt hlow
      rw [Real.sqrt_sq (by linarith)] at this
      linarith
  · -- the upper bound
    have hup : V - A ^ 2 ≤ (σ + s) ^ 2 := by
      have : d ≤ 2 * σ * s + s ^ 2 := by
        rw [hd]
        nlinarith [mul_nonneg hσ0 hs]
      nlinarith [sq_nonneg A]
    have := Real.sqrt_le_sqrt hup
    rw [Real.sqrt_sq (by linarith)] at this
    linarith

/-! ### The allocation -/

section Allocation

variable {K : ℕ} (N : ℕ) (r : ℝ) (w sd : Fin K → ℝ)

-- The allocation `1 + ⌊N q_i / Q⌋` for `q_i = w_i (sd_i + r)` and `Q = Σ_l q_l`.
private noncomputable def alloc (i : Fin K) : ℕ :=
  1 + ⌊(N : ℝ) * (w i * (sd i + r)) / ∑ l, w l * (sd l + r)⌋₊

-- The allocation of the procedure is this allocation.
private theorem secondStageAllocation_eq (n : ℕ) :
    secondStageAllocation K n w sd =
      alloc (n - K * (pilotSize K n + 1)) (3 * √(2 * Real.log n / pilotSize K n)) w sd := rfl

variable {N r w sd}

-- `Q ≥ r`.
private theorem sum_q_pos (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hsd : ∀ i, 0 ≤ sd i) : r ≤ ∑ l, w l * (sd l + r) := by
  calc r = ∑ l, w l * r := by rw [← Finset.sum_mul, hw1, one_mul]
    _ ≤ ∑ l, w l * (sd l + r) := Finset.sum_le_sum fun l _ ↦
        mul_le_mul_of_nonneg_left (by linarith [hsd l]) (hw0 l)

-- Every stratum gets between `1` and `N + 1` samples.
private theorem alloc_le (hr : 0 < r) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hsd : ∀ i, 0 ≤ sd i) (i : Fin K) : alloc N r w sd i ≤ N + 1 := by
  have hQ := sum_q_pos (r := r) hw0 hw1 hsd
  have hq : w i * (sd i + r) ≤ ∑ l, w l * (sd l + r) :=
    Finset.single_le_sum (f := fun l ↦ w l * (sd l + r))
      (fun l _ ↦ mul_nonneg (hw0 l) (by linarith [hsd l])) (Finset.mem_univ i)
  have : ⌊(N : ℝ) * (w i * (sd i + r)) / ∑ l, w l * (sd l + r)⌋₊ ≤ N := by
    refine Nat.floor_le_of_le ?_
    rw [div_le_iff₀ (by linarith)]
    exact mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg _)
  simp only [alloc]
  omega

-- The second stage uses at most `K + N` samples.
private theorem sum_alloc_le (hr : 0 < r) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hsd : ∀ i, 0 ≤ sd i) : ∑ i, alloc N r w sd i ≤ K + N := by
  have hQ := sum_q_pos (r := r) hw0 hw1 hsd
  have hQ0 : 0 < ∑ l, w l * (sd l + r) := by linarith
  have hreal : (∑ i, ⌊(N : ℝ) * (w i * (sd i + r)) / ∑ l, w l * (sd l + r)⌋₊ : ℝ) ≤ N := by
    calc ∑ i, (⌊(N : ℝ) * (w i * (sd i + r)) / ∑ l, w l * (sd l + r)⌋₊ : ℝ)
        ≤ ∑ i, (N : ℝ) * (w i * (sd i + r)) / ∑ l, w l * (sd l + r) :=
          Finset.sum_le_sum fun i _ ↦ Nat.floor_le (div_nonneg (mul_nonneg (Nat.cast_nonneg _)
            (mul_nonneg (hw0 i) (by linarith [hsd i]))) hQ0.le)
      _ = N := by
          rw [← Finset.sum_div, ← Finset.mul_sum, mul_div_assoc, div_self hQ0.ne', mul_one]
  have hnat : ∑ i, ⌊(N : ℝ) * (w i * (sd i + r)) / ∑ l, w l * (sd l + r)⌋₊ ≤ N := by
    exact_mod_cast hreal
  simp only [alloc, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, mul_one]
  omega

-- When the estimated standard deviations are within `r` of the true ones, the variance formula
-- of the allocation is at most `Σ_w (Σ_w + 2r) / N`.
private theorem sum_div_alloc_le (hr : 0 < r) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hsd : ∀ i, 0 ≤ sd i) {σ : Fin K → ℝ} (hσ0 : ∀ i, 0 ≤ σ i) (hN : 0 < N)
    (hgood : ∀ i, |sd i - σ i| ≤ r) :
    ∑ i, w i ^ 2 * σ i ^ 2 / alloc N r w sd i ≤
      (∑ i, w i * σ i) * ((∑ i, w i * σ i) + 2 * r) / N := by
  set Q := ∑ l, w l * (sd l + r) with hQdef
  have hQ := sum_q_pos (r := r) hw0 hw1 hsd
  have hQ0 : 0 < Q := by linarith
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hQle : Q ≤ (∑ i, w i * σ i) + 2 * r := by
    calc Q ≤ ∑ i, (w i * σ i + w i * (2 * r)) := Finset.sum_le_sum fun i _ ↦ by
          have := (abs_le.1 (hgood i)).2
          nlinarith [hw0 i]
      _ = (∑ i, w i * σ i) + 2 * r := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, hw1, one_mul]
  have hterm : ∀ i, w i ^ 2 * σ i ^ 2 / alloc N r w sd i ≤ w i * σ i * Q / N := by
    intro i
    have hT : (N : ℝ) * (w i * (sd i + r)) / Q < alloc N r w sd i := by
      simp only [alloc, Nat.cast_add, Nat.cast_one]
      linarith [Nat.lt_floor_add_one ((N : ℝ) * (w i * (sd i + r)) / Q)]
    have hT0 : (0 : ℝ) < alloc N r w sd i := by
      simp only [alloc]
      positivity
    have hq : w i * σ i ≤ w i * (sd i + r) := by
      have := (abs_le.1 (hgood i)).1
      exact mul_le_mul_of_nonneg_left (by linarith) (hw0 i)
    have hTQ : (N : ℝ) * (w i * σ i) ≤ alloc N r w sd i * Q := by
      rw [div_lt_iff₀ hQ0] at hT
      nlinarith [mul_le_mul_of_nonneg_left hq hN0.le]
    rw [div_le_div_iff₀ hT0 hN0]
    have hws : 0 ≤ w i * σ i := mul_nonneg (hw0 i) (hσ0 i)
    nlinarith [mul_le_mul_of_nonneg_left hTQ hws]
  calc ∑ i, w i ^ 2 * σ i ^ 2 / alloc N r w sd i ≤ ∑ i, w i * σ i * Q / N :=
        Finset.sum_le_sum fun i _ ↦ hterm i
    _ = (∑ i, w i * σ i) * Q / N := by rw [← Finset.sum_div, ← Finset.sum_mul]
    _ ≤ (∑ i, w i * σ i) * ((∑ i, w i * σ i) + 2 * r) / N := by
        gcongr
        exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw0 i) (hσ0 i)

-- The variance formula of any allocation with at least one sample per stratum is at most `1/4`.
private theorem sum_div_le_quarter (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) {σ : Fin K → ℝ}
    (hσ0 : ∀ i, 0 ≤ σ i) (hσ1 : ∀ i, σ i ≤ 1 / 2) (T : Fin K → ℕ) (hT : ∀ i, 1 ≤ T i) :
    ∑ i, w i ^ 2 * σ i ^ 2 / T i ≤ 1 / 4 := by
  have hw1' : ∀ i, w i ≤ 1 := fun i ↦ by
    rw [← hw1]
    exact Finset.single_le_sum (fun l _ ↦ hw0 l) (Finset.mem_univ i)
  calc ∑ i, w i ^ 2 * σ i ^ 2 / T i ≤ ∑ i, w i * (1 / 4) := Finset.sum_le_sum fun i _ ↦ by
        have hT1 : (1 : ℝ) ≤ T i := by exact_mod_cast hT i
        have h1 : w i ^ 2 * σ i ^ 2 ≤ w i * (1 / 4) := by
          have : σ i ^ 2 ≤ 1 / 4 := by nlinarith [hσ0 i, hσ1 i]
          nlinarith [hw0 i, hw1' i, sq_nonneg (σ i)]
        calc w i ^ 2 * σ i ^ 2 / T i ≤ w i ^ 2 * σ i ^ 2 := div_le_self (by positivity) hT1
          _ ≤ _ := h1
    _ = 1 / 4 := by rw [← Finset.sum_mul, hw1, one_mul]

end Allocation

/-! ### The constants -/

-- The cost of the pilot stage: `Σ_w²/N - Σ_w²/n ≤ 0.5157 / (a n)`.
private theorem term_one {a n N S : ℝ} (ha : 3 ≤ a) (hn : 0 < n) (hN16 : 16 / 27 * n ≤ N)
    (hnN : n - N ≤ 11 / (9 * a) * n) (hS0 : 0 ≤ S) (hS1 : S ≤ 1 / 2) :
    S ^ 2 / N - S ^ 2 / n ≤ 0.5157 / (a * n) := by
  have ha0 : 0 < a := by linarith
  have hN0 : 0 < N := by linarith
  have e : S ^ 2 / N - S ^ 2 / n = S ^ 2 * (n - N) / (N * n) := by field_simp
  rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
  have hS2 : S ^ 2 ≤ 1 / 4 := by nlinarith
  have hpos : 0 ≤ n - N ∨ n - N < 0 := le_or_gt 0 (n - N)
  have h1 : S ^ 2 * (n - N) ≤ 1 / 4 * (11 / (9 * a) * n) := by
    rcases hpos with hp | hp
    · exact mul_le_mul hS2 hnN hp (by norm_num)
    · have : S ^ 2 * (n - N) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg S) hp.le
      have : 0 ≤ 1 / 4 * (11 / (9 * a) * n) := by positivity
      linarith
  have h2 : 1 / 4 * (11 / (9 * a) * n) * (a * n) = 11 / 36 * n ^ 2 := by
    field_simp
    ring
  have h3 : 11 / 36 * n ^ 2 ≤ 0.5157 * (N * n) := by
    have := mul_le_mul_of_nonneg_right hN16 hn.le
    nlinarith
  calc S ^ 2 * (n - N) * (a * n) ≤ 1 / 4 * (11 / (9 * a) * n) * (a * n) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ ≤ 0.5157 * (N * n) := by rw [h2]; exact h3

-- The cost of the radius: `2 r Σ_w / N ≤ 7.16 √(log n) / (a n)`.
private theorem term_two {a n N S L m : ℝ} (ha0 : 0 < a) (hn : 0 < n) (hN16 : 16 / 27 * n ≤ N)
    (hS1 : S ≤ 1 / 2) (hsq : √(2 * L / m) ≤ 1.4143 * √L / a) :
    S * (2 * (3 * √(2 * L / m))) / N ≤ 7.16 * √L / (a * n) := by
  have hN0 : 0 < N := by nlinarith
  have hL0 : 0 ≤ √L := Real.sqrt_nonneg _
  have hr : 2 * (3 * √(2 * L / m)) ≤ 6 * (1.4143 * √L / a) := by linarith
  have hr0 : 0 ≤ 2 * (3 * √(2 * L / m)) := by positivity
  have h1 : S * (2 * (3 * √(2 * L / m))) ≤ 1 / 2 * (6 * (1.4143 * √L / a)) :=
    mul_le_mul hS1 hr hr0 (by norm_num)
  have h2 : 1 / 2 * (6 * (1.4143 * √L / a)) * (a * n) = 4.2429 * √L * n := by
    field_simp
    ring
  rw [div_le_div_iff₀ hN0 (by positivity)]
  have h3 : 4.2429 * √L * n ≤ 7.16 * √L * N := by
    have := mul_le_mul_of_nonneg_left hN16 (by positivity : (0 : ℝ) ≤ 7.16 * √L)
    nlinarith
  calc S * (2 * (3 * √(2 * L / m))) * (a * n)
      ≤ 1 / 2 * (6 * (1.4143 * √L / a)) * (a * n) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ ≤ 7.16 * √L * N := by rw [h2]; exact h3

-- The cost of the bad event: `K / n² ≤ 0.1112 / (a n)` for `n = K a³`, `a ≥ 3`.
private theorem term_three {a K n : ℝ} (ha : 3 ≤ a) (hK : 0 < K) (hn : n = K * a ^ 3) :
    K / n ^ 2 ≤ 0.1112 / (a * n) := by
  have ha0 : 0 < a := by linarith
  subst hn
  have e1 : K / (K * a ^ 3) ^ 2 = 1 / (K * a ^ 6) := by field_simp
  have e2 : 0.1112 / (a * (K * a ^ 3)) = 0.1112 / (K * a ^ 4) := by ring_nf
  rw [e1, e2, div_le_div_iff₀ (by positivity) (by positivity)]
  have : 9 ≤ a ^ 2 := by nlinarith
  have h4 : 0 < K * a ^ 4 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left this h4.le]

-- The arithmetic of the bound: for `n ≥ 27 K`, with `m` pilot samples per stratum,
-- `r = 3 √(2 log n / m)` and `N = n - K (m + 1)`, the budget fits, `N ≥ 16 n / 27`, and
-- `Σ_w (Σ_w + 2r) / N + K / n² ≤ Σ_w² / n + 8 √(log n) K^(1/3) / n^(4/3)` for `0 ≤ Σ_w ≤ 1/2`.
private theorem constants {K n : ℕ} (hK : 1 ≤ K) (hn : 27 * K ≤ n) :
    0 < pilotSize K n ∧ 1 ≤ Real.log n ∧ K * (pilotSize K n + 1) ≤ n ∧
    (16 / 27 : ℝ) * n ≤ ((n - K * (pilotSize K n + 1) : ℕ) : ℝ) ∧
    ∀ S : ℝ, 0 ≤ S → S ≤ 1 / 2 →
      S * (S + 2 * (3 * √(2 * Real.log n / pilotSize K n))) /
          ((n - K * (pilotSize K n + 1) : ℕ) : ℝ) + K / (n : ℝ) ^ 2 ≤
        S ^ 2 / n + 8 * √(Real.log n) * (K : ℝ) ^ ((1 : ℝ) / 3) / (n : ℝ) ^ ((4 : ℝ) / 3) := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have hn' : (27 : ℝ) * K ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  set y : ℝ := (n : ℝ) / K with hy
  have hy27 : 27 ≤ y := by rw [hy, le_div_iff₀ hK0]; linarith
  have hy0 : 0 < y := by linarith
  set a : ℝ := y ^ ((1 : ℝ) / 3) with ha
  have ha3 : a ^ 3 = y := by
    rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul hy0.le]
    norm_num
  have ha2 : y ^ ((2 : ℝ) / 3) = a ^ 2 := by
    rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul hy0.le]
    norm_num
  have ha0 : 0 < a := Real.rpow_pos_of_pos hy0 _
  have ha3' : 3 ≤ a := by
    by_contra h
    push Not at h
    have : a ^ 3 < 3 ^ 3 := pow_lt_pow_left₀ h ha0.le (by norm_num)
    linarith
  have hnKa : (n : ℝ) = K * a ^ 3 := by rw [ha3, hy]; field_simp
  set m := pilotSize K n with hm
  have hm1 : a ^ 2 ≤ m := by
    rw [hm, pilotSize, ← hy, ha2]
    exact Nat.le_ceil _
  have hm2 : (m : ℝ) < a ^ 2 + 1 := by
    rw [hm, pilotSize, ← hy, ha2]
    exact Nat.ceil_lt_add_one (by positivity)
  have ha9 : (9 : ℝ) ≤ a ^ 2 := by nlinarith
  have hm0 : 0 < m := by
    have : (0 : ℝ) < m := by linarith
    exact_mod_cast this
  -- `log n ≥ 1`
  have hlog : 1 ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le hn0]
    have := Real.exp_one_lt_d9
    have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
    have : (27 : ℝ) ≤ n := by linarith
    linarith
  -- the budget
  have hbud : (K : ℝ) * (m + 1) ≤ 11 / (9 * a) * n := by
    rw [hnKa]
    have h1 : (K : ℝ) * (m + 1) ≤ K * (a ^ 2 + 2) := by
      have := mul_le_mul_of_nonneg_left (by linarith : (m : ℝ) + 1 ≤ a ^ 2 + 2) hK0.le
      exact this
    have h2 : (K : ℝ) * (a ^ 2 + 2) ≤ 11 / (9 * a) * (K * a ^ 3) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      nlinarith [mul_pos hK0 ha0]
    linarith
  have hbud' : (K : ℝ) * (m + 1) ≤ 11 / 27 * n := by
    have : 11 / (9 * a) ≤ 11 / 27 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    nlinarith
  have hbudN : K * (m + 1) ≤ n := by
    have : ((K * (m + 1) : ℕ) : ℝ) ≤ n := by push_cast; linarith
    exact_mod_cast this
  set N := n - K * (m + 1) with hN
  have hNr : (N : ℝ) = n - K * (m + 1) := by
    rw [hN, Nat.cast_sub hbudN]
    push_cast
    ring
  have hN16 : (16 / 27 : ℝ) * n ≤ N := by rw [hNr]; linarith
  refine ⟨hm0, hlog, hbudN, hN16, fun S hS0 hS1 ↦ ?_⟩
  have hN0 : (0 : ℝ) < N := by linarith
  set L := Real.log n with hL
  -- the radius
  have hsqrt : √(2 * L / m) ≤ √(2 * L) / a := by
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm0
    have : 2 * L / m ≤ 2 * L / a ^ 2 :=
      div_le_div_of_nonneg_left (by linarith) (by positivity) hm1
    calc √(2 * L / m) ≤ √(2 * L / a ^ 2) := Real.sqrt_le_sqrt this
      _ = √(2 * L) / a := by rw [Real.sqrt_div' _ (by positivity), Real.sqrt_sq ha0.le]
  have hsqrt2 : √(2 * L) ≤ 1.4143 * √L := by
    rw [Real.sqrt_mul (by norm_num)]
    have : √(2 : ℝ) ≤ 1.4143 := by
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    exact mul_le_mul_of_nonneg_right this (Real.sqrt_nonneg _)
  have hL1 : 1 ≤ √L := by
    rw [show (1 : ℝ) = √1 by simp]
    exact Real.sqrt_le_sqrt hlog
  -- the rate
  have hrate : (K : ℝ) ^ ((1 : ℝ) / 3) / (n : ℝ) ^ ((4 : ℝ) / 3) = 1 / (a * n) := by
    rw [ha, hy, Real.div_rpow (by positivity) hK0.le, show (4 : ℝ) / 3 = 1 / 3 + 1 by norm_num,
      Real.rpow_add hn0, Real.rpow_one]
    have : (0 : ℝ) < (n : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hn0 _
    have : (0 : ℝ) < (K : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hK0 _
    field_simp
  rw [show 8 * √L * (K : ℝ) ^ ((1 : ℝ) / 3) / (n : ℝ) ^ ((4 : ℝ) / 3) =
    8 * √L * ((K : ℝ) ^ ((1 : ℝ) / 3) / (n : ℝ) ^ ((4 : ℝ) / 3)) by ring, hrate]
  -- the three terms
  have hnN : (n : ℝ) - N ≤ 11 / (9 * a) * n := by rw [hNr]; linarith
  have t1 := term_one ha3' hn0 hN16 hnN hS0 hS1
  have t2 := term_two ha0 hn0 hN16 hS1
    (hsqrt.trans (div_le_div_of_nonneg_right hsqrt2 ha0.le))
  have t3 := term_three ha3' hK0 hnKa
  have e : S * (S + 2 * (3 * √(2 * L / m))) / N =
      S ^ 2 / N + S * (2 * (3 * √(2 * L / m))) / N := by
    ring
  have hfin : 0.5157 / (a * n) + 7.16 * √L / (a * n) + 0.1112 / (a * n) ≤
      8 * √L * (1 / (a * n)) := by
    rw [← add_div, ← add_div, mul_one_div, div_le_div_iff_of_pos_right (by positivity)]
    linarith
  rw [e]
  linarith

/-! ### One stratum -/

section OneStratum

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

-- A bounded measurable function is integrable.
private theorem integrable_of_abs_le {f : Ω → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ ω, |f ω| ≤ C) : Integrable f P :=
  Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ fun ω ↦ by
    rw [Real.norm_eq_abs]; exact hC ω)

-- Bernstein's inequality for `m` independent centered variables bounded by `1` with total second
-- moment at most `m σ²`: the sum reaches `m d`, `d = √2 σ s + (2/3) s²`, with probability at most
-- `2 exp(-m s²)`.
private theorem measure_le_abs_sum {m : ℕ} {Y : Fin m → Ω → ℝ} (hY : iIndepFun Y P)
    (hYm : ∀ j, Measurable (Y j)) (hmean : ∀ j, ∫ ω, Y j ω ∂P = 0) (hbdd : ∀ j ω, |Y j ω| ≤ 1)
    {σ s : ℝ} (hσ0 : 0 ≤ σ) (hs : 0 ≤ s) (hvar : ∑ j, ∫ ω, (Y j ω) ^ 2 ∂P ≤ m * σ ^ 2) :
    P {ω | m * (√2 * σ * s + 2 / 3 * s ^ 2) ≤ |∑ j, Y j ω|} ≤
      ENNReal.ofReal (2 * Real.exp (-(m * s ^ 2))) := by
  set d := √2 * σ * s + 2 / 3 * s ^ 2 with hd
  have hd0 : 0 ≤ d := by positivity
  refine (bernstein_inequality zero_le_one (by positivity) hY hYm hmean
    (fun j ↦ ae_of_all _ (hbdd j)) hvar).trans (ENNReal.ofReal_le_ofReal ?_)
  gcongr
  -- `m s² ≤ (m d)² / (2 (m σ² + m d / 3))`
  set D := 2 * (m * σ ^ 2 + 1 * (m * d) / 3) with hD
  have hD0 : 0 ≤ D := by positivity
  have ha0 : 0 ≤ √(2 : ℝ) := Real.sqrt_nonneg _
  have haa : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : m * s ^ 2 * D ≤ (m * d) ^ 2 := by
    have e : (m * d) ^ 2 - m * s ^ 2 * D = (m : ℝ) ^ 2 * (2 * √2 / 3 * σ * s ^ 3) := by
      rw [hD, hd]
      ring_nf
      rw [haa]
      ring
    have : 0 ≤ (m : ℝ) ^ 2 * (2 * √2 / 3 * σ * s ^ 3) := by positivity
    linarith
  rcases hD0.eq_or_lt with hD0 | hD0
  · -- `D = 0` forces `s = 0`
    have hdz : (m : ℝ) * d = 0 := by
      have : (m : ℝ) * σ ^ 2 + 1 * (m * d) / 3 = 0 := by linarith
      have h1 : 0 ≤ (m : ℝ) * σ ^ 2 := by positivity
      have h2 : 0 ≤ (m : ℝ) * d := by positivity
      linarith
    have : (m : ℝ) * s ^ 2 = 0 := by
      have h3 : (m : ℝ) * (2 / 3 * s ^ 2) ≤ m * d := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        rw [hd]
        have : 0 ≤ √2 * σ * s := by positivity
        linarith
      have h4 : 0 ≤ (m : ℝ) * s ^ 2 := by positivity
      linarith
    rw [this, ← hD0, div_zero]
  · rw [le_div_iff₀ hD0]
    exact key

variable {K : ℕ} {X : Fin K → ℕ → Ω → ℝ} {μ σ : Fin K → ℝ}

-- The means lie in `[0, 1]`.
private theorem mean_mem (hXm : ∀ i j, Measurable (X i j))
    (hX01 : ∀ i j ω, X i j ω ∈ Set.Icc (0 : ℝ) 1) (hmean : ∀ i j, ∫ ω, X i j ω ∂P = μ i)
    (i : Fin K) : 0 ≤ μ i ∧ μ i ≤ 1 := by
  rw [← hmean i 0]
  refine ⟨integral_nonneg fun ω ↦ (hX01 i 0 ω).1, ?_⟩
  calc ∫ ω, X i 0 ω ∂P ≤ ∫ _ω, (1 : ℝ) ∂P :=
        integral_mono (integrable_of_abs_le (hXm i 0) (C := 1) fun ω ↦ by
          rw [abs_le]; constructor <;> linarith [(hX01 i 0 ω).1, (hX01 i 0 ω).2])
          (integrable_const _) fun ω ↦ (hX01 i 0 ω).2
    _ = 1 := by simp

-- A centered sample has absolute value at most `1`.
private theorem abs_sub_mean_le (hXm : ∀ i j, Measurable (X i j))
    (hX01 : ∀ i j ω, X i j ω ∈ Set.Icc (0 : ℝ) 1) (hmean : ∀ i j, ∫ ω, X i j ω ∂P = μ i)
    (i : Fin K) (j : ℕ) (ω : Ω) : |X i j ω - μ i| ≤ 1 := by
  have := mean_mem hXm hX01 hmean i
  rw [abs_le]
  constructor <;> linarith [(hX01 i j ω).1, (hX01 i j ω).2]

-- The standard deviations are at most `1/2`: `σ² ≤ μ - μ² ≤ 1/4`.
private theorem sigma_le_half (hXm : ∀ i j, Measurable (X i j))
    (hX01 : ∀ i j ω, X i j ω ∈ Set.Icc (0 : ℝ) 1) (hmean : ∀ i j, ∫ ω, X i j ω ∂P = μ i)
    (hvar : ∀ i j, ∫ ω, (X i j ω - μ i) ^ 2 ∂P = σ i ^ 2) (i : Fin K) :
    σ i ≤ 1 / 2 := by
  have hint : Integrable (X i 0) P := integrable_of_abs_le (hXm i 0) (C := 1) fun ω ↦ by
    rw [abs_le]; constructor <;> linarith [(hX01 i 0 ω).1, (hX01 i 0 ω).2]
  have h1 : σ i ^ 2 ≤ μ i - μ i ^ 2 := by
    rw [← hvar i 0]
    calc ∫ ω, (X i 0 ω - μ i) ^ 2 ∂P ≤ ∫ ω, ((1 - 2 * μ i) * X i 0 ω + μ i ^ 2) ∂P := by
          refine integral_mono (integrable_of_abs_le (((hXm i 0).sub_const _).pow_const 2)
            (C := 1) fun ω ↦ ?_) ((hint.const_mul _).add (integrable_const _)) fun ω ↦ ?_
          · have := abs_sub_mean_le hXm hX01 hmean i 0 ω
            rw [abs_pow]
            nlinarith [abs_nonneg (X i 0 ω - μ i)]
          · have h0 := (hX01 i 0 ω).1
            have h1 := (hX01 i 0 ω).2
            nlinarith
      _ = μ i - μ i ^ 2 := by
          rw [integral_add (hint.const_mul _) (integrable_const _), integral_const_mul,
            hmean i 0]
          simp
          ring
  have hμ := mean_mem hXm hX01 hmean i
  nlinarith [sq_nonneg (μ i - 1 / 2), sq_nonneg (σ i - 1 / 2)]

-- Products of two different centered samples have mean `0`.
private theorem integral_mul_centered (hXm : ∀ i j, Measurable (X i j))
    (hind : iIndepFun (fun p : Fin K × ℕ ↦ X p.1 p.2) P)
    (hX01 : ∀ i j ω, X i j ω ∈ Set.Icc (0 : ℝ) 1) (hmean : ∀ i j, ∫ ω, X i j ω ∂P = μ i)
    {p q : Fin K × ℕ} (hpq : p ≠ q) :
    ∫ ω, (X p.1 p.2 ω - μ p.1) * (X q.1 q.2 ω - μ q.1) ∂P = 0 := by
  have hi : IndepFun (fun ω ↦ X p.1 p.2 ω - μ p.1) (fun ω ↦ X q.1 q.2 ω - μ q.1) P :=
    (hind.indepFun hpq).comp (measurable_id.sub_const _) (measurable_id.sub_const _)
  rw [IndepFun.integral_fun_mul_eq_mul_integral hi
    ((hXm _ _).sub_const _).aestronglyMeasurable ((hXm _ _).sub_const _).aestronglyMeasurable]
  have hint : Integrable (X p.1 p.2) P := integrable_of_abs_le (hXm _ _) (C := 1) fun ω ↦ by
    rw [abs_le]; constructor <;> linarith [(hX01 p.1 p.2 ω).1, (hX01 p.1 p.2 ω).2]
  rw [integral_sub hint (integrable_const _), hmean]
  simp

-- The mean square of a weighted sum of centered second-stage samples:
-- `E(Σ_i Σ_{l < t_i} c_i (X_{i, m+l} - μ_i))² = Σ_i c_i² t_i σ_i²`.
private theorem integral_sq_sum_centered (hXm : ∀ i j, Measurable (X i j))
    (hind : iIndepFun (fun p : Fin K × ℕ ↦ X p.1 p.2) P)
    (hX01 : ∀ i j ω, X i j ω ∈ Set.Icc (0 : ℝ) 1) (hmean : ∀ i j, ∫ ω, X i j ω ∂P = μ i)
    (hvar : ∀ i j, ∫ ω, (X i j ω - μ i) ^ 2 ∂P = σ i ^ 2) (m : ℕ) (t : Fin K → ℕ)
    (c : Fin K → ℝ) :
    ∫ ω, (∑ i, ∑ l ∈ range (t i), c i * (X i (m + l) ω - μ i)) ^ 2 ∂P =
      ∑ i, c i ^ 2 * t i * σ i ^ 2 := by
  classical
  set Y : Fin K → ℕ → Ω → ℝ := fun i l ω ↦ X i (m + l) ω - μ i with hY
  have hYm : ∀ i l, Measurable (Y i l) := fun i l ↦ (hXm _ _).sub_const _
  have hYb : ∀ i l ω, |Y i l ω| ≤ 1 := fun i l ω ↦ abs_sub_mean_le hXm hX01 hmean i _ ω
  have hprod : ∀ i l i' l', ∫ ω, c i * Y i l ω * (c i' * Y i' l' ω) ∂P =
      if i = i' ∧ l = l' then c i ^ 2 * σ i ^ 2 else 0 := by
    intro i l i' l'
    have e : (fun ω ↦ c i * Y i l ω * (c i' * Y i' l' ω)) =
        fun ω ↦ (c i * c i') * (Y i l ω * Y i' l' ω) := by
      funext ω; ring
    rw [e, integral_const_mul]
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ := h
      have e2 : (fun ω ↦ Y i l ω * Y i l ω) = fun ω ↦ (X i (m + l) ω - μ i) ^ 2 := by
        funext ω; rw [hY]; ring
      rw [e2, hvar]
      ring
    · have hne : ((i, m + l) : Fin K × ℕ) ≠ (i', m + l') := by
        intro heq
        simp only [Prod.mk.injEq] at heq
        exact h ⟨heq.1, by omega⟩
      have := integral_mul_centered hXm hind hX01 hmean hne
      simp only at this
      rw [show (fun ω ↦ Y i l ω * Y i' l' ω) =
        fun ω ↦ (X i (m + l) ω - μ i) * (X i' (m + l') ω - μ i') from rfl, this, mul_zero]
  have hint : ∀ i l i' l', Integrable (fun ω ↦ c i * Y i l ω * (c i' * Y i' l' ω)) P := by
    intro i l i' l'
    refine integrable_of_abs_le (((hYm i l).const_mul _).mul ((hYm i' l').const_mul _))
      (C := |c i| * |c i'|) fun ω ↦ ?_
    rw [abs_mul, abs_mul, abs_mul]
    have h1 := hYb i l ω
    have h2 := hYb i' l' ω
    calc |c i| * |Y i l ω| * (|c i'| * |Y i' l' ω|) ≤ |c i| * 1 * (|c i'| * 1) := by gcongr
      _ = |c i| * |c i'| := by ring
  have hexp : (fun ω ↦ (∑ i, ∑ l ∈ range (t i), c i * Y i l ω) ^ 2) =
      fun ω ↦ ∑ i, ∑ l ∈ range (t i), ∑ i', ∑ l' ∈ range (t i'),
        c i * Y i l ω * (c i' * Y i' l' ω) := by
    funext ω
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [Finset.sum_mul_sum]
    rw [Finset.sum_comm]
  change ∫ ω, (∑ i, ∑ l ∈ range (t i), c i * Y i l ω) ^ 2 ∂P = _
  rw [hexp, integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun l _ ↦
    integrable_finsetSum _ fun i' _ ↦ integrable_finsetSum _ fun l' _ ↦ hint i l i' l']
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun l _ ↦ integrable_finsetSum _ fun i' _ ↦
    integrable_finsetSum _ fun l' _ ↦ hint i l i' l']
  have hinner : ∀ l ∈ range (t i), ∫ ω, ∑ i', ∑ l' ∈ range (t i'),
      c i * Y i l ω * (c i' * Y i' l' ω) ∂P = c i ^ 2 * σ i ^ 2 := by
    intro l hl
    rw [integral_finsetSum _ fun i' _ ↦ integrable_finsetSum _ fun l' _ ↦ hint i l i' l']
    simp_rw [integral_finsetSum _ fun l' _ ↦ hint i l _ l', hprod]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single l]
      · simp
      · intro l' _ hl'
        simp [Ne.symm hl']
      · intro h
        exact absurd hl h
    · intro i' _ hi'
      simp [Ne.symm hi']
    · simp
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

-- With probability at least `1 - 4 exp(-m s²)`, the sums of the first `m` centered samples of
-- the stratum `i` and of their squares minus `σ_i²` stay below `m d`, `d = √2 σ_i s + (2/3) s²`.
private theorem measure_bad_le (hXm : ∀ i j, Measurable (X i j))
    (hind : iIndepFun (fun p : Fin K × ℕ ↦ X p.1 p.2) P)
    (hX01 : ∀ i j ω, X i j ω ∈ Set.Icc (0 : ℝ) 1) (hmean : ∀ i j, ∫ ω, X i j ω ∂P = μ i)
    (hσ0 : ∀ i, 0 ≤ σ i) (hvar : ∀ i j, ∫ ω, (X i j ω - μ i) ^ 2 ∂P = σ i ^ 2) (i : Fin K)
    (m : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    P ({ω | m * (√2 * σ i * s + 2 / 3 * s ^ 2) ≤ |∑ j : Fin m, (X i j ω - μ i)|} ∪
      {ω | m * (√2 * σ i * s + 2 / 3 * s ^ 2) ≤
        |∑ j : Fin m, ((X i j ω - μ i) ^ 2 - σ i ^ 2)|}) ≤
      ENNReal.ofReal (4 * Real.exp (-(m * s ^ 2))) := by
  have hinj : Function.Injective (fun j : Fin m ↦ ((i, (j : ℕ)) : Fin K × ℕ)) := by
    intro a b h
    simp only [Prod.mk.injEq] at h
    exact Fin.ext h.2
  have hpre := hind.precomp hinj
  have hσ1 := sigma_le_half hXm hX01 hmean hvar i
  have hb := abs_sub_mean_le hXm hX01 hmean i
  have hintX : ∀ j, Integrable (X i j) P := fun j ↦ integrable_of_abs_le (hXm i j) (C := 1)
    fun ω ↦ by rw [abs_le]; constructor <;> linarith [(hX01 i j ω).1, (hX01 i j ω).2]
  have hintY2 : ∀ j, Integrable (fun ω ↦ (X i j ω - μ i) ^ 2) P := fun j ↦
    integrable_of_abs_le (((hXm i j).sub_const _).pow_const 2) (C := 1) fun ω ↦ by
      rw [abs_pow]
      have := hb j ω
      nlinarith [abs_nonneg (X i j ω - μ i)]
  -- the centered samples
  have h1 : P {ω | m * (√2 * σ i * s + 2 / 3 * s ^ 2) ≤ |∑ j : Fin m, (X i j ω - μ i)|} ≤
      ENNReal.ofReal (2 * Real.exp (-(m * s ^ 2))) := by
    refine measure_le_abs_sum (Y := fun (j : Fin m) ω ↦ X i j ω - μ i)
      (hpre.comp (fun _ x ↦ x - μ i) fun _ ↦ measurable_id.sub_const _)
      (fun j ↦ (hXm i j).sub_const _) (fun j ↦ ?_) (fun j ω ↦ hb j ω) (hσ0 i) hs ?_
    · rw [integral_sub (hintX j) (integrable_const _), hmean]
      simp
    · simp only [hvar, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        le_refl]
  -- the squares
  have h2 : P {ω | m * (√2 * σ i * s + 2 / 3 * s ^ 2) ≤
      |∑ j : Fin m, ((X i j ω - μ i) ^ 2 - σ i ^ 2)|} ≤
      ENNReal.ofReal (2 * Real.exp (-(m * s ^ 2))) := by
    refine measure_le_abs_sum (Y := fun (j : Fin m) ω ↦ (X i j ω - μ i) ^ 2 - σ i ^ 2)
      (hpre.comp (fun _ x ↦ (x - μ i) ^ 2 - σ i ^ 2) fun _ ↦
        ((measurable_id.sub_const _).pow_const 2).sub_const _)
      (fun j ↦ (((hXm i j).sub_const _).pow_const 2).sub_const _) (fun j ↦ ?_)
      (fun j ω ↦ ?_) (hσ0 i) hs ?_
    · rw [integral_sub (hintY2 j) (integrable_const _), hvar]
      simp
    · have := hb j ω
      have h0 : 0 ≤ (X i j ω - μ i) ^ 2 := sq_nonneg _
      have h1' : (X i j ω - μ i) ^ 2 ≤ 1 := by
        rw [← sq_abs]; nlinarith [abs_nonneg (X i j ω - μ i)]
      have hs2 : σ i ^ 2 ≤ 1 := by nlinarith [hσ0 i]
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (σ i)]
    · have hj : ∀ j : Fin m, ∫ ω, ((X i j ω - μ i) ^ 2 - σ i ^ 2) ^ 2 ∂P ≤ σ i ^ 2 := by
        intro j
        calc ∫ ω, ((X i j ω - μ i) ^ 2 - σ i ^ 2) ^ 2 ∂P
            ≤ ∫ ω, ((1 - 2 * σ i ^ 2) * (X i j ω - μ i) ^ 2 + σ i ^ 4) ∂P := by
              refine integral_mono (integrable_of_abs_le
                ((((hXm i j).sub_const _).pow_const 2).sub_const _ |>.pow_const 2) (C := 1)
                fun ω ↦ ?_) (((hintY2 j).const_mul _).add (integrable_const _)) fun ω ↦ ?_
              · have := hb j ω
                have h1' : (X i j ω - μ i) ^ 2 ≤ 1 := by
                  rw [← sq_abs]; nlinarith [abs_nonneg (X i j ω - μ i)]
                have hs2 : σ i ^ 2 ≤ 1 / 4 := by nlinarith [hσ0 i]
                rw [abs_pow, sq_abs]
                nlinarith [sq_nonneg (X i j ω - μ i), sq_nonneg (σ i)]
              · have := hb j ω
                have h1' : (X i j ω - μ i) ^ 2 ≤ 1 := by
                  rw [← sq_abs]; nlinarith [abs_nonneg (X i j ω - μ i)]
                nlinarith [sq_nonneg (X i j ω - μ i)]
          _ = σ i ^ 2 - σ i ^ 4 := by
              rw [integral_add ((hintY2 j).const_mul _) (integrable_const _), integral_const_mul,
                hvar]
              simp
              ring
          _ ≤ σ i ^ 2 := by nlinarith [sq_nonneg (σ i ^ 2)]
      calc ∑ j : Fin m, ∫ ω, ((X i j ω - μ i) ^ 2 - σ i ^ 2) ^ 2 ∂P ≤ ∑ _j : Fin m, σ i ^ 2 :=
            Finset.sum_le_sum fun j _ ↦ hj j
        _ = m * σ i ^ 2 := by simp
  calc _ ≤ P {ω | m * (√2 * σ i * s + 2 / 3 * s ^ 2) ≤ |∑ j : Fin m, (X i j ω - μ i)|} +
        P {ω | m * (√2 * σ i * s + 2 / 3 * s ^ 2) ≤
          |∑ j : Fin m, ((X i j ω - μ i) ^ 2 - σ i ^ 2)|} := measure_union_le _ _
    _ ≤ ENNReal.ofReal (2 * Real.exp (-(m * s ^ 2))) +
        ENNReal.ofReal (2 * Real.exp (-(m * s ^ 2))) := add_le_add h1 h2
    _ = ENNReal.ofReal (4 * Real.exp (-(m * s ^ 2))) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        ring_nf

end OneStratum

/-! ### The second stage for a fixed allocation -/

section FixedAllocation

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {K : ℕ} {X : Fin K → ℕ → Ω → ℝ} {μ σ : Fin K → ℝ}

-- The estimate with the allocation `t` used in the second stage, whatever the pilot samples.
private noncomputable def stageMean (K n : ℕ) (w : Fin K → ℝ) (X : Fin K → ℕ → Ω → ℝ)
    (t : Fin K → ℕ) (ω : Ω) : ℝ :=
  ∑ i, w i * ((t i : ℝ)⁻¹ * ∑ l ∈ range (t i), X i (pilotSize K n + l) ω)

-- The allocation computed from the pilot samples on the outcome `ω`.
private noncomputable def allocOf (K n : ℕ) (w : Fin K → ℝ) (X : Fin K → ℕ → Ω → ℝ) (ω : Ω) :
    Fin K → ℕ :=
  secondStageAllocation K n w (fun i ↦ empiricalStd (pilotSize K n) (fun j ↦ X i j ω))

omit [MeasurableSpace Ω] in
-- The two-stage estimate is the estimate for the allocation computed from the pilot samples.
private theorem twoStageEstimate_eq (K n : ℕ) (w : Fin K → ℝ) (X : Fin K → ℕ → Ω → ℝ) (ω : Ω) :
    twoStageEstimate K n w X ω = stageMean K n w X (allocOf K n w X ω) ω := rfl

omit [MeasurableSpace Ω] in
-- With at least one sample per stratum, the estimate lies in `[0, 1]`.
private theorem stageMean_mem (hX01 : ∀ i j ω, X i j ω ∈ Set.Icc (0 : ℝ) 1) (n : ℕ)
    {w : Fin K → ℝ} (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) {t : Fin K → ℕ}
    (ht : ∀ i, 1 ≤ t i) (ω : Ω) : stageMean K n w X t ω ∈ Set.Icc (0 : ℝ) 1 := by
  have hin : ∀ i, (t i : ℝ)⁻¹ * ∑ l ∈ range (t i), X i (pilotSize K n + l) ω ∈
      Set.Icc (0 : ℝ) 1 := by
    intro i
    have ht0 : (0 : ℝ) < t i := by exact_mod_cast ht i
    constructor
    · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun l _ ↦ (hX01 _ _ ω).1)
    · rw [inv_mul_le_iff₀ ht0, mul_one]
      calc ∑ l ∈ range (t i), X i (pilotSize K n + l) ω ≤ ∑ _l ∈ range (t i), (1 : ℝ) :=
            Finset.sum_le_sum fun l _ ↦ (hX01 _ _ ω).2
        _ = t i := by simp
  constructor
  · exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw0 i) (hin i).1
  · calc stageMean K n w X t ω ≤ ∑ i, w i * 1 :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hin i).2 (hw0 i)
      _ = 1 := by simp [hw1]

-- The estimate for a fixed allocation is measurable.
private theorem measurable_stageMean (hXm : ∀ i j, Measurable (X i j)) (n : ℕ) (w : Fin K → ℝ)
    (t : Fin K → ℕ) : Measurable (stageMean K n w X t) :=
  Finset.measurable_sum _ fun _ _ ↦ measurable_const.mul (measurable_const.mul
    (Finset.measurable_sum _ fun _ _ ↦ hXm _ _))

-- For a fixed allocation `t` with `t_i ≥ 1`, the estimate has mean `Σ w_i μ_i`.
private theorem integral_stageMean (hXm : ∀ i j, Measurable (X i j))
    (hX01 : ∀ i j ω, X i j ω ∈ Set.Icc (0 : ℝ) 1) (hmean : ∀ i j, ∫ ω, X i j ω ∂P = μ i)
    (n : ℕ) (w : Fin K → ℝ) {t : Fin K → ℕ} (ht : ∀ i, 1 ≤ t i) :
    ∫ ω, stageMean K n w X t ω ∂P = ∑ i, w i * μ i := by
  have hint : ∀ i j, Integrable (X i j) P := fun i j ↦ integrable_of_abs_le (hXm i j) (C := 1)
    fun ω ↦ by rw [abs_le]; constructor <;> linarith [(hX01 i j ω).1, (hX01 i j ω).2]
  simp only [stageMean]
  rw [integral_finsetSum _ fun i _ ↦ ((integrable_finsetSum _ fun l _ ↦ hint _ _).const_mul
    _).const_mul _]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_const_mul, integral_const_mul, integral_finsetSum _ fun l _ ↦ hint _ _]
  simp only [hmean, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have ht0 : (t i : ℝ) ≠ 0 := by have := ht i; positivity
  field_simp

-- For a fixed allocation `t` with `t_i ≥ 1`, the estimate has mean squared error
-- `Σ w_i² σ_i² / t_i`.
private theorem integral_sq_stageMean (hXm : ∀ i j, Measurable (X i j))
    (hind : iIndepFun (fun p : Fin K × ℕ ↦ X p.1 p.2) P)
    (hX01 : ∀ i j ω, X i j ω ∈ Set.Icc (0 : ℝ) 1) (hmean : ∀ i j, ∫ ω, X i j ω ∂P = μ i)
    (hvar : ∀ i j, ∫ ω, (X i j ω - μ i) ^ 2 ∂P = σ i ^ 2) (n : ℕ) (w : Fin K → ℝ)
    {t : Fin K → ℕ} (ht : ∀ i, 1 ≤ t i) :
    ∫ ω, (stageMean K n w X t ω - ∑ i, w i * μ i) ^ 2 ∂P = ∑ i, w i ^ 2 * σ i ^ 2 / t i := by
  have e : ∀ ω, stageMean K n w X t ω - ∑ i, w i * μ i =
      ∑ i, ∑ l ∈ range (t i), w i / t i * (X i (pilotSize K n + l) ω - μ i) := by
    intro ω
    simp only [stageMean, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have ht0 : (t i : ℝ) ≠ 0 := by have := ht i; positivity
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, ← Finset.mul_sum]
    field_simp
  simp_rw [e]
  rw [integral_sq_sum_centered hXm hind hX01 hmean hvar]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have ht0 : (t i : ℝ) ≠ 0 := by have := ht i; positivity
  field_simp

-- A family of values indexed by a finite set of pairs, extended by `0` to all pairs.
private noncomputable def extend (S : Finset (Fin K × ℕ)) (y : S → ℝ) (i : Fin K) (j : ℕ) : ℝ :=
  if h : ((i, j) : Fin K × ℕ) ∈ S then y ⟨(i, j), h⟩ else 0

omit [MeasurableSpace Ω] [IsProbabilityMeasure P] in
-- An extended family is measurable in the family.
private theorem measurable_extend (S : Finset (Fin K × ℕ)) (i : Fin K) (j : ℕ) :
    Measurable fun y : S → ℝ ↦ extend S y i j := by
  by_cases h : ((i, j) : Fin K × ℕ) ∈ S
  · simp only [extend, h, dite_true]
    exact measurable_pi_apply _
  · simp only [extend, h, dite_false]
    exact measurable_const

omit [MeasurableSpace Ω] [IsProbabilityMeasure P] in
-- Extending the samples indexed by `S` gives back the samples at the pairs of `S`.
private theorem extend_eq (S : Finset (Fin K × ℕ)) (ω : Ω) {i : Fin K} {j : ℕ}
    (h : ((i, j) : Fin K × ℕ) ∈ S) :
    extend S (fun q ↦ X (q : Fin K × ℕ).1 (q : Fin K × ℕ).2 ω) i j = X i j ω := by
  simp only [extend, h, dite_true]

omit [MeasurableSpace Ω] in
-- The allocation is a measurable function of the pilot samples.
private theorem exists_pilot_factor (N m : ℕ) (r : ℝ) (w : Fin K → ℝ) :
    ∃ φ : ((univ ×ˢ range m : Finset (Fin K × ℕ)) → ℝ) → Fin K → ℕ, Measurable φ ∧
      ∀ ω : Ω, φ (fun q ↦ X (q : Fin K × ℕ).1 (q : Fin K × ℕ).2 ω) =
        alloc N r w (fun i ↦ empiricalStd m (fun j ↦ X i j ω)) := by
  set S : Finset (Fin K × ℕ) := univ ×ˢ range m with hS
  have hsdm : ∀ i, Measurable fun y : S → ℝ ↦ empiricalStd m (fun j ↦ extend S y i j) :=
    fun i ↦ Real.continuous_sqrt.measurable.comp (measurable_const.mul
      (Finset.measurable_sum _ fun j _ ↦
      ((measurable_extend S i j).sub (measurable_const.mul (Finset.measurable_sum _ fun l _ ↦
        measurable_extend S i l))).pow_const 2))
  refine ⟨fun y ↦ alloc N r w (fun i ↦ empiricalStd m (fun j ↦ extend S y i j)), ?_, ?_⟩
  · refine measurable_pi_iff.2 fun i ↦ ?_
    refine (measurable_of_countable (fun k : ℕ ↦ 1 + k)).comp (Nat.measurable_floor.comp ?_)
    exact (measurable_const.mul (measurable_const.mul ((hsdm i).add measurable_const))).div
      (Finset.measurable_sum _ fun l _ ↦ measurable_const.mul ((hsdm l).add measurable_const))
  · intro ω
    have e : (fun i ↦ empiricalStd m
        (fun j ↦ extend S (fun q ↦ X (q : Fin K × ℕ).1 (q : Fin K × ℕ).2 ω) i j)) =
        fun i ↦ empiricalStd m (fun j ↦ X i j ω) := by
      funext i
      refine empiricalStd_congr fun j hj ↦ extend_eq S ω ?_
      simp [hS, hj]
    simp only [e]

omit [MeasurableSpace Ω] in
-- For an allocation with at most `B` samples per stratum, the estimate is a measurable function
-- of the second-stage samples.
private theorem exists_second_factor (n m B : ℕ) (hm : m = pilotSize K n) (w : Fin K → ℝ)
    (t : Fin K → ℕ) (ht : ∀ i, t i ≤ B) :
    ∃ ψ : ((univ ×ˢ Ico m (m + B) : Finset (Fin K × ℕ)) → ℝ) → ℝ, Measurable ψ ∧
      ∀ ω : Ω, ψ (fun q ↦ X (q : Fin K × ℕ).1 (q : Fin K × ℕ).2 ω) = stageMean K n w X t ω := by
  set S : Finset (Fin K × ℕ) := univ ×ˢ Ico m (m + B) with hS
  refine ⟨fun z ↦ ∑ i, w i * ((t i : ℝ)⁻¹ * ∑ l ∈ range (t i), extend S z i (m + l)),
    Finset.measurable_sum _ fun i _ ↦ measurable_const.mul (measurable_const.mul
      (Finset.measurable_sum _ fun l _ ↦ measurable_extend S i (m + l))), fun ω ↦ ?_⟩
  simp only [stageMean, ← hm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 2
  refine Finset.sum_congr rfl fun l hl ↦ extend_eq S ω ?_
  have hl' := Finset.mem_range.1 hl
  have hti := ht i
  simp only [hS, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_Ico]
  omega

omit [IsProbabilityMeasure P] in
-- For independent `Y₁` and `Y₂`, `E[1{Y₁ ∈ A} g(Y₂)] = P(Y₁ ∈ A) E g(Y₂)`.
private theorem integral_indicator_indep {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {Y₁ : Ω → α} {Y₂ : Ω → β} (hY : IndepFun Y₁ Y₂ P) (hY₁ : Measurable Y₁)
    (hY₂ : Measurable Y₂) {A : Set α} (hA : MeasurableSet A) {g : β → ℝ} (hg : Measurable g) :
    ∫ ω, (Y₁ ⁻¹' A).indicator (fun ω ↦ g (Y₂ ω)) ω ∂P = P.real (Y₁ ⁻¹' A) * ∫ ω, g (Y₂ ω) ∂P := by
  classical
  have hf₁ : Measurable (A.indicator (fun _ ↦ (1 : ℝ))) := measurable_const.indicator hA
  have heq : (Y₁ ⁻¹' A).indicator (fun ω ↦ g (Y₂ ω)) =
      fun ω ↦ (A.indicator (fun _ ↦ (1 : ℝ)) ∘ Y₁) ω * (g ∘ Y₂) ω := by
    funext ω
    simp only [Set.indicator_apply, Set.mem_preimage, Function.comp_apply]
    split_ifs <;> simp
  rw [heq, IndepFun.integral_fun_mul_eq_mul_integral (hY.comp hf₁ hg)
    (hf₁.comp hY₁).aestronglyMeasurable (hg.comp hY₂).aestronglyMeasurable]
  congr 1
  have e1 : (A.indicator (fun _ ↦ (1 : ℝ)) ∘ Y₁) = (Y₁ ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) := by
    funext ω
    simp [Set.indicator_apply]
  rw [e1, integral_indicator_const _ (hY₁ hA), smul_eq_mul, mul_one]

-- The pilot stage and the second stage are independent: for a function `h` bounded on `[0, 1]`,
-- `E h(Ŝ) = Σ_t P(T = t) E h(S_t)` over the allocations `t` with `1 ≤ t_i ≤ N + 1`, where `S_t` is
-- the estimate with the allocation `t`.
private theorem integral_comp_twoStageEstimate (hXm : ∀ i j, Measurable (X i j))
    (hind : iIndepFun (fun p : Fin K × ℕ ↦ X p.1 p.2) P)
    (hX01 : ∀ i j ω, X i j ω ∈ Set.Icc (0 : ℝ) 1) {n : ℕ} {w : Fin K → ℝ}
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hr : 0 < 3 * √(2 * Real.log n / pilotSize K n)) {h : ℝ → ℝ} (hh : Measurable h) {C : ℝ}
    (hC : ∀ x ∈ Set.Icc (0 : ℝ) 1, |h x| ≤ C) :
    ∫ ω, h (twoStageEstimate K n w X ω) ∂P =
      ∑ t ∈ Fintype.piFinset (fun _ : Fin K ↦ Icc 1 (n - K * (pilotSize K n + 1) + 1)),
        P.real {ω | allocOf K n w X ω = t} * ∫ ω, h (stageMean K n w X t ω) ∂P := by
  classical
  set m := pilotSize K n with hm
  set r := 3 * √(2 * Real.log n / m) with hrdef
  set N := n - K * (m + 1) with hN
  set F := Fintype.piFinset (fun _ : Fin K ↦ Icc 1 (N + 1)) with hF
  have hT : ∀ ω, allocOf K n w X ω = alloc N r w (fun i ↦ empiricalStd m (fun j ↦ X i j ω)) :=
    fun ω ↦ rfl
  have hTF : ∀ ω, allocOf K n w X ω ∈ F := by
    intro ω
    rw [hF, Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Icc, hT]
    exact ⟨by simp [alloc], alloc_le hr hw0 hw1 (fun i ↦ Real.sqrt_nonneg _) i⟩
  have htF : ∀ t ∈ F, ∀ i, 1 ≤ t i ∧ t i ≤ N + 1 := by
    intro t ht i
    rw [hF, Fintype.mem_piFinset] at ht
    exact Finset.mem_Icc.1 (ht i)
  -- the two families of samples
  have hdisj : Disjoint (univ ×ˢ range m : Finset (Fin K × ℕ)) (univ ×ˢ Ico m (m + (N + 1))) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_range,
      Finset.mem_Ico] at hp1 hp2
    omega
  have hY := hind.indepFun_finset _ _ hdisj (fun p ↦ hXm p.1 p.2)
  have hY₁m : Measurable fun ω (q : (univ ×ˢ range m : Finset (Fin K × ℕ))) ↦
      X (q : Fin K × ℕ).1 (q : Fin K × ℕ).2 ω := measurable_pi_iff.2 fun q ↦ hXm _ _
  have hY₂m : Measurable fun ω (q : (univ ×ˢ Ico m (m + (N + 1)) : Finset (Fin K × ℕ))) ↦
      X (q : Fin K × ℕ).1 (q : Fin K × ℕ).2 ω := measurable_pi_iff.2 fun q ↦ hXm _ _
  obtain ⟨φ, hφm, hφ⟩ := exists_pilot_factor (X := X) N m r w
  -- the events `{T = t}`
  have hA : ∀ t, {ω | allocOf K n w X ω = t} =
      (fun ω (q : (univ ×ˢ range m : Finset (Fin K × ℕ))) ↦
        X (q : Fin K × ℕ).1 (q : Fin K × ℕ).2 ω) ⁻¹' (φ ⁻¹' {t}) := by
    intro t
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, hφ, hT]
  have hAm : ∀ t, MeasurableSet {ω | allocOf K n w X ω = t} := fun t ↦ by
    rw [hA]
    exact hY₁m (hφm (measurableSet_singleton t))
  -- the bound on `h(S_t)`
  have hintS : ∀ t ∈ F, Integrable (fun ω ↦ h (stageMean K n w X t ω)) P := fun t ht ↦
    integrable_of_abs_le (hh.comp (measurable_stageMean hXm n w t))
      fun ω ↦ hC _ (stageMean_mem hX01 n hw0 hw1 (fun i ↦ (htF t ht i).1) ω)
  -- the decomposition
  have hdec : ∀ ω, h (twoStageEstimate K n w X ω) =
      ∑ t ∈ F, {ω | allocOf K n w X ω = t}.indicator (fun ω ↦ h (stageMean K n w X t ω)) ω := by
    intro ω
    rw [twoStageEstimate_eq]
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]
    simp only [Finset.sum_ite_eq, hTF ω, ↓reduceIte]
  simp_rw [hdec]
  rw [integral_finsetSum _ fun t ht ↦ (hintS t ht).indicator (hAm t)]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  obtain ⟨ψ, hψm, hψ⟩ := exists_second_factor (X := X) n m (N + 1) hm w t
    (fun i ↦ (htF t ht i).2)
  have hS : (fun ω ↦ h (stageMean K n w X t ω)) =
      fun ω ↦ (h ∘ ψ) (fun (q : (univ ×ˢ Ico m (m + (N + 1)) : Finset (Fin K × ℕ))) ↦
        X (q : Fin K × ℕ).1 (q : Fin K × ℕ).2 ω) := by
    funext ω
    simp only [Function.comp_apply, hψ]
  rw [hS, hA, integral_indicator_indep hY hY₁m hY₂m (hφm (measurableSet_singleton t))
    (hh.comp hψm)]

-- The allocation computed from the pilot samples is measurable.
private theorem measurable_allocOf (hXm : ∀ i j, Measurable (X i j)) (n : ℕ) (w : Fin K → ℝ) :
    Measurable (allocOf K n w X) := by
  obtain ⟨φ, hφm, hφ⟩ := exists_pilot_factor (X := X) (n - K * (pilotSize K n + 1))
    (pilotSize K n) (3 * √(2 * Real.log n / pilotSize K n)) w
  have e : allocOf K n w X = φ ∘ fun ω (q : (univ ×ˢ range (pilotSize K n) :
      Finset (Fin K × ℕ))) ↦ X (q : Fin K × ℕ).1 (q : Fin K × ℕ).2 ω := by
    funext ω
    rw [Function.comp_apply, hφ]
    rfl
  rw [e]
  exact hφm.comp (measurable_pi_iff.2 fun q ↦ hXm _ _)

end FixedAllocation

/-! ### The theorem -/

/-- **Two-stage stratified sampling has mean squared error at most
$\Sigma_w^2/n + 8\sqrt{\log n}\, K^{1/3}/n^{4/3}$.** There are $K$ strata with weights $w_i \ge 0$,
$\sum_i w_i = 1$. The samples $X_{ij}$ ($i$ a stratum, $j = 0, 1, 2, \dots$) are independent random
variables with values in $[0, 1]$, and every sample of the stratum $i$ has mean $\mu_i$ and variance
$\sigma_i^2$, $\sigma_i \ge 0$; the samples need not have the same law. The quantity to estimate is
$\mu = \sum_i w_i \mu_i$, and $\Sigma_w = \sum_i w_i \sigma_i$. The budget is $n \ge 27K$ samples.

The procedure takes the $m = \lceil (n/K)^{2/3} \rceil$ pilot samples
$X_{i0}, \dots, X_{i,m-1}$ of each stratum, with average $\bar X_i$ and empirical standard deviation
$\hat\sigma_i = \sqrt{\frac1m \sum_{j < m} (X_{ij} - \bar X_i)^2}$. With the radius
$r = 3\sqrt{2 \log n / m}$, $q_i = w_i (\hat\sigma_i + r)$, $Q = \sum_l q_l$ and
$N = n - K(m + 1)$, it allocates $T_i = 1 + \lfloor N q_i / Q \rfloor$ second-stage samples
$X_{im}, \dots, X_{i,m+T_i-1}$ to the stratum $i$, and returns
$$\hat S = \sum_i w_i \frac{1}{T_i} \sum_{l < T_i} X_{i,m+l}.$$

1. At every outcome the procedure uses at most $n$ samples: $Km + \sum_i T_i \le n$.
2. $\mathbb{E}\hat S = \mu$.
3. $\mathbb{E}(\hat S - \mu)^2 \le \frac{\Sigma_w^2}{n} + 8\sqrt{\log n}\,\frac{K^{1/3}}{n^{4/3}}$.
4. For reals $t_i > 0$ with $\sum_i t_i \le n$, $\sum_i w_i^2 \sigma_i^2 / t_i \ge \Sigma_w^2 / n$:
   $\Sigma_w^2/n$ is a lower bound for the variance of every stratified estimate with a fixed
   allocation of $n$ samples.

The error is the true mean squared error of the estimate, which uses only the second-stage samples.
The budget $n$ is known in advance, the pilot samples are not reused, and the constant is not
optimized.

Source: derived here. Background: A. Carpentier and R. Munos, *Finite Time Analysis of
Stratified Sampling for Monte Carlo*, NIPS 2011 (not read; unverified); A. Carpentier and
R. Munos, *Minimax Number of Strata for Online Stratified Sampling: The Case of Noisy Samples*,
Theoretical Computer Science 558, 2014 (not read; unverified). -/
theorem twoStage_stratified_sampling {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {K n : ℕ} (hn : 27 * K ≤ n) (w : Fin K → ℝ)
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (X : Fin K → ℕ → Ω → ℝ)
    (hXm : ∀ i j, Measurable (X i j)) (hind : iIndepFun (fun p : Fin K × ℕ ↦ X p.1 p.2) P)
    (hX01 : ∀ i j ω, X i j ω ∈ Set.Icc (0 : ℝ) 1) (μ σ : Fin K → ℝ) (hσ0 : ∀ i, 0 ≤ σ i)
    (hmean : ∀ i j, ∫ ω, X i j ω ∂P = μ i)
    (hvar : ∀ i j, ∫ ω, (X i j ω - μ i) ^ 2 ∂P = σ i ^ 2) :
    (∀ ω, K * pilotSize K n + ∑ i, secondStageAllocation K n w
        (fun i ↦ empiricalStd (pilotSize K n) (fun j ↦ X i j ω)) i ≤ n) ∧
    ∫ ω, twoStageEstimate K n w X ω ∂P = ∑ i, w i * μ i ∧
    ∫ ω, (twoStageEstimate K n w X ω - ∑ i, w i * μ i) ^ 2 ∂P ≤
      (∑ i, w i * σ i) ^ 2 / n +
        8 * √(Real.log n) * (K : ℝ) ^ ((1 : ℝ) / 3) / (n : ℝ) ^ ((4 : ℝ) / 3) ∧
    ∀ t : Fin K → ℝ, (∀ i, 0 < t i) → ∑ i, t i ≤ n →
      (∑ i, w i * σ i) ^ 2 / n ≤ ∑ i, w i ^ 2 * σ i ^ 2 / t i := by
  classical
  -- there is a stratum, because the weights sum to `1`
  have hK : 1 ≤ K := by
    rcases Nat.eq_zero_or_pos K with rfl | h
    · simp at hw1
    · exact h
  obtain ⟨hm0, hlog, hbud, hN16, harith⟩ := constants hK hn
  set m := pilotSize K n with hm
  set N := n - K * (m + 1) with hN
  have hn0 : (0 : ℝ) < n := by
    have : (27 : ℝ) * K ≤ n := by exact_mod_cast hn
    have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
    linarith
  have hm0' : (0 : ℝ) < m := by exact_mod_cast hm0
  set s := √(2 * Real.log n / m) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hr : 0 < 3 * √(2 * Real.log n / m) := by positivity
  have hσ1 : ∀ i, σ i ≤ 1 / 2 := sigma_le_half hXm hX01 hmean hvar
  set Sw := ∑ i, w i * σ i with hSw
  set μt := ∑ i, w i * μ i with hμt
  have hSw0 : 0 ≤ Sw := Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw0 i) (hσ0 i)
  have hSw1 : Sw ≤ 1 / 2 := by
    calc Sw ≤ ∑ i, w i * (1 / 2) := Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (hσ1 i) (hw0 i)
      _ = 1 / 2 := by rw [← Finset.sum_mul, hw1, one_mul]
  have hμt01 : μt ∈ Set.Icc (0 : ℝ) 1 := by
    have h := mean_mem hXm hX01 hmean
    constructor
    · exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw0 i) (h i).1
    · calc μt ≤ ∑ i, w i * 1 := Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left (h i).2 (hw0 i)
        _ = 1 := by simp [hw1]
  set F := Fintype.piFinset (fun _ : Fin K ↦ Icc 1 (N + 1)) with hF
  have htF : ∀ t ∈ F, ∀ i, 1 ≤ t i := by
    intro t ht i
    rw [hF, Fintype.mem_piFinset] at ht
    exact (Finset.mem_Icc.1 (ht i)).1
  have hdec := fun (h : ℝ → ℝ) (hh : Measurable h) (C : ℝ)
    (hC : ∀ x ∈ Set.Icc (0 : ℝ) 1, |h x| ≤ C) ↦
    integral_comp_twoStageEstimate (P := P) hXm hind hX01 hw0 hw1 hr hh hC
  -- the total probability of the allocations
  have hsum1 : ∑ t ∈ F, P.real {ω | allocOf K n w X ω = t} = 1 := by
    have := hdec (fun _ ↦ 1) measurable_const 1 fun x _ ↦ by simp
    simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at this
    exact this.symm
  refine ⟨fun ω ↦ ?_, ?_, ?_, ?_⟩
  · -- the budget
    have h1 := sum_alloc_le (N := N) hr hw0 hw1 (sd := fun i ↦ empiricalStd m (fun j ↦ X i j ω))
      fun i ↦ Real.sqrt_nonneg _
    have h2 : secondStageAllocation K n w (fun i ↦ empiricalStd m (fun j ↦ X i j ω)) =
        alloc N (3 * √(2 * Real.log n / m)) w (fun i ↦ empiricalStd m (fun j ↦ X i j ω)) :=
      rfl
    rw [h2]
    have h3 : K * m + (K + N) = n := by
      have e : K * (m + 1) = K * m + K := by ring
      rw [hN]
      omega
    omega
  · -- the mean
    have := hdec id measurable_id 1 fun x hx ↦ by
      rw [abs_le]; constructor <;> simp only [id] <;> linarith [hx.1, hx.2]
    simp only [id] at this
    rw [this, Finset.sum_congr rfl fun t ht ↦ by
      rw [integral_stageMean hXm hX01 hmean n w (htF t ht)], ← Finset.sum_mul, hsum1, one_mul]
  · -- the mean squared error
    set V : (Fin K → ℕ) → ℝ := fun t ↦ ∑ i, w i ^ 2 * σ i ^ 2 / t i with hV
    have h3 := hdec (fun x ↦ (x - μt) ^ 2) ((measurable_id.sub_const _).pow_const 2) 1
      fun x hx ↦ by
        rw [abs_pow, sq_abs]
        have : |x - μt| ≤ 1 := by
          rw [abs_le]; constructor <;> linarith [hx.1, hx.2, hμt01.1, hμt01.2]
        nlinarith [abs_nonneg (x - μt), sq_abs (x - μt)]
    rw [h3, Finset.sum_congr rfl fun t ht ↦ by
      rw [integral_sq_stageMean hXm hind hX01 hmean hvar n w (htF t ht)]]
    have hTm := measurable_allocOf hXm n w
    have hAm : ∀ t, MeasurableSet {ω | allocOf K n w X ω = t} := fun t ↦
      hTm (measurableSet_singleton t)
    have hT : ∀ ω, allocOf K n w X ω =
        alloc N (3 * s) w (fun i ↦ empiricalStd m (fun j ↦ X i j ω)) := fun ω ↦ rfl
    have hT1 : ∀ ω i, 1 ≤ allocOf K n w X ω i := fun ω i ↦ by rw [hT]; simp [alloc]
    have hTF : ∀ ω, allocOf K n w X ω ∈ F := by
      intro ω
      rw [hF, Fintype.mem_piFinset]
      intro i
      rw [Finset.mem_Icc, hT]
      exact ⟨by simp [alloc], alloc_le (by positivity) hw0 hw1 (fun i ↦ Real.sqrt_nonneg _) i⟩
    -- `Σ_t P(T = t) V(t) = E V(T)`
    have hVT : ∑ t ∈ F, P.real {ω | allocOf K n w X ω = t} * V t =
        ∫ ω, V (allocOf K n w X ω) ∂P := by
      have hpt : ∀ ω, V (allocOf K n w X ω) =
          ∑ t ∈ F, {ω | allocOf K n w X ω = t}.indicator (fun _ ↦ V t) ω := by
        intro ω
        simp only [Set.indicator_apply, Set.mem_ofPred_eq, Finset.sum_ite_eq, hTF ω,
          ↓reduceIte]
      simp_rw [hpt]
      rw [integral_finsetSum _ fun t _ ↦ (integrable_const _).indicator (hAm t)]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [integral_indicator_const _ (hAm t), smul_eq_mul]
    simp only [hV] at hVT
    rw [hVT]
    -- the bad event
    set bad : Fin K → Set Ω := fun i ↦
      {ω | m * (√2 * σ i * s + 2 / 3 * s ^ 2) ≤ |∑ j : Fin m, (X i j ω - μ i)|} ∪
        {ω | m * (√2 * σ i * s + 2 / 3 * s ^ 2) ≤
          |∑ j : Fin m, ((X i j ω - μ i) ^ 2 - σ i ^ 2)|} with hbad
    set B := ⋃ i, bad i with hB
    have hBm : MeasurableSet B := MeasurableSet.iUnion fun i ↦
      (measurableSet_le measurable_const (continuous_abs.measurable.comp
        (Finset.measurable_sum _ fun j _ ↦ (hXm _ _).sub_const _))).union
      (measurableSet_le measurable_const (continuous_abs.measurable.comp
        (Finset.measurable_sum _ fun j _ ↦ (((hXm _ _).sub_const _).pow_const 2).sub_const _)))
    have hPB : P.real B ≤ 4 * K / n ^ 2 := by
      have hms : (m : ℝ) * s ^ 2 = 2 * Real.log n := by
        rw [hs, Real.sq_sqrt (by positivity)]
        field_simp
      have hexp : Real.exp (-(m * s ^ 2)) = 1 / n ^ 2 := by
        rw [hms, Real.exp_neg, show 2 * Real.log n = ((2 : ℕ) : ℝ) * Real.log n by norm_num,
          Real.exp_nat_mul, Real.exp_log hn0]
        simp
      have h1 : P B ≤ ∑ i, P (bad i) := measure_iUnion_fintype_le _ _
      have h2 : ∑ i, P (bad i) ≤ ∑ _i : Fin K, ENNReal.ofReal (4 * Real.exp (-(m * s ^ 2))) :=
        Finset.sum_le_sum fun i _ ↦ measure_bad_le hXm hind hX01 hmean hσ0 hvar i m hs0.le
      have h3 : P B ≤ ENNReal.ofReal (K * (4 * Real.exp (-(m * s ^ 2)))) := by
        refine (h1.trans h2).trans_eq ?_
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      rw [measureReal_def]
      refine (ENNReal.toReal_le_of_le_ofReal (by positivity) h3).trans_eq ?_
      rw [hexp]
      ring
    -- the bound on each outcome
    have hNpos : 0 < N := by
      have : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) hN16
      exact_mod_cast this
    set A := Sw * (Sw + 2 * (3 * s)) / (N : ℝ) with hA
    have hA0 : 0 ≤ A := by positivity
    have hpt : ∀ ω, V (allocOf K n w X ω) ≤ A + B.indicator (fun _ ↦ (1 / 4 : ℝ)) ω := by
      intro ω
      by_cases hω : ω ∈ B
      · rw [Set.indicator_of_mem hω]
        have := sum_div_le_quarter hw0 hw1 hσ0 hσ1 (allocOf K n w X ω) (hT1 ω)
        simp only [hV]
        linarith
      · rw [Set.indicator_of_notMem hω, add_zero]
        have hgood : ∀ i, |empiricalStd m (fun j ↦ X i j ω) - σ i| ≤ 3 * s := by
          intro i
          have hωi : ω ∉ bad i := fun h ↦ hω (Set.mem_iUnion.2 ⟨i, h⟩)
          simp only [hbad, Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hωi
          obtain ⟨h1, h2⟩ := hωi
          rw [Fin.sum_univ_eq_sum_range (fun j ↦ X i j ω - μ i)] at h1
          rw [Fin.sum_univ_eq_sum_range (fun j ↦ (X i j ω - μ i) ^ 2 - σ i ^ 2)] at h2
          refine abs_empiricalStd_sub_le (μ := μ i) hm0 _ (hσ0 i) (hσ1 i) hs0.le ?_ ?_
          · have e : (m : ℝ)⁻¹ * ∑ l ∈ range m, X i l ω - μ i =
                (m : ℝ)⁻¹ * ∑ j ∈ range m, (X i j ω - μ i) := by
              rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
              field_simp
            rw [e, abs_mul, abs_of_pos (inv_pos.2 hm0'), inv_mul_le_iff₀ hm0']
            exact h1.le
          · have e : (m : ℝ)⁻¹ * ∑ j ∈ range m, (X i j ω - μ i) ^ 2 - σ i ^ 2 =
                (m : ℝ)⁻¹ * ∑ j ∈ range m, ((X i j ω - μ i) ^ 2 - σ i ^ 2) := by
              rw [Finset.sum_sub_distrib (f := fun j ↦ (X i j ω - μ i) ^ 2), Finset.sum_const,
                Finset.card_range, nsmul_eq_mul]
              field_simp
            rw [e, abs_mul, abs_of_pos (inv_pos.2 hm0'), inv_mul_le_iff₀ hm0']
            exact h2.le
        have := sum_div_alloc_le (by positivity) hw0 hw1 (fun i ↦ Real.sqrt_nonneg _) hσ0 hNpos
          hgood
        rw [hT]
        exact this
    have hint1 : Integrable (fun ω ↦ V (allocOf K n w X ω)) P :=
      integrable_of_abs_le ((measurable_of_countable V).comp hTm) (C := 1 / 4) fun ω ↦ by
        have h := sum_div_le_quarter hw0 hw1 hσ0 hσ1 (allocOf K n w X ω) (hT1 ω)
        have h0 : 0 ≤ V (allocOf K n w X ω) := Finset.sum_nonneg fun i _ ↦ by positivity
        rw [abs_of_nonneg h0]
        exact h
    have hint2 : Integrable (fun ω ↦ A + B.indicator (fun _ ↦ (1 / 4 : ℝ)) ω) P :=
      (integrable_const _).add ((integrable_const _).indicator hBm)
    calc ∫ ω, V (allocOf K n w X ω) ∂P
        ≤ ∫ ω, (A + B.indicator (fun _ ↦ (1 / 4 : ℝ)) ω) ∂P := integral_mono hint1 hint2 hpt
      _ = A + P.real B * (1 / 4) := by
          rw [integral_add (integrable_const _) ((integrable_const _).indicator hBm),
            integral_const, integral_indicator_const _ hBm]
          simp
      _ ≤ A + K / (n : ℝ) ^ 2 := by
          have : P.real B * (1 / 4) ≤ K / (n : ℝ) ^ 2 := by
            calc P.real B * (1 / 4) ≤ 4 * K / n ^ 2 * (1 / 4) := by gcongr
              _ = K / (n : ℝ) ^ 2 := by ring
          linarith
      _ ≤ _ := harith Sw hSw0 hSw1
  · -- the best fixed allocation
    intro t ht htn
    have hsum : 0 < ∑ i, t i := by
      have : (0 : ℝ) < t ⟨0, by omega⟩ := ht _
      exact lt_of_lt_of_le this (Finset.single_le_sum (fun i _ ↦ (ht i).le) (Finset.mem_univ _))
    have hcs := Finset.sq_sum_div_le_sum_sq_div (s := univ) (fun i ↦ w i * σ i)
      (g := t) fun i _ ↦ ht i
    calc Sw ^ 2 / n ≤ Sw ^ 2 / ∑ i, t i :=
          div_le_div_of_nonneg_left (sq_nonneg _) hsum htn
      _ ≤ ∑ i, (w i * σ i) ^ 2 / t i := hcs
      _ = ∑ i, w i ^ 2 * σ i ^ 2 / t i := by simp only [mul_pow]

end Cslib.MachineLearning.Bandit
