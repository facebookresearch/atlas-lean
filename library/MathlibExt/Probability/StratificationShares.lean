/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.ProportionalStratification
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stratified sampling with chosen shares

Stratified sampling draws a fixed number of independent points from each cell of a partition and
weights the cell means by the cell probabilities. For a square-integrable function and counts
proportional to the cell probabilities, its variance is at most that of plain sampling with the same
number of draws. Is that still true when the counts are chosen differently?

Below, a probability measure has a finite stratification and the function is square integrable.
$\omega_j$ is the probability of cell $j$, $k_j \ge 1$ the number of draws in cell $j$,
$n = \sum_j k_j$, $q_j = k_j/n$, and $\sigma_j$ the standard deviation of the function in cell $j$.

* `variance_estimator_and_plainMean`: exact expressions for $n$ times the two variances, and the
  exact condition under which stratified sampling is no worse than plain sampling.
* `sq_le_mul_variance_estimator`: $n$ times the stratified variance is at least $s^2$, with
  $s = \sum_j \omega_j \sigma_j$, and equal to $s^2$ exactly when $k_j s = n \omega_j \sigma_j$ for
  every $j$.
* `variance_estimator_of_equal_strata`: when all cells have the same mean and variance, the
  stratified variance is $\sum_j \omega_j^2/q_j$ times the plain one, never smaller, and equal only
  for proportional counts or a zero variance within cells.
* `variance_estimator_two_halves`: two cells of probability $1/2$ with the same mean and variance,
  and counts $1$ and $n - 1$, give $n^2/(4(n - 1))$ times the plain variance, at least $n/4$ times.

**Reading.** With counts that are not proportional to the cell probabilities, stratified sampling
can be worse than plain sampling: in two halves with the same mean and the same positive variance,
the counts $1$ and $n - 1$ multiply the plain variance by $n^2/(4(n - 1)) \ge n/4$. The exact
condition compares a weighted spread of the ratios $\omega_j\sigma_j/q_j$ with the spread of the
conditional standard deviations plus the spread of the conditional means. The lower bound $s^2/n$ of
the stratified variance is reached only by counts with $k_j s = n\omega_j\sigma_j$ for every $j$.

## References

* J. Neyman, *On the two different aspects of the representative method: the method of stratified
  sampling and the method of purposive selection*, Journal of the Royal Statistical Society 97
  (1934).
* W. G. Cochran, *Sampling Techniques*, 3rd ed., Wiley, 1977.
* A. B. Owen, *Monte Carlo theory, methods and examples* (2013).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace MathlibExt.Probability.Stratification

variable {α J : Type*} [MeasurableSpace α] [Fintype J] {μ : Measure α} [IsProbabilityMeasure μ]
  (S : Stratification μ J)

-- The probability of a cell is positive.
private lemma weight_pos (j : J) : 0 < S.weight j :=
  ENNReal.toReal_pos (S.mass_ne_zero j) (measure_ne_top _ _)

-- A stratification of a probability measure has at least one cell.
include S in
private lemma nonempty_index : Nonempty J := by
  by_contra h
  rw [not_nonempty_iff] at h
  have := S.sum_weights
  simp at this

-- With at least one draw in each cell, the total number of draws is positive.
include S in
private lemma total_pos {k : J → ℕ} (hk : ∀ j, 0 < k j) {n : ℕ} (hn : ∑ j, k j = n) : 0 < n := by
  obtain ⟨j⟩ := S.nonempty_index
  rw [← hn]
  exact lt_of_lt_of_le (hk j) (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))

-- For weights of sum one, the weighted mean of squares is the square of the weighted mean plus
-- the weighted spread around it.
private lemma sum_mul_sq_eq {w x : J → ℝ} (hw : ∑ j, w j = 1) :
    ∑ j, w j * x j ^ 2 = (∑ j, w j * x j) ^ 2 + ∑ j, w j * (x j - ∑ i, w i * x i) ^ 2 := by
  obtain ⟨s, hs⟩ : ∃ s, s = ∑ i, w i * x i := ⟨_, rfl⟩
  rw [← hs]
  have h : ∀ j, w j * (x j - s) ^ 2 = w j * x j ^ 2 - 2 * s * (w j * x j) + s ^ 2 * w j := by
    intro j
    ring
  rw [Finset.sum_congr rfl fun j _ => h j, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, hw, ← hs]
  ring

-- For positive weights `q` of sum one, `∑ a²/q` is the square of `∑ a` plus the weighted spread
-- of the ratios `a/q` around `∑ a`.
private lemma sum_sq_div_eq {a q : J → ℝ} (hq : ∀ j, 0 < q j) (hq1 : ∑ j, q j = 1) :
    ∑ j, a j ^ 2 / q j = (∑ j, a j) ^ 2 + ∑ j, q j * (a j / q j - ∑ i, a i) ^ 2 := by
  have h1 : ∀ j, a j ^ 2 / q j = q j * (a j / q j) ^ 2 := by
    intro j
    field_simp [(hq j).ne']
  have h2 : ∀ j, a j = q j * (a j / q j) := by
    intro j
    field_simp [(hq j).ne']
  have key := sum_mul_sq_eq (x := fun j => a j / q j) hq1
  simp only at key
  have e1 : ∑ j, q j * (a j / q j) = ∑ j, a j := Finset.sum_congr rfl fun j _ => (h2 j).symm
  rw [Finset.sum_congr rfl fun j _ => h1 j, key, e1]

omit [IsProbabilityMeasure μ] in
-- The square of the conditional standard deviation is the conditional variance.
private lemma sqrt_variance_sq (f : α → ℝ) (j : J) :
    √Var[f; μ[|S.cell j]] ^ 2 = Var[f; μ[|S.cell j]] :=
  Real.sq_sqrt (variance_nonneg _ _)

/-- **For a finite stratification of a probability measure, a square-integrable function and at
least one draw in each cell, the stratified estimate has at most the variance of plain sampling with
the same number of draws exactly when $A \le B + C$, for the weighted spreads $A$, $B$ and $C$
defined below.** Let $\mu$ be a probability measure with a finite stratification whose cells have
probabilities $\omega_j > 0$, and let $f$ be square integrable under $\mu$. Let $m$ be the mean of
$f$ under $\mu$, and let $m_j$ and $\sigma_j^2$ be the mean and the variance of $f$ under $\mu$
conditioned on cell $j$, with $\sigma_j \ge 0$; put $s = \sum_j \omega_j \sigma_j$. Draw $k_j \ge 1$
points from the law of $\mu$ conditioned on cell $j$, all draws independent, $n = \sum_j k_j$ points
in all, and put $q_j = k_j/n$. Let $V_{\mathrm{st}}$ be the variance of the stratified estimate
$\sum_j \omega_j \bar f_j$, where $\bar f_j$ is the mean of $f$ over the draws of cell $j$, and let
$V_{\mathrm{pl}}$ be the variance of the mean of $f$ over $n$ independent draws from $\mu$. With
$A = \sum_j q_j (\omega_j\sigma_j/q_j - s)^2$, $B = \sum_j \omega_j(\sigma_j - s)^2$ and
$C = \sum_j \omega_j (m_j - m)^2$:

1. $n V_{\mathrm{st}} = s^2 + A$;
2. $n V_{\mathrm{pl}} = s^2 + B + C$;
3. $V_{\mathrm{st}} \le V_{\mathrm{pl}}$ if and only if $A \le B + C$.

Source: the variances $V_{\mathrm{st}} = \sum_j \omega_j^2\sigma_j^2/k_j$ and
$V_{\mathrm{pl}} = (\sum_j \omega_j\sigma_j^2 + C)/n$ are those of A. B. Owen, *Monte Carlo theory,
methods and examples* (2013), Section 8.4. In substance, items 1 and 2 are in W. G. Cochran,
*Sampling Techniques*, 3rd ed., Wiley, 1977: the variance of simple random sampling as the least
stratified variance plus the spreads $B/n$ and $C/n$, and the excess $A/n$ of another allocation
over it, there written with the numbers of draws. Derived here: item 3, and items 1 and 2 for a
probability measure, with their proofs. -/
theorem variance_estimator_and_plainMean {f : α → ℝ} (hf : MemLp f 2 μ) {k : J → ℕ}
    (hk : ∀ j, 0 < k j) {n : ℕ} (hn : ∑ j, k j = n) :
    let σ := fun j => √Var[f; μ[|S.cell j]]
    let s := ∑ j, S.weight j * σ j
    let q := fun j => (k j : ℝ) / n
    let A := ∑ j, q j * (S.weight j * σ j / q j - s) ^ 2
    let B := ∑ j, S.weight j * (σ j - s) ^ 2
    let C := ∑ j, S.weight j * ((μ[|S.cell j])[f] - μ[f]) ^ 2
    n * Var[S.estimator f k; S.sampleLaw k] = s ^ 2 + A ∧
      n * Var[plainMean f n; Measure.pi fun _ : Fin n ↦ μ] = s ^ 2 + B + C ∧
      (Var[S.estimator f k; S.sampleLaw k] ≤ Var[plainMean f n; Measure.pi fun _ : Fin n ↦ μ] ↔
        A ≤ B + C) := by
  intro σ s q A B C
  have hn0 : 0 < n := S.total_pos hk hn
  have hnR : (0 : ℝ) < n := Nat.cast_pos.2 hn0
  have hq : ∀ j, 0 < q j := fun j => div_pos (Nat.cast_pos.2 (hk j)) hnR
  have hq1 : ∑ j, q j = 1 := by
    simp only [q, ← Finset.sum_div]
    rw [div_eq_one_iff_eq hnR.ne']
    exact_mod_cast hn
  have h1 : n * Var[S.estimator f k; S.sampleLaw k] = s ^ 2 + A := by
    rw [S.variance_estimator hf hk, Finset.mul_sum]
    have h := sum_sq_div_eq (a := fun j => S.weight j * σ j) hq hq1
    simp only at h
    rw [← h]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [q, σ, mul_pow, S.sqrt_variance_sq f j]
    field_simp
  have h2 : n * Var[plainMean f n; Measure.pi fun _ : Fin n ↦ μ] = s ^ 2 + B + C := by
    rw [variance_plainMean hf hn0, mul_div_cancel₀ _ hnR.ne', S.variance_eq_within_add_between hf,
      withinVariance]
    have h := sum_mul_sq_eq (x := σ) S.sum_weights
    simp only [σ, S.sqrt_variance_sq f] at h
    rw [h]
  refine ⟨h1, h2, ?_⟩
  rw [← mul_le_mul_iff_of_pos_left hnR, h1, h2]
  constructor <;> intro h <;> linarith

/-- **For a finite stratification of a probability measure, a square-integrable function and at
least one draw in each cell, $n$ times the variance of the stratified estimate is at least $s^2$,
with equality exactly for Neyman's allocation, $k_j s = n \omega_j \sigma_j$ for every cell $j$;
here $k_j$ is the number of draws in cell $j$, $n = \sum_j k_j$, $\omega_j$ is the probability of
cell $j$, $\sigma_j$ the conditional standard deviation of the function and
$s = \sum_j \omega_j \sigma_j$.** Let $\mu$ be a probability measure with a finite stratification
whose cells have probabilities $\omega_j > 0$, let $f$ be square integrable under $\mu$, and let
$\sigma_j \ge 0$ be the standard deviation of $f$ under $\mu$ conditioned on cell $j$. Draw
$k_j \ge 1$ points from the law of $\mu$ conditioned on cell $j$, all draws independent,
$n = \sum_j k_j$ in all, and let $V_{\mathrm{st}}$ be the variance of the stratified estimate
$\sum_j \omega_j \bar f_j$, where $\bar f_j$ is the mean of $f$ over the draws of cell $j$. Then:

1. $n V_{\mathrm{st}} \ge s^2$;
2. $n V_{\mathrm{st}} = s^2$ if and only if $k_j s = n\omega_j\sigma_j$ for every $j$.

Source: in substance, item 1 and the allocation of item 2 are those of J. Neyman, *On the two
different aspects of the representative method: the method of stratified sampling and the method of
purposive selection*, Journal of the Royal Statistical Society 97 (1934). Derived here: item 2 as an
equivalence, with these proofs. -/
theorem sq_le_mul_variance_estimator {f : α → ℝ} (hf : MemLp f 2 μ) {k : J → ℕ}
    (hk : ∀ j, 0 < k j) {n : ℕ} (hn : ∑ j, k j = n) :
    let σ := fun j => √Var[f; μ[|S.cell j]]
    let s := ∑ j, S.weight j * σ j
    s ^ 2 ≤ n * Var[S.estimator f k; S.sampleLaw k] ∧
      (s ^ 2 = n * Var[S.estimator f k; S.sampleLaw k] ↔
        ∀ j, (k j : ℝ) * s = n * (S.weight j * σ j)) := by
  intro σ s
  have hn0 : 0 < n := S.total_pos hk hn
  have hnR : (0 : ℝ) < n := Nat.cast_pos.2 hn0
  have hqj : ∀ j, 0 < (k j : ℝ) / n := fun j => div_pos (Nat.cast_pos.2 (hk j)) hnR
  have h1 := (S.variance_estimator_and_plainMean hf hk hn).1
  simp only at h1
  rw [h1]
  have hterm : ∀ j, 0 ≤ (k j : ℝ) / n * (S.weight j * σ j / ((k j : ℝ) / n) - s) ^ 2 :=
    fun j => mul_nonneg (hqj j).le (sq_nonneg _)
  refine ⟨le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => hterm j), ?_⟩
  rw [left_eq_add, Finset.sum_eq_zero_iff_of_nonneg fun j _ => hterm j]
  refine forall_congr' fun j => ?_
  simp only [Finset.mem_univ, true_implies]
  rw [mul_eq_zero, or_iff_right (hqj j).ne', sq_eq_zero_iff, sub_eq_zero,
    div_eq_iff (hqj j).ne']
  constructor <;> intro h
  · rw [h]
    field_simp
  · field_simp at h ⊢
    linarith

/-- **For a stratification of a probability measure with cell probabilities $\omega_j$, $k_j \ge 1$
independent draws in cell $j$ and a square-integrable $f$ with the same mean and the same variance
$v$ in every cell, the stratified variance is $\sum_j \omega_j^2/q_j$ times the variance of the mean
of $n = \sum_j k_j$ independent draws, where $q_j = k_j/n$; it is never smaller, and equal exactly
when $v = 0$ or $k_j = n\omega_j$ for every cell.** Let $\mu$ be a probability measure with a finite
stratification whose cells have probabilities $\omega_j > 0$, and let $f$ be square integrable under
$\mu$, such that for every $j$, under $\mu$ conditioned on cell $j$, $f$ has the same mean as under
$\mu$ and the variance $v$. Draw $k_j \ge 1$ points from the law of $\mu$ conditioned on cell $j$,
all draws independent, $n = \sum_j k_j$ in all, and put $q_j = k_j/n$. Let $V_{\mathrm{st}}$ be the
variance of the stratified estimate and $V_{\mathrm{pl}}$ the variance of the mean of $f$ over $n$
independent draws from $\mu$. Then:

1. $V_{\mathrm{st}} = (\sum_j \omega_j^2/q_j)\, V_{\mathrm{pl}}$;
2. $V_{\mathrm{pl}} \le V_{\mathrm{st}}$;
3. $V_{\mathrm{st}} = V_{\mathrm{pl}}$ if and only if $v = 0$ or $k_j = n\omega_j$ for every $j$.

Source: derived here. -/
theorem variance_estimator_of_equal_strata {f : α → ℝ} (hf : MemLp f 2 μ) {k : J → ℕ}
    (hk : ∀ j, 0 < k j) {n : ℕ} (hn : ∑ j, k j = n) {v : ℝ}
    (hm : ∀ j, (μ[|S.cell j])[f] = μ[f]) (hv : ∀ j, Var[f; μ[|S.cell j]] = v) :
    Var[S.estimator f k; S.sampleLaw k] =
        (∑ j, S.weight j ^ 2 / ((k j : ℝ) / n)) *
          Var[plainMean f n; Measure.pi fun _ : Fin n ↦ μ] ∧
      Var[plainMean f n; Measure.pi fun _ : Fin n ↦ μ] ≤ Var[S.estimator f k; S.sampleLaw k] ∧
      (Var[S.estimator f k; S.sampleLaw k] = Var[plainMean f n; Measure.pi fun _ : Fin n ↦ μ] ↔
        v = 0 ∨ ∀ j, (k j : ℝ) = n * S.weight j) := by
  have hn0 : 0 < n := S.total_pos hk hn
  have hnR : (0 : ℝ) < n := Nat.cast_pos.2 hn0
  have hq : ∀ j, 0 < (k j : ℝ) / n := fun j => div_pos (Nat.cast_pos.2 (hk j)) hnR
  have hq1 : ∑ j, (k j : ℝ) / n = 1 := by
    rw [← Finset.sum_div, div_eq_one_iff_eq hnR.ne']
    exact_mod_cast hn
  have hv0 : 0 ≤ v := by
    obtain ⟨j⟩ := S.nonempty_index
    rw [← hv j]
    exact variance_nonneg _ _
  have hpl : Var[plainMean f n; Measure.pi fun _ : Fin n ↦ μ] = v / n := by
    rw [variance_plainMean hf hn0, S.variance_eq_within_add_between hf, withinVariance]
    simp only [hv, hm, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, Finset.sum_const_zero, add_zero, ← Finset.sum_mul, S.sum_weights, one_mul]
  have hst : Var[S.estimator f k; S.sampleLaw k] =
      (∑ j, S.weight j ^ 2 / ((k j : ℝ) / n)) * (v / n) := by
    rw [S.variance_estimator hf hk, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hv]
    have := (Nat.cast_pos.2 (hk j) : (0 : ℝ) < k j)
    field_simp
  have hfac := sum_sq_div_eq (a := S.weight) hq hq1
  rw [S.sum_weights] at hfac
  have hspread : 0 ≤ ∑ j, (k j : ℝ) / n * (S.weight j / ((k j : ℝ) / n) - 1) ^ 2 :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hq j).le (sq_nonneg _)
  refine ⟨by rw [hst, hpl], ?_, ?_⟩
  · rw [hst, hpl, hfac]
    have : 0 ≤ v / n := div_nonneg hv0 hnR.le
    nlinarith
  · rw [hst, hpl, hfac]
    have hvn : (1 ^ 2 + ∑ j, (k j : ℝ) / n * (S.weight j / ((k j : ℝ) / n) - 1) ^ 2) * (v / n) =
        v / n ↔ v = 0 ∨ ∑ j, (k j : ℝ) / n * (S.weight j / ((k j : ℝ) / n) - 1) ^ 2 = 0 := by
      constructor
      · intro h
        by_contra hc
        push Not at hc
        have hv' : 0 < v := lt_of_le_of_ne hv0 (Ne.symm hc.1)
        have hs' : 0 < ∑ j, (k j : ℝ) / n * (S.weight j / ((k j : ℝ) / n) - 1) ^ 2 :=
          lt_of_le_of_ne hspread (Ne.symm hc.2)
        have : 0 < v / n := div_pos hv' hnR
        nlinarith
      · rintro (h | h)
        · rw [h]; ring
        · rw [h]; ring
    rw [hvn, Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_nonneg (hq j).le (sq_nonneg _)]
    refine or_congr Iff.rfl (forall_congr' fun j => ?_)
    simp only [Finset.mem_univ, true_implies]
    rw [mul_eq_zero, or_iff_right (hq j).ne', sq_eq_zero_iff, sub_eq_zero,
      div_eq_one_iff_eq (hq j).ne']
    constructor <;> intro h
    · field_simp at h
      linarith
    · rw [h]
      field_simp

/-- **For a stratification of a probability measure into two cells of probability $1/2$, a
square-integrable $f$ with the same mean and the same variance in both cells, $n \ge 2$ and the
counts $1$ and $n - 1$, the stratified variance is $n^2/(4(n - 1))$ times the variance of the mean
of $n$ independent draws, hence at least $n/4$ times it.** Let $\mu$ be a probability measure with a
stratification into two cells $0$ and $1$ of probability $1/2$ each, and let $f$ be square
integrable under $\mu$, with the same mean in both cells as under $\mu$ and the same variance in
both cells. Let $n \ge 2$, draw $1$ point from the law of $\mu$ conditioned on cell $0$ and $n - 1$
points from the law of $\mu$ conditioned on cell $1$, all draws independent, and let
$V_{\mathrm{st}}$ be the variance of the stratified estimate and $V_{\mathrm{pl}}$ the variance of
the mean of $f$ over $n$ independent draws from $\mu$. Then
$V_{\mathrm{st}} = n^2 V_{\mathrm{pl}}/(4(n - 1))$ and $n V_{\mathrm{pl}}/4 \le V_{\mathrm{st}}$.

Source: derived here. That allocations other than the proportional one can be less precise than
plain sampling is a subject of W. G. Cochran, *Sampling Techniques*, 3rd ed., Wiley, 1977. -/
theorem variance_estimator_two_halves (S : Stratification μ (Fin 2)) (hw : S.weight 0 = 1 / 2)
    {f : α → ℝ} (hf : MemLp f 2 μ) {v : ℝ} (hm : ∀ j, (μ[|S.cell j])[f] = μ[f])
    (hv : ∀ j, Var[f; μ[|S.cell j]] = v) {n : ℕ} (hn : 2 ≤ n) :
    Var[S.estimator f ![1, n - 1]; S.sampleLaw ![1, n - 1]] =
        n ^ 2 / (4 * (n - 1)) * Var[plainMean f n; Measure.pi fun _ : Fin n ↦ μ] ∧
      n / 4 * Var[plainMean f n; Measure.pi fun _ : Fin n ↦ μ] ≤
        Var[S.estimator f ![1, n - 1]; S.sampleLaw ![1, n - 1]] := by
  have hk : ∀ j, 0 < (![1, n - 1] : Fin 2 → ℕ) j := by
    intro j
    fin_cases j
    · simp
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      omega
  have hsum : ∑ j, (![1, n - 1] : Fin 2 → ℕ) j = n := by
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    omega
  have hw1 : S.weight 1 = 1 / 2 := by
    have := S.sum_weights
    rw [Fin.sum_univ_two, hw] at this
    linarith
  have h := (S.variance_estimator_of_equal_strata hf hk hsum hm hv).1
  have hn1 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hcast : (((n - 1 : ℕ)) : ℝ) = n - 1 := by
    rw [Nat.cast_sub (by omega)]
    simp
  have hfac : ∑ j, S.weight j ^ 2 / (((![1, n - 1] : Fin 2 → ℕ) j : ℝ) / n) =
      n ^ 2 / (4 * (n - 1)) := by
    rw [Fin.sum_univ_two, hw, hw1]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_one, hcast]
    have : (n : ℝ) - 1 ≠ 0 := by linarith
    field_simp
    ring
  rw [hfac] at h
  refine ⟨h, ?_⟩
  rw [h]
  have hpl : 0 ≤ Var[plainMean f n; Measure.pi fun _ : Fin n ↦ μ] := variance_nonneg _ _
  have hle : (n : ℝ) / 4 ≤ n ^ 2 / (4 * (n - 1)) := by
    rw [div_le_div_iff₀ (by norm_num) (by nlinarith)]
    nlinarith
  exact mul_le_mul_of_nonneg_right hle hpl

end MathlibExt.Probability.Stratification
