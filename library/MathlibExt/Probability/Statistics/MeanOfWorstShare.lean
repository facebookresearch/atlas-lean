/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Moments.Variance
public import Mathlib.MeasureTheory.Constructions.Pi
import MathlibExt.Probability.Concentration.McDiarmidPi
import MathlibExt.Probability.Concentration.SubgaussianVariance
import MathlibExt.Probability.Quantile
import MathlibExt.Probability.Statistics.EstimationRisk

/-!
# The mean of the worst share of n runs

A training method is run $n$ times with different seeds, and one reports the mean of the worst
$m$ of the $n$ results. How far is this number from the mean of the worst share $m / n$ of all
possible runs?

**Setting.** The runs are independent and have one law $\mu$ on $[0, 1]$, the law of the result of
the method over the seeds; the runs are the coordinates of $x \in \mathbb{R}^n$ under the product
law $\mu^{\otimes n}$, and the number $\hat c$ is computed once from them. With $1 \le m \le n$ and
$\alpha = m / n$, the reported number $\hat c$ is the mean of the $m$ smallest runs, and the true
value $c$ is the mean of the lowest share $\alpha$ of $\mu$,
$c = \max_t \bigl(t - \frac{1}{\alpha} \int (t - y)_+ \, d\mu(y)\bigr)$. A run with value $0$ is a
complete failure.

* `worstMean`: the mean of the $m$ smallest of $x_1, \dots, x_n$.
* `worstShareMean`: the mean $c$ of the worst share $\alpha$ of a law.
* `unfilledShare`: the mean of $(1 - N / m)_+$ for $N$ binomial with $n$ trials and success
  probability $m / n$.
* `worstMean_spec`: for $1 \le m \le n$, $\hat c$ is the largest value of
  $t - \frac{1}{m} \sum_i (t - x_i)_+$, the least value of $\sum_i w_i x_i$ over the weights
  $0 \le w_i \le 1/m$ with $\sum_i w_i = 1$, the mean for $m = n$, and moves by at most
  $|y - x_i| / m$ when $x_i$ is replaced by $y$.
* `worstShareMean_spec`: for a law on $[0, 1]$ and $0 < \alpha \le 1$, $c$ is an attained maximum
  over $t$, an attained minimum of $\frac{1}{\alpha} \int \theta(y) \, y \, d\mu$ over the weights
  $\theta$ with values in $[0, 1]$ and $\int \theta \, d\mu = \alpha$, lies in $[0, 1]$, and is the
  mean of $\mu$ for $\alpha = 1$.
* `integral_worstMean_bounds`: for $n$ independent runs with law $\mu$ on $[0, 1]$,
  $c \le E \hat c \le c + (1 - c) \, E(1 - N/m)_+$ and
  $E(1 - N/m)_+ \le \frac{1}{2} \sqrt{(1 - \alpha)/m}$.
* `worstMean_two_point`: for the law with mass $\alpha$ at $0$ and $1 - \alpha$ at $1$, $c = 0$ and
  $E \hat c = E(1 - N/m)_+$, so the upper bound is attained.
* `worstMean_concentration`: for $n$ independent runs with law $\mu$ on $[0, 1]$,
  $\operatorname{Var} \hat c \le n / (4 m^2)$, both tails of $\hat c$ around $E \hat c$ at $s \ge 0$
  are at most $\exp(-2 m^2 s^2 / n)$, and $E (\hat c - c)^2 \le n/(4 m^2) + (1 - \alpha)/(4 m)$.

**Reading.** For $n$ independent runs with a common law on $[0, 1]$ and $1 \le m \le n$, the mean of
the $m$ smallest runs is on average at least the mean $c$ of the worst share $\alpha = m / n$ of the
law, and at most $c + (1 - c) \, E(1 - N/m)_+ \le c + \frac{1}{2} \sqrt{(1 - \alpha)/m}$ on average;
for a fixed share $\alpha$ the last bound on the excess decreases like $1 / \sqrt{n}$. For a method
that fails completely with probability $\alpha$ and otherwise gives $1$, $c = 0$ and the average of
the reported number is exactly $E(1 - N/m)_+$: with $10$ runs and the worst one, $(0.9)^{10} \approx
0.349$ instead of $0$. The excess $E(1 - N/m)_+$ depends on $n$ and $m$, not only on the share
$\alpha = m/n$, so numbers for the same share at different numbers of runs are not comparable
without care. For independent runs with a common law on $[0, 1]$ the reported number has standard
deviation at most $\sqrt{n} / (2 m)$, and it is above its mean by $s \ge 0$ or more, or below it,
with probability at most $\exp(-2 m^2 s^2 / n)$ each: around its mean, not around $c$.

**Not claimed:** bounds for dependent runs, for runs with different laws or for results outside
$[0, 1]$ (the two forms of $\hat c$ hold for all real numbers); better bounds for a given method; a
bound for a single seed; an unbiased estimate; that the upper bound is attained when $c > 0$.

## References

* R. T. Rockafellar and S. Uryasev, *Optimization of conditional value-at-risk*, J. Risk 2 (2000),
  21–41 (not read; unverified).
* C. Acerbi and D. Tasche, *On the coherence of expected shortfall*, J. Banking Finance 26 (2002),
  1487–1503 (not read; unverified).
* H. Föllmer and T. Knispel, *Convex and coherent risk measures*, Encyclopedia of Quantitative
  Finance (2010), eq. (2.1) (not read; unverified).
* C. McDiarmid, *On the method of bounded differences*, Surveys in Combinatorics 1989, London
  Mathematical Society Lecture Note Series 141, Cambridge University Press, 1989, 148–188 (not read;
  unverified).
* M. J. Wainwright, *High-Dimensional Statistics: A Non-Asymptotic Viewpoint*, Cambridge University
  Press, 2019, §2.2 (the bounded differences inequality) (not read; unverified).
* F. Bach, *Learning Theory from First Principles*, MIT Press (2024), Section 1.2.1 (not read;
  unverified).
* W. Hoeffding, J. Amer. Statist. Assoc. 58 (1963), Theorem 2 (not read; unverified).
* B. Efron and C. Stein, "The Jackknife Estimate of Variance", Annals of Statistics 9 (1981), DOI
  10.1214/aos/1176345462 (not read; unverified).
* Casella–Berger, equation (7.3.1) (not read; unverified).
-/

@[expose] public section

namespace MathlibExt.Probability.Statistics.MeanOfWorstShare

open MeasureTheory ProbabilityTheory Finset Set

variable {n : ℕ}

/-- **For real numbers $x_1, \dots, x_n$ and a natural number $m$, the mean of the $m$ smallest
values is the least mean $\frac{1}{m} \sum_{i \in S} x_i$ over the sets $S$ of $m$ indices.**

For $1 \le m \le n$ it is the mean of the $m$ smallest values, ties broken in any way. For $m = 0$
the value is $0$ by the convention for a division by $0$, and for $m > n$ there is no such set and
the value is $0$, the infimum of an empty family; the theorems assume $1 \le m \le n$.

Source: introduced here. -/
noncomputable def worstMean (m : ℕ) (x : Fin n → ℝ) : ℝ :=
  ⨅ S : {S : Finset (Fin n) // S.card = m}, (∑ i ∈ S.1, x i) / m

/-- **For a law $\mu$ on $\mathbb{R}$ and a real $\alpha$, the mean of the worst share $\alpha$ of
$\mu$ is $c = \sup_t \bigl(t - \frac{1}{\alpha} \int (t - y)_+ \, d\mu(y)\bigr)$.**

For a probability law on $[0, 1]$ and $0 < \alpha \le 1$ the supremum is attained, for $\alpha < 1$
at a lower $\alpha$-quantile and for $\alpha = 1$ at $t = 1$, and $c$ is the mean of the lowest
share $\alpha$ of $\mu$, an atom at the quantile counted with the missing mass; for $\alpha = 1$ it
is the mean of $\mu$. For other measures and other values of $\alpha$ the expression is a real
number without this meaning, computed with the conventions that the integral of a function that is
not integrable is $0$, that a division by $\alpha = 0$ gives $0$, and that the supremum of values
that are not bounded above is $0$. For such a law and $0 < \alpha < 1$, $-c$ is the
Rockafellar-Uryasev formula of expected shortfall for the loss $-y$ at the level $1 - \alpha$.

Source: the Rockafellar–Uryasev formula of the expected shortfall, for the loss $-y$ at the level
$1 - \alpha$: R. T. Rockafellar and S. Uryasev, *Optimization of conditional value-at-risk*, J. Risk
2 (2000), 21–41 (not read; unverified). -/
noncomputable def worstShareMean (μ : Measure ℝ) (α : ℝ) : ℝ :=
  ⨆ t : ℝ, (t - (∫ y, max (t - y) 0 ∂μ) / α)

/-- **For $1 \le m \le n$, the mean of $(1 - N / m)_+$ for $N$ binomial with $n$ trials and success
probability $m / n$: $\sum_{k \le n} \binom{n}{k} (m/n)^k (1 - m/n)^{n - k} (1 - k/m)_+$.**

For other $n$ and $m$ the sum is defined, but it is not such a mean. For $1 \le m \le n$ and $n$
independent runs with a common law on $[0, 1]$, it bounds the excess of the expected mean of the $m$
smallest runs over the mean of the worst share, per unit of $1 - c$, and it is that expectation for
the law with mass $m / n$ at $0$ and $1 - m / n$ at $1$; it is $0$ for $m = n \ge 1$.

Source: introduced here. -/
noncomputable def unfilledShare (n m : ℕ) : ℝ :=
  ∑ k ∈ range (n + 1), (n.choose k : ℝ) * ((m : ℝ) / n) ^ k * (1 - (m : ℝ) / n) ^ (n - k) *
    max (1 - (k : ℝ) / m) 0

section Sample

variable {m : ℕ}

-- There is a set of `m` indices when `m ≤ n`.
private theorem nonempty_card_eq (hmn : m ≤ n) :
    Nonempty {S : Finset (Fin n) // S.card = m} := by
  obtain ⟨S, -, hS⟩ :=
    Finset.exists_subset_card_eq (show m ≤ (univ : Finset (Fin n)).card by simpa using hmn)
  exact ⟨⟨S, hS⟩⟩

-- The mean of the `m` smallest is at most the mean over any set of `m` indices.
private theorem worstMean_le (x : Fin n → ℝ) {S : Finset (Fin n)} (hS : S.card = m) :
    worstMean m x ≤ (∑ i ∈ S, x i) / m :=
  ciInf_le (Finite.bddBelow_range
    (fun S : {S : Finset (Fin n) // S.card = m} => (∑ i ∈ S.1, x i) / m)) ⟨S, hS⟩

-- The mean of the `m` smallest is the mean over some set of `m` indices.
private theorem exists_worstMean_eq (hmn : m ≤ n) (x : Fin n → ℝ) :
    ∃ S : Finset (Fin n), S.card = m ∧ worstMean m x = (∑ i ∈ S, x i) / m := by
  have := nonempty_card_eq (n := n) hmn
  obtain ⟨⟨S, hS⟩, h⟩ := (Set.range_nonempty
    (fun S : {S : Finset (Fin n) // S.card = m} => (∑ i ∈ S.1, x i) / m)).csInf_mem
    (Set.finite_range _)
  exact ⟨S, hS, h.symm⟩

-- In a set of `m` indices with the least mean, every value is at most every value outside.
private theorem le_of_mem_of_notMem {x : Fin n → ℝ} {S : Finset (Fin n)} (hm : 1 ≤ m)
    (hS : S.card = m) (hmin : worstMean m x = (∑ i ∈ S, x i) / m) {i j : Fin n} (hi : i ∈ S)
    (hj : j ∉ S) : x i ≤ x j := by
  have hj' : j ∉ S.erase i := fun h => hj (mem_of_mem_erase h)
  have hcard : (insert j (S.erase i)).card = m := by
    rw [card_insert_of_notMem hj', card_erase_of_mem hi, hS]
    omega
  have h1 := worstMean_le x hcard
  rw [hmin, sum_insert hj'] at h1
  have h2 := sum_erase_add S x hi
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  rw [div_le_div_iff_of_pos_right hmpos] at h1
  linarith

-- The objective `t - Σ (t - x_i)₊ / m` is at most the mean over any set of `m` indices.
private theorem objective_le (hm : 1 ≤ m) (x : Fin n → ℝ) (t : ℝ) {S : Finset (Fin n)}
    (hS : S.card = m) : t - (∑ i, max (t - x i) 0) / m ≤ (∑ i ∈ S, x i) / m := by
  have h1 : ∑ i ∈ S, (t - x i) ≤ ∑ i, max (t - x i) 0 :=
    (sum_le_sum fun i _ => le_max_left _ _).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ S) fun i _ _ => le_max_right _ _)
  rw [sum_sub_distrib, sum_const, hS, nsmul_eq_mul] at h1
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have h2 : t - (∑ i, max (t - x i) 0) / m ≤ t - (m * t - ∑ i ∈ S, x i) / m := by
    gcongr
  calc t - (∑ i, max (t - x i) 0) / m ≤ t - (m * t - ∑ i ∈ S, x i) / m := h2
    _ = (∑ i ∈ S, x i) / m := by field_simp; ring

-- The objective at the largest of the `m` smallest values is their mean.
private theorem exists_objective_eq (hm : 1 ≤ m) (hmn : m ≤ n) (x : Fin n → ℝ) :
    ∃ t, t - (∑ i, max (t - x i) 0) / m = worstMean m x := by
  obtain ⟨S, hS, hmin⟩ := exists_worstMean_eq hmn x
  have hne : S.Nonempty := card_pos.mp (by omega)
  refine ⟨S.sup' hne x, ?_⟩
  obtain ⟨i₀, hi₀, ht⟩ := exists_mem_eq_sup' hne x
  have hin : ∀ i ∈ S, max (S.sup' hne x - x i) 0 = S.sup' hne x - x i := fun i hi =>
    max_eq_left (sub_nonneg.2 (le_sup' x hi))
  have hout : ∀ i ∈ Sᶜ, max (S.sup' hne x - x i) 0 = 0 := fun i hi => by
    refine max_eq_right (sub_nonpos.2 ?_)
    rw [ht]
    exact le_of_mem_of_notMem hm hS hmin hi₀ (mem_compl.1 hi)
  rw [← sum_add_sum_compl S, sum_congr rfl hin, sum_congr rfl hout, sum_const_zero, add_zero,
    sum_sub_distrib, sum_const, hS, nsmul_eq_mul, hmin]
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  field_simp
  ring

-- Two samples whose sums over every set differ by at most `D` have means of the `m` smallest
-- within `D / m`.
private theorem abs_worstMean_diff_le (hm : 1 ≤ m) (hmn : m ≤ n) (x x' : Fin n → ℝ) {D : ℝ}
    (hD : ∀ S : Finset (Fin n), |∑ i ∈ S, x' i - ∑ i ∈ S, x i| ≤ D) :
    |worstMean m x' - worstMean m x| ≤ D / m := by
  obtain ⟨S, hS, hx⟩ := exists_worstMean_eq hmn x
  obtain ⟨S', hS', hx'⟩ := exists_worstMean_eq hmn x'
  have h1 := worstMean_le x' hS
  have h2 := worstMean_le x hS'
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have e1 := (abs_le.1 (hD S)).2
  have e2 := (abs_le.1 (hD S')).1
  rw [abs_le]
  constructor
  · rw [hx']
    have : worstMean m x ≤ (∑ i ∈ S', x' i + D) / m := h2.trans (by gcongr; linarith)
    rw [add_div] at this
    linarith
  · rw [hx]
    have : worstMean m x' ≤ (∑ i ∈ S, x i + D) / m := h1.trans (by gcongr; linarith)
    rw [add_div] at this
    linarith

/-- **For $1 \le m \le n$ and real numbers $x_1, \dots, x_n$, the mean $\hat c$ of the $m$ smallest
is the largest value of $t - \frac{1}{m} \sum_i (t - x_i)_+$ over real $t$ and the least value of
$\sum_i w_i x_i$ over the weights $0 \le w_i \le 1/m$ with $\sum_i w_i = 1$; for $m = n$ it is the
mean, and changing one $x_i$ to $y$ moves it by at most $|y - x_i| / m$.**

Let $\hat c$ be the least mean of $m$ of the $x_i$. Then:

1. $\hat c = \max_t \bigl(t - \frac{1}{m} \sum_i (t - x_i)_+\bigr)$, and the maximum is attained;
2. $\hat c = \min \sum_i w_i x_i$ over the weights $w$ with $0 \le w_i \le 1/m$ and
   $\sum_i w_i = 1$, and the minimum is attained;
3. for $m = n$, $\hat c = \frac{1}{n} \sum_i x_i$;
4. for every $i$ and $y$, replacing $x_i$ by $y$ changes $\hat c$ by at most $|y - x_i| / m$.

Source: derived here, except that for $m < n$ item 1 also follows from the agreement of the
quantile-integral and Rockafellar-Uryasev definitions of expected shortfall on finite loss
distributions and from the attainment of the Rockafellar-Uryasev infimum at the value-at-risk,
applied to the losses $-x_i$ with weights $1/n$ at the level $1 - m/n$ (not formalized), proved in
the library in a module that cites R. T. Rockafellar and S. Uryasev, *Optimization of conditional
value-at-risk*, J. Risk 2 (2000), 21–41 (not read; unverified); C. Acerbi and D. Tasche, *On the
coherence of expected shortfall*, J. Banking Finance 26 (2002), 1487–1503 (not read; unverified); H.
Föllmer and T. Knispel, *Convex and coherent risk measures*, Encyclopedia of Quantitative Finance
(2010), eq. (2.1) (not read; unverified). -/
theorem worstMean_spec {m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (x : Fin n → ℝ) :
    IsGreatest (Set.range fun t : ℝ => t - (∑ i, max (t - x i) 0) / m) (worstMean m x) ∧
    IsLeast {v | ∃ w : Fin n → ℝ, (∀ i, 0 ≤ w i ∧ w i ≤ 1 / m) ∧ ∑ i, w i = 1 ∧
      ∑ i, w i * x i = v} (worstMean m x) ∧
    worstMean n x = (∑ i, x i) / n ∧
    ∀ i y, |worstMean m (Function.update x i y) - worstMean m x| ≤ |y - x i| / m := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hgreat : IsGreatest (Set.range fun t : ℝ => t - (∑ i, max (t - x i) 0) / m)
      (worstMean m x) := by
    obtain ⟨t, ht⟩ := exists_objective_eq hm hmn x
    refine ⟨⟨t, ht⟩, ?_⟩
    rintro _ ⟨t', rfl⟩
    have := nonempty_card_eq (n := n) hmn
    exact le_ciInf fun S => objective_le hm x t' S.2
  refine ⟨hgreat, ⟨?_, ?_⟩, ?_, ?_⟩
  · obtain ⟨S, hS, hmin⟩ := exists_worstMean_eq hmn x
    refine ⟨fun i => if i ∈ S then 1 / m else 0, fun i => ?_, ?_, ?_⟩
    · dsimp only
      split_ifs
      · exact ⟨by positivity, le_rfl⟩
      · exact ⟨le_rfl, by positivity⟩
    · rw [sum_ite_mem, Finset.univ_inter, sum_const, hS, nsmul_eq_mul]
      field_simp
    · rw [hmin]
      simp only [ite_mul, zero_mul, sum_ite_mem, Finset.univ_inter, ← mul_sum]
      field_simp
  · rintro _ ⟨w, hw, hsum, rfl⟩
    obtain ⟨⟨t, ht⟩, -⟩ := hgreat
    rw [← ht]
    have h1 : ∑ i, w i * max (t - x i) 0 ≤ (∑ i, max (t - x i) 0) / m := by
      rw [sum_div]
      refine sum_le_sum fun i _ => ?_
      rw [div_eq_mul_one_div, mul_comm]
      exact mul_le_mul_of_nonneg_left (hw i).2 (le_max_right _ _)
    have h2 : ∑ i, w i * (t - x i) ≤ ∑ i, w i * max (t - x i) 0 :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (le_max_left _ _) (hw i).1
    have h3 : ∑ i, w i * (t - x i) = t - ∑ i, w i * x i := by
      simp only [mul_sub, sum_sub_distrib, mul_comm (w _) t, ← mul_sum, hsum, mul_one]
    linarith
  · have hne : Nonempty {S : Finset (Fin n) // S.card = n} := ⟨⟨univ, card_fin n⟩⟩
    refine le_antisymm (worstMean_le x (card_fin n)) (le_ciInf fun S => ?_)
    rw [Finset.eq_univ_of_card S.1 (by simpa using S.2)]
  · intro i y
    refine abs_worstMean_diff_le hm hmn x _ fun S => ?_
    rw [← sum_sub_distrib]
    have : ∀ j ∈ S, Function.update x i y j - x j = if j = i then y - x i else 0 := fun j _ => by
      by_cases h : j = i
      · subst h; simp
      · simp [h]
    rw [sum_congr rfl this, sum_ite_eq']
    split_ifs
    · exact le_rfl
    · simp

section Law

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

-- Almost every value lies in `[0, 1]`.
private theorem ae_mem_Icc (hμ : μ (Set.Icc 0 1) = 1) : ∀ᵐ y ∂μ, y ∈ Set.Icc (0 : ℝ) 1 :=
  mem_ae_iff.2 ((prob_compl_eq_zero_iff measurableSet_Icc).2 hμ)

-- A measurable function bounded on `[0, 1]` is integrable.
private theorem integrable_of_bound (hμ : μ (Set.Icc 0 1) = 1) {g : ℝ → ℝ} (hg : Measurable g)
    (C : ℝ) (hC : ∀ y ∈ Set.Icc (0 : ℝ) 1, |g y| ≤ C) : Integrable g μ :=
  Integrable.of_bound hg.aestronglyMeasurable C ((ae_mem_Icc hμ).mono fun y hy => by
    rw [Real.norm_eq_abs]
    exact hC y hy)

-- A weight `θ` with values in `[0, 1]` and integral `α` bounds the objective at every `t`.
private theorem objective_le_weight (hμ : μ (Set.Icc 0 1) = 1) {α : ℝ} (hα : 0 < α)
    {θ : ℝ → ℝ} (hθ : Measurable θ) (hθ01 : ∀ y, θ y ∈ Set.Icc 0 1) (hθα : ∫ y, θ y ∂μ = α)
    (t : ℝ) : t - (∫ y, max (t - y) 0 ∂μ) / α ≤ (∫ y, θ y * y ∂μ) / α := by
  have hmax : Integrable (fun y => max (t - y) 0) μ :=
    integrable_of_bound hμ (by fun_prop) (|t| + 1) fun y hy => by
      rw [abs_of_nonneg (le_max_right _ _)]
      refine max_le ?_ (by positivity)
      linarith [le_abs_self t, hy.1]
  have hθi : Integrable θ μ := integrable_of_bound hμ hθ 1 fun y _ => by
    rw [abs_of_nonneg (hθ01 y).1]
    exact (hθ01 y).2
  have hθy : Integrable (fun y => θ y * y) μ := integrable_of_bound hμ (hθ.mul measurable_id) 1
    fun y hy => by
      rw [abs_mul, abs_of_nonneg (hθ01 y).1, abs_of_nonneg hy.1]
      nlinarith [(hθ01 y).1, (hθ01 y).2, hy.1, hy.2]
  have hle : ∫ y, (t * θ y - θ y * y) ∂μ ≤ ∫ y, max (t - y) 0 ∂μ :=
    integral_mono ((hθi.const_mul t).sub hθy) hmax fun y => by
      have h01 := hθ01 y
      rcases le_or_gt 0 (t - y) with h | h
      · rw [max_eq_left h]
        nlinarith [h01.1, h01.2]
      · rw [max_eq_right h.le]
        nlinarith [h01.1]
  rw [integral_sub (hθi.const_mul t) hθy, integral_const_mul, hθα] at hle
  rw [div_eq_mul_inv, div_eq_mul_inv]
  have hinv : 0 < α⁻¹ := inv_pos.2 hα
  have : t = t * α * α⁻¹ := by field_simp
  nlinarith

-- The lower `α`-quantile splits the law: the mass below it is at most `α`, up to it at least `α`.
private theorem exists_split (hμ : μ (Set.Icc 0 1) = 1) {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) :
    ∃ q : ℝ, μ.real (Set.Iio q) ≤ α ∧ α ≤ μ.real (Set.Iic q) := by
  rcases lt_or_eq_of_le hα1 with h | h
  · have hu : α ∈ Set.Ioo (0 : ℝ) 1 := ⟨hα, h⟩
    refine ⟨cdfQuantile μ α, ?_, ?_⟩
    · have hmono : Monotone (cdf μ) := (cdf μ).mono
      have hlim := hmono.tendsto_leftLim (cdfQuantile μ α)
      have hle : Function.leftLim (cdf μ) (cdfQuantile μ α) ≤ α :=
        le_of_tendsto hlim (eventually_nhdsWithin_of_forall fun x hx => by
          by_contra hcon
          have := (cdfQuantile_le_iff μ hu).2 (not_le.1 hcon).le
          exact absurd hx (not_lt.2 this))
      have hIio := (cdf μ).measure_Iio (tendsto_cdf_atBot μ) (cdfQuantile μ α)
      rw [measure_cdf, sub_zero] at hIio
      have hnn : 0 ≤ Function.leftLim (cdf μ) (cdfQuantile μ α) :=
        le_trans (cdf_nonneg μ (cdfQuantile μ α - 1)) (hmono.le_leftLim (sub_one_lt _))
      rw [measureReal_def, hIio, ENNReal.toReal_ofReal hnn]
      exact hle
    · rw [← cdf_eq_real]
      exact (cdfQuantile_le_iff μ hu).1 le_rfl
  · subst h
    refine ⟨1, measureReal_le_one, ?_⟩
    · have h1 : μ.real (Set.Icc 0 1) = 1 := by rw [measureReal_def, hμ, ENNReal.toReal_one]
      calc (1 : ℝ) = μ.real (Set.Icc 0 1) := h1.symm
        _ ≤ μ.real (Set.Iic 1) := measureReal_mono Set.Icc_subset_Iic_self

-- An optimal weight: all the mass below the quantile, a share of the atom at the quantile.
private theorem exists_optimal_weight (hμ : μ (Set.Icc 0 1) = 1) {α : ℝ} (hα : 0 < α)
    (hα1 : α ≤ 1) : ∃ q : ℝ, ∃ θ : ℝ → ℝ, Measurable θ ∧ (∀ y, θ y ∈ Set.Icc 0 1) ∧
      ∫ y, θ y ∂μ = α ∧ q - (∫ y, max (q - y) 0 ∂μ) / α = (∫ y, θ y * y ∂μ) / α := by
  obtain ⟨q, ha, hb⟩ := exists_split hμ hα hα1
  set a := μ.real (Set.Iio q)
  set b := μ.real (Set.Iic q)
  have hab : b = a + μ.real {q} := by
    change μ.real (Set.Iic q) = μ.real (Set.Iio q) + μ.real {q}
    rw [← Set.Iio_union_right, measureReal_union (by simp) (measurableSet_singleton q)]
  set lam := (α - a) / (b - a)
  have hlam : lam ∈ Set.Icc (0 : ℝ) 1 := by
    rcases eq_or_lt_of_le (show a ≤ b by linarith) with he | hlt
    · simp [lam, he]
    · exact ⟨div_nonneg (by linarith) (by linarith),
        (div_le_one (by linarith)).2 (by linarith)⟩
  let θ : ℝ → ℝ := fun y =>
    (Set.Iio q).indicator (fun _ => (1 : ℝ)) y + lam * ({q} : Set ℝ).indicator (fun _ => 1) y
  have hθm : Measurable θ :=
    (measurable_const.indicator measurableSet_Iio).add
      (measurable_const.mul (measurable_const.indicator (measurableSet_singleton q)))
  have hθ01 : ∀ y, θ y ∈ Set.Icc 0 1 := fun y => by
    simp only [θ, Set.indicator_apply, Set.mem_Iio, Set.mem_singleton_iff]
    by_cases h1 : y < q
    · simp [h1, h1.ne]
    · by_cases h2 : y = q
      · simp [h2, hlam.1, hlam.2]
      · simp [h1, h2]
  have hθα : ∫ y, θ y ∂μ = α := by
    simp only [θ]
    rw [integral_add ((integrable_const _).indicator measurableSet_Iio)
      (((integrable_const _).indicator (measurableSet_singleton q)).const_mul _),
      integral_const_mul, integral_indicator_const _ measurableSet_Iio,
      integral_indicator_const _ (measurableSet_singleton q), smul_eq_mul, smul_eq_mul, mul_one,
      mul_one]
    rcases eq_or_lt_of_le (show a ≤ b by linarith) with he | hlt
    · have : μ.real {q} = 0 := by linarith
      rw [this, mul_zero, add_zero]
      linarith
    · change a + lam * μ.real {q} = α
      have : μ.real {q} = b - a := by linarith
      rw [this, div_mul_cancel₀ _ (by linarith)]
      ring
  refine ⟨q, θ, hθm, hθ01, hθα, ?_⟩
  have hθi : Integrable θ μ := integrable_of_bound hμ hθm 1 fun y _ => by
    rw [abs_of_nonneg (hθ01 y).1]
    exact (hθ01 y).2
  have hθy : Integrable (fun y => θ y * y) μ := integrable_of_bound hμ (hθm.mul measurable_id) 1
    fun y hy => by
      rw [abs_mul, abs_of_nonneg (hθ01 y).1, abs_of_nonneg hy.1]
      nlinarith [(hθ01 y).1, (hθ01 y).2, hy.1, hy.2]
  have hpt : (fun y => max (q - y) 0) = fun y => q * θ y - θ y * y := by
    funext y
    simp only [θ, Set.indicator_apply, Set.mem_Iio, Set.mem_singleton_iff]
    by_cases h1 : y < q
    · simp [h1, h1.ne, max_eq_left (sub_nonneg.2 h1.le)]
    · by_cases h2 : y = q
      · simp [h2]
        ring
      · simp [h1, h2, max_eq_right (sub_nonpos.2 (not_lt.1 h1))]
  rw [hpt, integral_sub (hθi.const_mul q) hθy, integral_const_mul, hθα]
  field_simp
  ring

-- The variational value, the dual value and their range.
private theorem worstShareMean_eq (hμ : μ (Set.Icc 0 1) = 1) {α : ℝ} (hα : 0 < α)
    (hα1 : α ≤ 1) :
    IsGreatest (Set.range fun t : ℝ => t - (∫ y, max (t - y) 0 ∂μ) / α) (worstShareMean μ α) ∧
    IsLeast {v | ∃ θ : ℝ → ℝ, Measurable θ ∧ (∀ y, θ y ∈ Set.Icc 0 1) ∧ ∫ y, θ y ∂μ = α ∧
      (∫ y, θ y * y ∂μ) / α = v} (worstShareMean μ α) ∧
    worstShareMean μ α ∈ Set.Icc 0 1 := by
  obtain ⟨q, θ, hθm, hθ01, hθα, hq⟩ := exists_optimal_weight hμ hα hα1
  have hG : IsGreatest (Set.range fun t : ℝ => t - (∫ y, max (t - y) 0 ∂μ) / α)
      (q - (∫ y, max (q - y) 0 ∂μ) / α) := by
    refine ⟨⟨q, rfl⟩, ?_⟩
    rintro _ ⟨t, rfl⟩
    rw [hq]
    exact objective_le_weight hμ hα hθm hθ01 hθα t
  have hc : worstShareMean μ α = q - (∫ y, max (q - y) 0 ∂μ) / α := hG.csSup_eq
  refine ⟨hc ▸ hG, ⟨⟨θ, hθm, hθ01, hθα, by rw [hc, hq]⟩, ?_⟩, ?_⟩
  · rintro _ ⟨θ', hθ'm, hθ'01, hθ'α, rfl⟩
    rw [hc]
    exact objective_le_weight hμ hα hθ'm hθ'01 hθ'α q
  · rw [hc, hq]
    have hθy : Integrable (fun y => θ y * y) μ := integrable_of_bound hμ (hθm.mul measurable_id) 1
      fun y hy => by
        rw [abs_mul, abs_of_nonneg (hθ01 y).1, abs_of_nonneg hy.1]
        nlinarith [(hθ01 y).1, (hθ01 y).2, hy.1, hy.2]
    have hθi : Integrable θ μ := integrable_of_bound hμ hθm 1 fun y _ => by
      rw [abs_of_nonneg (hθ01 y).1]
      exact (hθ01 y).2
    constructor
    · refine div_nonneg (integral_nonneg_of_ae ((ae_mem_Icc hμ).mono fun y hy => ?_)) hα.le
      exact mul_nonneg (hθ01 y).1 hy.1
    · rw [div_le_one hα, ← hθα]
      refine integral_mono_ae hθy hθi ((ae_mem_Icc hμ).mono fun y hy => ?_)
      nlinarith [(hθ01 y).1, hy.2]

end Law

/-- **For a probability law $\mu$ on $\mathbb{R}$ with $\mu([0, 1]) = 1$ and $0 < \alpha \le 1$,
the mean $c$ of the worst share $\alpha$ is the attained maximum of
$t - \frac{1}{\alpha} \int (t - y)_+ \, d\mu$, the attained minimum of
$\frac{1}{\alpha} \int \theta(y) \, y \, d\mu$ over the measurable $\theta : \mathbb{R} \to [0, 1]$
with $\int \theta \, d\mu = \alpha$, and a number in $[0, 1]$; for $\alpha = 1$ it is the mean of
$\mu$.**

With $c = \sup_t \bigl(t - \frac{1}{\alpha} \int (t - y)_+ \, d\mu\bigr)$:

1. the supremum is attained;
2. $c \le \frac{1}{\alpha} \int \theta(y) \, y \, d\mu$ for every such $\theta$, with equality for
   some such $\theta$;
3. $0 \le c \le 1$;
4. for $\alpha = 1$, $c = \int y \, d\mu$.

Source: derived here, except that for laws with finitely many values and $0 < \alpha < 1$ the
attainment in item 1 also follows from the attainment of the Rockafellar-Uryasev infimum at the
value-at-risk, applied to the loss $-y$ at the level $1 - \alpha$ (not formalized), proved in the
library in a module that cites R. T. Rockafellar and S. Uryasev, *Optimization of conditional
value-at-risk*, J. Risk 2 (2000), 21–41 (not read; unverified); C. Acerbi and D. Tasche, *On the
coherence of expected shortfall*, J. Banking Finance 26 (2002), 1487–1503 (not read; unverified); H.
Föllmer and T. Knispel, *Convex and coherent risk measures*, Encyclopedia of Quantitative Finance
(2010), eq. (2.1) (not read; unverified). -/
theorem worstShareMean_spec {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ (Set.Icc 0 1) = 1)
    {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) :
    IsGreatest (Set.range fun t : ℝ => t - (∫ y, max (t - y) 0 ∂μ) / α) (worstShareMean μ α) ∧
    IsLeast {v | ∃ θ : ℝ → ℝ, Measurable θ ∧ (∀ y, θ y ∈ Set.Icc 0 1) ∧ ∫ y, θ y ∂μ = α ∧
      (∫ y, θ y * y ∂μ) / α = v} (worstShareMean μ α) ∧
    worstShareMean μ α ∈ Set.Icc 0 1 ∧ worstShareMean μ 1 = ∫ y, y ∂μ := by
  obtain ⟨h1, h2, h3⟩ := worstShareMean_eq hμ hα hα1
  refine ⟨h1, h2, h3, le_antisymm ?_ ?_⟩
  · have := (worstShareMean_eq hμ one_pos le_rfl).2.1.2
      ⟨fun _ => 1, measurable_const, fun _ => ⟨zero_le_one, le_rfl⟩, by simp, rfl⟩
    simpa using this
  · have hup := (worstShareMean_eq hμ one_pos le_rfl).1.2 ⟨1, rfl⟩
    have hint : ∫ y, max (1 - y) 0 ∂μ = 1 - ∫ y, y ∂μ := by
      have hid : Integrable (fun y : ℝ => y) μ := integrable_of_bound hμ measurable_id 1
        fun y hy => by rw [abs_of_nonneg hy.1]; exact hy.2
      rw [integral_congr_ae ((ae_mem_Icc hμ).mono fun y hy =>
        (max_eq_left (sub_nonneg.2 hy.2) : max (1 - y) 0 = 1 - y)),
        integral_sub (integrable_const _) hid]
      simp
    simp only [hint, div_one] at hup
    linarith

section Binomial

-- Taking out the factor `k` of a binomial sum.
private theorem sum_choose_mul_mul (F : ℕ → ℝ) (n : ℕ) (p q : ℝ) :
    ∑ k ∈ range (n + 2), ((n + 1).choose k : ℝ) * p ^ k * q ^ (n + 1 - k) * (k * F k) =
      (n + 1) * p * ∑ j ∈ range (n + 1), (n.choose j : ℝ) * p ^ j * q ^ (n - j) * F (j + 1) := by
  rw [sum_range_succ', mul_sum]
  simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
  refine sum_congr rfl fun j _ => ?_
  have hc : ((n + 1).choose (j + 1) : ℝ) * ((j : ℝ) + 1) = ((n : ℝ) + 1) * n.choose j := by
    exact_mod_cast (Nat.add_one_mul_choose_eq n j).symm
  have he : n + 1 - (j + 1) = n - j := by omega
  rw [he]
  push_cast
  calc ((n + 1).choose (j + 1) : ℝ) * p ^ (j + 1) * q ^ (n - j) * (((j : ℝ) + 1) * F (j + 1))
      = (((n + 1).choose (j + 1) : ℝ) * ((j : ℝ) + 1)) * p ^ (j + 1) * q ^ (n - j) *
          F (j + 1) := by ring
    _ = _ := by rw [hc]; ring

-- The total, the mean and the second moment of the binomial weights.
private theorem binomial_moments (n : ℕ) (p : ℝ) :
    ∑ k ∈ range (n + 1), (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) = 1 ∧
    ∑ k ∈ range (n + 1), (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) * k = n * p ∧
    ∑ k ∈ range (n + 1), (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) * (k : ℝ) ^ 2 =
      n * p * ((n - 1) * p + 1) := by
  have h0 : ∀ N : ℕ, ∑ k ∈ range (N + 1), (N.choose k : ℝ) * p ^ k * (1 - p) ^ (N - k) = 1 :=
    fun N => by
      calc ∑ k ∈ range (N + 1), (N.choose k : ℝ) * p ^ k * (1 - p) ^ (N - k)
          = ∑ k ∈ range (N + 1), p ^ k * (1 - p) ^ (N - k) * N.choose k :=
            sum_congr rfl fun k _ => by ring
        _ = (p + (1 - p)) ^ N := (add_pow p (1 - p) N).symm
        _ = 1 := by rw [add_sub_cancel, one_pow]
  have h1 : ∀ N : ℕ, ∑ k ∈ range (N + 1), (N.choose k : ℝ) * p ^ k * (1 - p) ^ (N - k) * k =
      N * p := by
    intro N
    cases N with
    | zero => simp
    | succ N =>
      have := sum_choose_mul_mul (fun _ => 1) N p (1 - p)
      simp only [mul_one] at this
      rw [this, h0 N]
      push_cast
      ring
  refine ⟨h0 n, h1 n, ?_⟩
  cases n with
  | zero => simp
  | succ N =>
    have := sum_choose_mul_mul (fun k => (k : ℝ)) N p (1 - p)
    have e : ∀ k : ℕ, (k : ℝ) ^ 2 = k * k := fun k => sq _
    simp only [e]
    rw [this]
    have h2 : ∑ j ∈ range (N + 1), (N.choose j : ℝ) * p ^ j * (1 - p) ^ (N - j) *
        ((j + 1 : ℕ) : ℝ) = N * p + 1 := by
      push_cast
      simp only [mul_add, mul_one, sum_add_distrib, h1 N, h0 N]
    rw [h2]
    push_cast
    ring

-- Twice the positive part is the value plus its absolute value.
private theorem max_zero_eq (y : ℝ) : max y 0 = (y + |y|) / 2 := by
  rcases le_total 0 y with h | h
  · rw [max_eq_left h, abs_of_nonneg h]
    ring
  · rw [max_eq_right h, abs_of_nonpos h]
    ring

-- The mean of `(1 - N / m)₊` for a binomial `N` with `n` trials and mean `m`.
private theorem unfilledShare_le {m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    unfilledShare n m ≤ Real.sqrt ((1 - (m : ℝ) / n) / m) / 2 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  set p : ℝ := (m : ℝ) / n with hpdef
  have hnp : (n : ℝ) * p = m := by rw [hpdef]; field_simp
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by rw [hpdef, div_le_one hn]; exact_mod_cast hmn
  obtain ⟨h0, h1, h2⟩ := binomial_moments n p
  set b : ℕ → ℝ := fun k => (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) with hbdef
  have hb : ∀ k, 0 ≤ b k := fun k => by
    have : 0 ≤ 1 - p := by linarith
    positivity
  have hY : ∑ k ∈ range (n + 1), b k * (1 - (k : ℝ) / m) = 0 := by
    have : ∀ k ∈ range (n + 1), b k * (1 - (k : ℝ) / m) = b k - b k * k / m := fun k _ => by
      ring
    rw [sum_congr rfl this, sum_sub_distrib, ← sum_div, h0, h1, hnp, div_self hmpos.ne', sub_self]
  have hY2 : ∑ k ∈ range (n + 1), b k * (1 - (k : ℝ) / m) ^ 2 = (1 - p) / m := by
    have : ∀ k ∈ range (n + 1), b k * (1 - (k : ℝ) / m) ^ 2 =
        b k - 2 * (b k * k) / m + b k * (k : ℝ) ^ 2 / m ^ 2 := fun k _ => by
      field_simp
      ring
    rw [sum_congr rfl this, sum_add_distrib, sum_sub_distrib, ← sum_div, ← sum_div, ← mul_sum,
      h0, h1, h2]
    have hnp' : (n : ℝ) * p * ((n - 1) * p + 1) = m * (m - p + 1) := by
      rw [show (n : ℝ) * p * ((n - 1) * p + 1) = (n * p) * (n * p - p + 1) by ring, hnp]
    rw [hnp', hnp]
    field_simp
    ring
  have hU : unfilledShare n m = (∑ k ∈ range (n + 1), b k * |1 - (k : ℝ) / m|) / 2 := by
    unfold unfilledShare
    have : ∀ k ∈ range (n + 1), (n.choose k : ℝ) * ((m : ℝ) / n) ^ k *
        (1 - (m : ℝ) / n) ^ (n - k) * max (1 - (k : ℝ) / m) 0 =
        (b k * (1 - (k : ℝ) / m) + b k * |1 - (k : ℝ) / m|) / 2 := fun k _ => by
      rw [max_zero_eq]
      simp only [hbdef, hpdef]
      ring
    rw [sum_congr rfl this, ← sum_div, sum_add_distrib, hY, zero_add]
  have hcs : (∑ k ∈ range (n + 1), b k * |1 - (k : ℝ) / m|) ^ 2 ≤ (1 - p) / m := by
    have h := sum_mul_sq_le_sq_mul_sq (range (n + 1)) (fun k => Real.sqrt (b k))
      (fun k => Real.sqrt (b k) * |1 - (k : ℝ) / m|)
    have e1 : ∀ k, Real.sqrt (b k) * (Real.sqrt (b k) * |1 - (k : ℝ) / m|) =
        b k * |1 - (k : ℝ) / m| := fun k => by
      rw [← mul_assoc, Real.mul_self_sqrt (hb k)]
    have e2 : ∀ k, Real.sqrt (b k) ^ 2 = b k := fun k => Real.sq_sqrt (hb k)
    have e3 : ∀ k, (Real.sqrt (b k) * |1 - (k : ℝ) / m|) ^ 2 = b k * (1 - (k : ℝ) / m) ^ 2 :=
      fun k => by rw [mul_pow, Real.sq_sqrt (hb k), sq_abs]
    simp only [e1, e2, e3] at h
    rw [h0, one_mul, hY2] at h
    exact h
  have hnn : 0 ≤ ∑ k ∈ range (n + 1), b k * |1 - (k : ℝ) / m| :=
    sum_nonneg fun k _ => mul_nonneg (hb k) (abs_nonneg _)
  rw [hU]
  gcongr
  exact Real.le_sqrt_of_sq_le hcs

end Binomial

section Product

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

-- If almost every run lies in `A`, almost every sample has all its runs in `A`.
private theorem ae_forall_mem {A : Set ℝ} (hA : MeasurableSet A) (hμA : μ A = 1) :
    ∀ᵐ x ∂(Measure.pi fun _ : Fin n => μ), ∀ i, x i ∈ A := by
  have hm : MeasurableSet (Set.univ.pi fun _ : Fin n => A) := MeasurableSet.univ_pi fun _ => hA
  have h : (Measure.pi fun _ : Fin n => μ) (Set.univ.pi fun _ => A) = 1 := by
    rw [Measure.pi_pi]
    simp [hμA]
  have hs : (Set.univ.pi fun _ : Fin n => A) ∈ ae (Measure.pi fun _ : Fin n => μ) :=
    mem_ae_iff.2 ((prob_compl_eq_zero_iff hm).2 h)
  filter_upwards [hs] with x hx i
  exact (Set.mem_univ_pi.1 hx) i

-- Almost every sample lies in the unit cube.
private theorem ae_mem_cube (hμ : μ (Set.Icc 0 1) = 1) :
    ∀ᵐ x ∂(Measure.pi fun _ : Fin n => μ), ∀ i, x i ∈ Set.Icc (0 : ℝ) 1 :=
  ae_forall_mem measurableSet_Icc hμ

-- A measurable function bounded on the cube is integrable for the product law.
private theorem integrable_of_cube_bound (hμ : μ (Set.Icc 0 1) = 1)
    {g : (Fin n → ℝ) → ℝ} (hg : Measurable g) (C : ℝ)
    (hC : ∀ x : Fin n → ℝ, (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) → |g x| ≤ C) :
    Integrable g (Measure.pi fun _ : Fin n => μ) :=
  Integrable.of_bound hg.aestronglyMeasurable C ((ae_mem_cube hμ).mono fun x hx => by
    rw [Real.norm_eq_abs]
    exact hC x hx)

-- The mean of the `m` smallest is measurable.
private theorem measurable_worstMean (m : ℕ) :
    Measurable (worstMean (n := n) m) :=
  Measurable.iInf fun _ => (Finset.measurable_sum _ fun i _ => measurable_pi_apply i).div_const _

-- On the cube the mean of the `m` smallest lies in `[0, 1]`.
private theorem worstMean_mem_Icc {m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) {x : Fin n → ℝ}
    (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) : worstMean m x ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨S, hS, h⟩ := exists_worstMean_eq hmn x
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  rw [h]
  constructor
  · exact div_nonneg (sum_nonneg fun i _ => (hx i).1) hmpos.le
  · rw [div_le_one hmpos]
    calc ∑ i ∈ S, x i ≤ ∑ _i ∈ S, (1 : ℝ) := sum_le_sum fun i _ => (hx i).2
      _ = m := by rw [sum_const, hS, nsmul_eq_mul, mul_one]

-- An integral of a function of one run is an integral against the law of a run.
private theorem integral_coord {g : ℝ → ℝ} (hg : Measurable g) (i : Fin n) :
    ∫ x, g (x i) ∂(Measure.pi fun _ : Fin n => μ) = ∫ y, g y ∂μ :=
  integral_comp_eval hg.aestronglyMeasurable

-- The weight of the event that the runs in `T`, and only they, are selected when each run `y`
-- is selected with probability `θ y`.
private def selectWeight (θ : ℝ → ℝ) (T : Finset (Fin n)) (x : Fin n → ℝ) : ℝ :=
  ∏ i, if i ∈ T then θ (x i) else 1 - θ (x i)

-- The selection weights are nonnegative.
private theorem selectWeight_nonneg {θ : ℝ → ℝ} (hθ : ∀ y, θ y ∈ Set.Icc 0 1)
    (T : Finset (Fin n)) (x : Fin n → ℝ) : 0 ≤ selectWeight θ T x :=
  prod_nonneg fun i _ => by
    split_ifs
    · exact (hθ _).1
    · linarith [(hθ (x i)).2]

-- The selection weights are at most one.
private theorem selectWeight_le_one {θ : ℝ → ℝ} (hθ : ∀ y, θ y ∈ Set.Icc 0 1)
    (T : Finset (Fin n)) (x : Fin n → ℝ) : selectWeight θ T x ≤ 1 :=
  prod_le_one₀ (fun i _ => by
    split_ifs
    · exact (hθ _).1
    · linarith [(hθ (x i)).2]) fun i _ => by
    split_ifs
    · exact (hθ _).2
    · linarith [(hθ (x i)).1]

-- The selection weights add up to one.
private theorem sum_selectWeight (θ : ℝ → ℝ) (x : Fin n → ℝ) :
    ∑ T ∈ (univ : Finset (Fin n)).powerset, selectWeight θ T x = 1 := by
  have h := Finset.prod_add (fun i => θ (x i)) (fun i => 1 - θ (x i)) (univ : Finset (Fin n))
  simp only [add_sub_cancel, prod_const_one] at h
  rw [h]
  refine sum_congr rfl fun T _ => ?_
  rw [selectWeight, ← prod_mul_prod_compl T, ← Finset.compl_eq_univ_sdiff]
  congr 1
  · exact prod_congr rfl fun i hi => by simp [hi]
  · exact prod_congr rfl fun i hi => by simp [mem_compl.1 hi]

-- The selection weights are measurable.
private theorem measurable_selectWeight {θ : ℝ → ℝ} (hθm : Measurable θ) (T : Finset (Fin n)) :
    Measurable (selectWeight θ T) := by
  unfold selectWeight
  refine Finset.measurable_prod _ fun i _ => ?_
  split_ifs
  · exact hθm.comp (measurable_pi_apply i)
  · exact measurable_const.sub (hθm.comp (measurable_pi_apply i))

-- The mean of a selection weight.
private theorem integral_selectWeight {θ : ℝ → ℝ} (hθm : Measurable θ)
    (hθ : ∀ y, θ y ∈ Set.Icc 0 1) {α : ℝ} (hθα : ∫ y, θ y ∂μ = α) (T : Finset (Fin n)) :
    ∫ x, selectWeight θ T x ∂(Measure.pi fun _ : Fin n => μ) =
      α ^ T.card * (1 - α) ^ (n - T.card) := by
  have hθi : Integrable θ μ := Integrable.of_bound hθm.aestronglyMeasurable 1
    (ae_of_all _ fun y => by rw [Real.norm_eq_abs, abs_of_nonneg (hθ y).1]; exact (hθ y).2)
  unfold selectWeight
  rw [integral_fintype_prod_eq_prod (f := fun i y => if i ∈ T then θ y else 1 - θ y)]
  have h : ∀ i, ∫ y, (if i ∈ T then θ y else 1 - θ y) ∂μ = if i ∈ T then α else 1 - α :=
    fun i => by
      split_ifs
      · exact hθα
      · rw [integral_sub (integrable_const _) hθi, hθα]
        simp
  simp only [h]
  rw [← prod_mul_prod_compl T]
  have e1 : ∏ i ∈ T, (if i ∈ T then α else 1 - α) = ∏ _i ∈ T, α :=
    prod_congr rfl fun i hi => by simp [hi]
  have e2 : ∏ i ∈ Tᶜ, (if i ∈ T then α else 1 - α) = ∏ _i ∈ Tᶜ, (1 - α) :=
    prod_congr rfl fun i hi => by simp [mem_compl.1 hi]
  rw [e1, e2, prod_const, prod_const, card_compl, Fintype.card_fin]

-- A run selected in `T` has, against the selection weight, the mean `∫ θ y y / ∫ θ`.
private theorem integral_selectWeight_mul {θ : ℝ → ℝ} {α : ℝ} (hθα : ∫ y, θ y ∂μ = α)
    {T : Finset (Fin n)} {j : Fin n} (hj : j ∈ T) :
    α * ∫ x, selectWeight θ T x * x j ∂(Measure.pi fun _ : Fin n => μ) =
      (∫ y, θ y * y ∂μ) * ∫ x, selectWeight θ T x ∂(Measure.pi fun _ : Fin n => μ) := by
  set g : Fin n → ℝ → ℝ := fun i y => if i ∈ T then θ y else 1 - θ y
  set h : Fin n → ℝ → ℝ := fun i y => if i = j then θ y * y else g i y
  have hprod : ∀ x : Fin n → ℝ, selectWeight θ T x * x j = ∏ i, h i (x i) := fun x => by
    unfold selectWeight
    rw [← mul_prod_erase univ (fun i => h i (x i)) (mem_univ j),
      ← mul_prod_erase univ (fun i => if i ∈ T then θ (x i) else 1 - θ (x i)) (mem_univ j)]
    have : ∏ i ∈ univ.erase j, h i (x i) =
        ∏ i ∈ univ.erase j, (if i ∈ T then θ (x i) else 1 - θ (x i)) :=
      prod_congr rfl fun i hi => by simp [h, g, ne_of_mem_erase hi]
    rw [this]
    simp only [h, ite_true, hj]
    ring
  have hw : ∀ x : Fin n → ℝ, selectWeight θ T x = ∏ i, g i (x i) := fun x => rfl
  simp_rw [hprod, hw]
  rw [integral_fintype_prod_eq_prod (f := h), integral_fintype_prod_eq_prod (f := g),
    ← mul_prod_erase univ _ (mem_univ j), ← mul_prod_erase univ _ (mem_univ j)]
  have : ∏ i ∈ univ.erase j, ∫ y, h i y ∂μ = ∏ i ∈ univ.erase j, ∫ y, g i y ∂μ :=
    prod_congr rfl fun i hi => by simp [h, ne_of_mem_erase hi]
  rw [this]
  simp only [h, g, ite_true, hj, hθα]
  ring

-- A sum over the sets of runs of a function of their number.
private theorem sum_powerset_card_weight (α : ℝ) (G : ℕ → ℝ) :
    ∑ T ∈ (univ : Finset (Fin n)).powerset, α ^ T.card * (1 - α) ^ (n - T.card) * G T.card =
      ∑ k ∈ range (n + 1), (n.choose k : ℝ) * α ^ k * (1 - α) ^ (n - k) * G k := by
  rw [sum_powerset_apply_card (fun k => α ^ k * (1 - α) ^ (n - k) * G k), card_univ,
    Fintype.card_fin]
  exact sum_congr rfl fun k _ => by rw [nsmul_eq_mul]; ring

-- On the cube, the mean of the `m` smallest is at most the mean over a set `T` of runs, completed
-- by values at most one when `T` has fewer than `m` runs.
private theorem worstMean_le_set {m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) {x : Fin n → ℝ}
    (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) (T : Finset (Fin n)) :
    worstMean m x ≤ (∑ i ∈ T, x i) / max (T.card : ℝ) m + max (1 - (T.card : ℝ) / m) 0 := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hlow := (worstMean_spec hm hmn x).2.1.2
  have hsplit : ∀ a b : Fin n → ℝ, ∑ i, (if i ∈ T then a i else b i) =
      ∑ i ∈ T, a i + ∑ i ∈ Tᶜ, b i := fun a b => by
    rw [← sum_add_sum_compl T]
    congr 1
    · exact sum_congr rfl fun i hi => by simp [hi]
    · exact sum_congr rfl fun i hi => by simp [mem_compl.1 hi]
  have hTn : (T.card : ℝ) ≤ n := by exact_mod_cast (card_le_univ T).trans (Fintype.card_fin n).le
  have hcompl : ((Tᶜ).card : ℝ) = n - T.card := by
    rw [card_compl, Fintype.card_fin, Nat.cast_sub (by exact_mod_cast hTn)]
  rcases le_or_gt (m : ℝ) T.card with h | h
  · have hT : (0 : ℝ) < T.card := hmpos.trans_le h
    rw [max_eq_left h, max_eq_right (by rw [sub_nonpos, le_div_iff₀ hmpos]; linarith), add_zero]
    refine hlow ⟨fun i => if i ∈ T then 1 / (T.card : ℝ) else 0, fun i => ?_, ?_, ?_⟩
    · dsimp only
      split_ifs
      · exact ⟨by positivity, one_div_le_one_div_of_le hmpos h⟩
      · exact ⟨le_rfl, by positivity⟩
    · rw [hsplit (fun _ => 1 / (T.card : ℝ)) (fun _ => 0), sum_const, sum_const_zero, add_zero,
        nsmul_eq_mul]
      field_simp
    · simp only [ite_mul, zero_mul]
      rw [hsplit (fun i => 1 / (T.card : ℝ) * x i) (fun _ => 0), sum_const_zero, add_zero,
        ← mul_sum]
      ring
  · have hnT : (0 : ℝ) < n - T.card := by
      have : (m : ℝ) ≤ n := by exact_mod_cast hmn
      linarith
    set lam := ((m : ℝ) - T.card) / (n - T.card) with hlam
    have hlam0 : 0 ≤ lam := div_nonneg (by linarith) hnT.le
    have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
    have hlam1 : lam ≤ 1 := (div_le_one hnT).2 (by linarith)
    rw [max_eq_right h.le, max_eq_left (by rw [sub_nonneg, div_le_one hmpos]; exact h.le)]
    have hw := hlow ⟨fun i => if i ∈ T then 1 / (m : ℝ) else lam / m, fun i => ?_, ?_, rfl⟩
    · refine hw.trans ?_
      simp only [ite_mul]
      rw [hsplit (fun i => 1 / (m : ℝ) * x i) (fun i => lam / m * x i), ← mul_sum, ← mul_sum]
      have hout : ∑ i ∈ Tᶜ, x i ≤ (Tᶜ).card := by
        calc ∑ i ∈ Tᶜ, x i ≤ ∑ _i ∈ Tᶜ, (1 : ℝ) := sum_le_sum fun i _ => (hx i).2
          _ = (Tᶜ).card := by rw [sum_const, nsmul_eq_mul, mul_one]
      have hmul : lam / m * ∑ i ∈ Tᶜ, x i ≤ lam / m * (Tᶜ).card :=
        mul_le_mul_of_nonneg_left hout (by positivity)
      rw [hcompl] at hmul
      have hval : lam / m * ((n : ℝ) - T.card) = ((m : ℝ) - T.card) / m := by
        rw [hlam]
        field_simp
      rw [hval] at hmul
      have : 1 / (m : ℝ) * ∑ i ∈ T, x i = (∑ i ∈ T, x i) / m := by ring
      rw [this, show (1 : ℝ) - T.card / m = ((m : ℝ) - T.card) / m by field_simp]
      linarith
    · dsimp only
      split_ifs
      · exact ⟨by positivity, le_rfl⟩
      · exact ⟨by positivity, div_le_div_of_nonneg_right hlam1 hmpos.le⟩
    · rw [hsplit (fun _ => 1 / (m : ℝ)) (fun _ => lam / m), sum_const, sum_const, nsmul_eq_mul,
        nsmul_eq_mul, hcompl, hlam]
      field_simp
      ring

-- On the cube, the mean of the `m` smallest is at most the mixture of the bounds of
-- `worstMean_le_set` with the selection weights.
private theorem worstMean_le_mixture {m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) {x : Fin n → ℝ}
    (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) {θ : ℝ → ℝ} (hθ : ∀ y, θ y ∈ Set.Icc 0 1) :
    worstMean m x ≤ ∑ T ∈ (univ : Finset (Fin n)).powerset, selectWeight θ T x *
      ((∑ i ∈ T, x i) / max (T.card : ℝ) m + max (1 - (T.card : ℝ) / m) 0) := by
  calc worstMean m x = ∑ T ∈ (univ : Finset (Fin n)).powerset, selectWeight θ T x *
        worstMean m x := by rw [← sum_mul, sum_selectWeight, one_mul]
    _ ≤ _ := sum_le_sum fun T _ =>
        mul_le_mul_of_nonneg_left (worstMean_le_set hm hmn hx T) (selectWeight_nonneg hθ T x)

-- The bound `v · |T| / max(|T|, m) + (1 - |T| / m)₊` is `v + (1 - v) (1 - |T| / m)₊`.
private theorem mixture_coeff {m : ℕ} (hm : 1 ≤ m) (v : ℝ) (k : ℕ) :
    v * (k / max (k : ℝ) m) + max (1 - (k : ℝ) / m) 0 = v + (1 - v) * max (1 - (k : ℝ) / m) 0 := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  rcases le_or_gt (m : ℝ) k with h | h
  · have hk : (0 : ℝ) < k := hmpos.trans_le h
    rw [max_eq_left h, max_eq_right (by rw [sub_nonpos, le_div_iff₀ hmpos]; linarith),
      div_self hk.ne']
    ring
  · rw [max_eq_right h.le, max_eq_left (by rw [sub_nonneg, div_le_one hmpos]; exact h.le)]
    ring

-- The upper bound for every weight with values in `[0, 1]` and integral `m / n`.
private theorem integral_worstMean_le_weight (hμ : μ (Set.Icc 0 1) = 1) {m : ℕ} (hm : 1 ≤ m)
    (hmn : m ≤ n) {θ : ℝ → ℝ} (hθm : Measurable θ) (hθ : ∀ y, θ y ∈ Set.Icc 0 1)
    (hθα : ∫ y, θ y ∂μ = m / n) :
    ∫ x, worstMean m x ∂(Measure.pi fun _ : Fin n => μ) ≤
      (∫ y, θ y * y ∂μ) / (m / n) + (1 - (∫ y, θ y * y ∂μ) / (m / n)) * unfilledShare n m := by
  set P := Measure.pi fun _ : Fin n => μ
  set α : ℝ := m / n with hαdef
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hα : 0 < α := by positivity
  set v := (∫ y, θ y * y ∂μ) / α with hvdef
  set A : Finset (Fin n) → (Fin n → ℝ) → ℝ := fun T x =>
    (∑ i ∈ T, x i) / max (T.card : ℝ) m + max (1 - (T.card : ℝ) / m) 0
  have hA : ∀ T, Measurable (A T) := fun T =>
    ((Finset.measurable_sum _ fun i _ => measurable_pi_apply i).div_const _).add measurable_const
  have hint_w : ∀ T, Integrable (selectWeight θ T) P := fun T =>
    integrable_of_cube_bound hμ (measurable_selectWeight hθm T) 1 fun x _ => by
      rw [abs_of_nonneg (selectWeight_nonneg hθ T x)]
      exact selectWeight_le_one hθ T x
  have hint_wx : ∀ T j, Integrable (fun x => selectWeight θ T x * x j) P := fun T j =>
    integrable_of_cube_bound hμ ((measurable_selectWeight hθm T).mul (measurable_pi_apply j)) 1
      fun x hx => by
        rw [abs_mul, abs_of_nonneg (selectWeight_nonneg hθ T x), abs_of_nonneg (hx j).1]
        nlinarith [selectWeight_nonneg hθ T x, selectWeight_le_one hθ T x, (hx j).1, (hx j).2]
  have hint_wA : ∀ T, Integrable (fun x => selectWeight θ T x * A T x) P := fun T => by
    have : (fun x => selectWeight θ T x * A T x) = fun x =>
        (∑ j ∈ T, selectWeight θ T x * x j) / max (T.card : ℝ) m +
          selectWeight θ T x * max (1 - (T.card : ℝ) / m) 0 := by
      funext x
      simp only [A, mul_add, mul_sum, sum_div, mul_div_assoc']
    rw [this]
    exact ((integrable_finsetSum _ fun j _ => hint_wx T j).div_const _).add
      ((hint_w T).mul_const _)
  have hint_c : Integrable (worstMean m) P :=
    integrable_of_cube_bound hμ (measurable_worstMean m) 1 fun x hx => by
      have h := worstMean_mem_Icc hm hmn hx
      rw [abs_of_nonneg h.1]
      exact h.2
  have hmono : ∫ x, worstMean m x ∂P ≤
      ∫ x, ∑ T ∈ (univ : Finset (Fin n)).powerset, selectWeight θ T x * A T x ∂P :=
    integral_mono_ae hint_c (integrable_finsetSum _ fun T _ => hint_wA T)
      ((ae_mem_cube hμ).mono fun x hx => worstMean_le_mixture hm hmn hx hθ)
  have hterm : ∀ T : Finset (Fin n), ∫ x, selectWeight θ T x * A T x ∂P =
      α ^ T.card * (1 - α) ^ (n - T.card) * (v + (1 - v) * max (1 - (T.card : ℝ) / m) 0) := by
    intro T
    have hsplit : (fun x => selectWeight θ T x * A T x) = fun x =>
        (∑ j ∈ T, selectWeight θ T x * x j) / max (T.card : ℝ) m +
          selectWeight θ T x * max (1 - (T.card : ℝ) / m) 0 := by
      funext x
      simp only [A, mul_add, mul_sum, sum_div, mul_div_assoc']
    rw [hsplit, integral_add ((integrable_finsetSum _ fun j _ => hint_wx T j).div_const _)
      ((hint_w T).mul_const _), integral_div, integral_finsetSum _ fun j _ => hint_wx T j,
      integral_mul_const, integral_selectWeight hθm hθ hθα T]
    have hj : ∀ j ∈ T, ∫ x, selectWeight θ T x * x j ∂P =
        v * (α ^ T.card * (1 - α) ^ (n - T.card)) := fun j hj => by
      have h := integral_selectWeight_mul (μ := μ) hθα hj
      rw [integral_selectWeight hθm hθ hθα T] at h
      rw [hvdef]
      field_simp
      linarith
    rw [sum_congr rfl hj, sum_const, nsmul_eq_mul, ← mixture_coeff hm v T.card]
    ring
  rw [integral_finsetSum _ fun T _ => hint_wA T, sum_congr rfl fun T _ => hterm T,
    sum_powerset_card_weight α (fun k => v + (1 - v) * max (1 - (k : ℝ) / m) 0)] at hmono
  have hsum : ∑ k ∈ range (n + 1), (n.choose k : ℝ) * α ^ k * (1 - α) ^ (n - k) *
      (v + (1 - v) * max (1 - (k : ℝ) / m) 0) = v + (1 - v) * unfilledShare n m := by
    have h0 := (binomial_moments n α).1
    simp only [mul_add, sum_add_distrib, ← sum_mul, h0, one_mul]
    rw [unfilledShare, mul_sum]
    congr 1
    exact sum_congr rfl fun k _ => by rw [hαdef]; ring
  rw [hsum] at hmono
  exact hmono

-- The lower bound: the mean of the `m` smallest has mean at least the variational objective.
private theorem objective_le_integral_worstMean (hμ : μ (Set.Icc 0 1) = 1) {m : ℕ}
    (hm : 1 ≤ m) (hmn : m ≤ n) (t : ℝ) :
    t - (∫ y, max (t - y) 0 ∂μ) / (m / n) ≤
      ∫ x, worstMean m x ∂(Measure.pi fun _ : Fin n => μ) := by
  set P := Measure.pi fun _ : Fin n => μ
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hint_c : Integrable (worstMean m) P :=
    integrable_of_cube_bound hμ (measurable_worstMean m) 1 fun x hx => by
      have h := worstMean_mem_Icc hm hmn hx
      rw [abs_of_nonneg h.1]
      exact h.2
  have hg : Measurable fun y : ℝ => max (t - y) 0 := by fun_prop
  have hint_i : ∀ i : Fin n, Integrable (fun x : Fin n → ℝ => max (t - x i) 0) P := fun i =>
    integrable_of_cube_bound hμ (hg.comp (measurable_pi_apply i)) (|t| + 1) fun x hx => by
      rw [abs_of_nonneg (le_max_right _ _)]
      refine max_le ?_ (by positivity)
      linarith [le_abs_self t, (hx i).1]
  have hint_o : Integrable (fun x : Fin n → ℝ => t - (∑ i, max (t - x i) 0) / m) P :=
    (integrable_const t).sub ((integrable_finsetSum _ fun i _ => hint_i i).div_const _)
  have hle := integral_mono hint_o hint_c fun x =>
    (worstMean_spec hm hmn x).1.2 ⟨t, rfl⟩
  rw [integral_sub (integrable_const t) ((integrable_finsetSum _ fun i _ => hint_i i).div_const _),
    integral_const, integral_div, integral_finsetSum _ fun i _ => hint_i i] at hle
  simp only [probReal_univ, smul_eq_mul, one_mul] at hle
  rw [sum_congr rfl fun i _ => integral_coord (μ := μ) hg i, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hle
  have : (n : ℝ) * (∫ y, max (t - y) 0 ∂μ) / m = (∫ y, max (t - y) 0 ∂μ) / (m / n) := by
    field_simp
  rw [this] at hle
  exact hle

end Product

/-- **For $n$ independent runs with a common law $\mu$ on $[0, 1]$ and $1 \le m \le n$, with
$\alpha = m/n$ and $c$ the mean of the worst share $\alpha$ of $\mu$, the mean $\hat c$ of the $m$
smallest runs has expectation at least $c$ and at most $c + (1 - c) \, E(1 - N/m)_+$, where $N$ is
binomial with $n$ trials and success probability $\alpha$, and $E(1 - N/m)_+ \le
\frac{1}{2} \sqrt{(1 - \alpha)/m}$.**

The runs are the coordinates of $x \in \mathbb{R}^n$ under the product law $\mu^{\otimes n}$. Then:

1. $c \le E \hat c$;
2. $E \hat c \le c + (1 - c) \, u$ with
   $u = \sum_{k \le n} \binom{n}{k} \alpha^k (1 - \alpha)^{n - k} (1 - k/m)_+$, the mean of
   $(1 - N/m)_+$;
3. $u \le \frac{1}{2} \sqrt{(1 - \alpha)/m}$;
4. $E \hat c \le c + (1 - c) \cdot \frac{1}{2} \sqrt{(1 - \alpha)/m}$.

For $m = n$, $u = 0$ and $E \hat c = c$, the mean of $\mu$.

Source: derived here. -/
theorem integral_worstMean_bounds {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Set.Icc 0 1) = 1) {m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    worstShareMean μ (m / n) ≤ ∫ x, worstMean m x ∂(Measure.pi fun _ : Fin n => μ) ∧
    ∫ x, worstMean m x ∂(Measure.pi fun _ : Fin n => μ) ≤
      worstShareMean μ (m / n) + (1 - worstShareMean μ (m / n)) * unfilledShare n m ∧
    unfilledShare n m ≤ Real.sqrt ((1 - m / n) / m) / 2 ∧
    ∫ x, worstMean m x ∂(Measure.pi fun _ : Fin n => μ) ≤
      worstShareMean μ (m / n) +
        (1 - worstShareMean μ (m / n)) * (Real.sqrt ((1 - m / n) / m) / 2) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hα : (0 : ℝ) < m / n := by positivity
  have hα1 : (m : ℝ) / n ≤ 1 := by rw [div_le_one hn]; exact_mod_cast hmn
  obtain ⟨hG, hL, hc01, -⟩ := worstShareMean_spec hμ hα hα1
  obtain ⟨t, ht⟩ := hG.1
  obtain ⟨θ, hθm, hθ, hθα, hv⟩ := hL.1
  have hlow : worstShareMean μ (m / n) ≤ ∫ x, worstMean m x ∂(Measure.pi fun _ : Fin n => μ) := by
    rw [← ht]
    exact objective_le_integral_worstMean hμ hm hmn t
  have hup := integral_worstMean_le_weight hμ hm hmn hθm hθ hθα
  rw [hv] at hup
  have hb := unfilledShare_le (n := n) hm hmn
  refine ⟨hlow, hup, hb, hup.trans ?_⟩
  gcongr
  linarith [hc01.2]

-- The weight that selects the runs with value `0`.
private noncomputable def zeroWeight (y : ℝ) : ℝ := if y = 0 then 1 else 0

-- On samples with values in `{0, 1}`, the selection weights of the indicator of `0` select the
-- set of the zero runs.
private theorem sum_selectWeight_zero {m : ℕ} (x : Fin n → ℝ) :
    ∑ T ∈ (univ : Finset (Fin n)).powerset,
      selectWeight zeroWeight T x * max (1 - (T.card : ℝ) / m) 0 =
      max (1 - ((univ.filter fun i => x i = 0).card : ℝ) / m) 0 := by
  set Z := univ.filter fun i => x i = 0
  have hθ : ∀ i, zeroWeight (x i) = if x i = 0 then 1 else 0 := fun i => rfl
  have hw : ∀ T, selectWeight zeroWeight T x = if T = Z then 1 else 0 := fun T => by
    unfold selectWeight
    simp only [hθ]
    split_ifs with hT
    · refine prod_eq_one fun i _ => ?_
      by_cases h : x i = 0
      · have : i ∈ T := by rw [hT]; simp [Z, h]
        simp [this, h]
      · have : i ∉ T := by rw [hT]; simp [Z, h]
        simp [this, h]
    · obtain ⟨i, hi⟩ : ∃ i, ¬ (i ∈ T ↔ i ∈ Z) := by
        by_contra hcon
        push Not at hcon
        exact hT (Finset.ext hcon)
      refine prod_eq_zero (mem_univ i) ?_
      have hZ : i ∈ Z ↔ x i = 0 := by simp [Z]
      rw [hZ] at hi
      by_cases h : x i = 0
      · have : i ∉ T := fun h' => hi ⟨fun _ => h, fun _ => h'⟩
        simp [this, h]
      · have : i ∈ T := by
          by_contra h'
          exact hi ⟨fun h'' => absurd h'' h', fun h'' => absurd h'' h⟩
        simp [this, h]
  simp only [hw, ite_mul, one_mul, zero_mul]
  rw [sum_ite_eq' _ Z]
  simp

/-- **For $1 \le m \le n$ and $\alpha = m/n$, the law with mass $\alpha$ at $0$ and $1 - \alpha$ at
$1$ has worst-share mean $c = 0$, and the mean of the $m$ smallest of $n$ independent runs with this
law has expectation exactly $E(1 - N/m)_+$, with $N$ binomial with $n$ trials and success
probability $\alpha$: the upper bound on the expected mean of the $m$ smallest runs is attained.**

A run with value $0$ is a complete failure. Then:

1. the law is a probability law with all its mass in $[0, 1]$;
2. its worst-share mean at $\alpha$ is $0$;
3. $E \hat c = \sum_{k \le n} \binom{n}{k} \alpha^k (1 - \alpha)^{n - k} (1 - k/m)_+$.

Source: derived here. -/
theorem worstMean_two_point {m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    let μ : Measure ℝ := ENNReal.ofReal (m / n) • Measure.dirac 0 +
      ENNReal.ofReal (1 - m / n) • Measure.dirac 1
    IsProbabilityMeasure μ ∧ μ (Set.Icc 0 1) = 1 ∧ worstShareMean μ (m / n) = 0 ∧
    ∫ x, worstMean m x ∂(Measure.pi fun _ : Fin n => μ) = unfilledShare n m := by
  intro μ
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hα : (0 : ℝ) < m / n := by positivity
  have hα1 : (m : ℝ) / n ≤ 1 := by rw [div_le_one hn]; exact_mod_cast hmn
  have hsum : ENNReal.ofReal (m / n) + ENNReal.ofReal (1 - m / n) = 1 := by
    rw [← ENNReal.ofReal_add hα.le (by linarith), add_sub_cancel, ENNReal.ofReal_one]
  have hprob : IsProbabilityMeasure μ := ⟨by simp [μ, hsum]⟩
  have hIcc : μ (Set.Icc 0 1) = 1 := by
    simp [μ, Measure.dirac_apply_of_mem (show (0 : ℝ) ∈ Set.Icc 0 1 by simp),
      Measure.dirac_apply_of_mem (show (1 : ℝ) ∈ Set.Icc 0 1 by simp), hsum]
  have hint : ∀ g : ℝ → ℝ, Measurable g → ∫ y, g y ∂μ = m / n * g 0 + (1 - m / n) * g 1 := by
    intro g hg
    have hi : ∀ a : ℝ, Integrable g (Measure.dirac a) := fun a =>
      Integrable.of_bound hg.aestronglyMeasurable |g a|
        ((ae_dirac_iff (measurableSet_le (by fun_prop) measurable_const)).2 le_rfl)
    rw [integral_add_measure ((hi 0).smul_measure ENNReal.ofReal_ne_top)
      ((hi 1).smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac, ENNReal.toReal_ofReal hα.le,
      ENNReal.toReal_ofReal (by linarith), smul_eq_mul, smul_eq_mul]
  have hθm : Measurable zeroWeight :=
    Measurable.ite (measurableSet_singleton 0) measurable_const measurable_const
  have hθ : ∀ y, zeroWeight y ∈ Set.Icc (0 : ℝ) 1 := fun y => by
    by_cases h : y = 0 <;> simp [zeroWeight, h]
  have hθα : ∫ y, zeroWeight y ∂μ = m / n := by
    rw [hint _ hθm]
    simp [zeroWeight]
  have hθy : ∫ y, zeroWeight y * y ∂μ = 0 := by
    rw [hint (fun y => zeroWeight y * y) (hθm.mul measurable_id)]
    simp [zeroWeight]
  obtain ⟨hG, hL, -, -⟩ := worstShareMean_spec hIcc hα hα1
  have hc : worstShareMean μ (m / n) = 0 := by
    refine le_antisymm ?_ ?_
    · have := hL.2 ⟨_, hθm, hθ, hθα, rfl⟩
      rwa [hθy, zero_div] at this
    · have h0 : (0 : ℝ) - (∫ y, max (0 - y) 0 ∂μ) / (m / n) ≤ worstShareMean μ (m / n) :=
        hG.2 ⟨0, rfl⟩
      have : ∫ y, max (0 - y) 0 ∂μ = 0 := by
        rw [hint (fun y => max (0 - y) 0) (by fun_prop)]
        simp
      rw [this, zero_div, sub_zero] at h0
      exact h0
  refine ⟨hprob, hIcc, hc, le_antisymm ?_ ?_⟩
  · have := (integral_worstMean_bounds hIcc hm hmn).2.1
    rwa [hc, zero_add, sub_zero, one_mul] at this
  · have hfin : ∀ᵐ x ∂(Measure.pi fun _ : Fin n => μ), ∀ i, x i ∈ ({0, 1} : Set ℝ) := by
      refine ae_forall_mem (MeasurableSet.insert (measurableSet_singleton 1) 0) ?_
      have h0 : (0 : ℝ) ∈ ({0, 1} : Set ℝ) := by simp
      have h1 : (1 : ℝ) ∈ ({0, 1} : Set ℝ) := by simp
      simp only [μ, add_apply, smul_apply, Measure.dirac_apply_of_mem h0,
        Measure.dirac_apply_of_mem h1, smul_eq_mul, mul_one, hsum]
    have hint_w : ∀ T, Integrable (selectWeight zeroWeight T)
        (Measure.pi fun _ : Fin n => μ) := fun T =>
      integrable_of_cube_bound hIcc (measurable_selectWeight hθm T) 1 fun x _ => by
        rw [abs_of_nonneg (selectWeight_nonneg hθ T x)]
        exact selectWeight_le_one hθ T x
    have hint_c : Integrable (worstMean m) (Measure.pi fun _ : Fin n => μ) :=
      integrable_of_cube_bound hIcc (measurable_worstMean m) 1 fun x hx => by
        have h := worstMean_mem_Icc hm hmn hx
        rw [abs_of_nonneg h.1]
        exact h.2
    have hle : ∫ x, ∑ T ∈ (univ : Finset (Fin n)).powerset,
        selectWeight zeroWeight T x * max (1 - (T.card : ℝ) / m) 0 ∂(Measure.pi fun _ : Fin n => μ)
        ≤ ∫ x, worstMean m x ∂(Measure.pi fun _ : Fin n => μ) := by
      refine integral_mono_ae (integrable_finsetSum _ fun T _ => (hint_w T).mul_const _) hint_c ?_
      filter_upwards [hfin] with x hx
      rw [sum_selectWeight_zero x]
      have hx' : ∀ i, x i = 0 ∨ x i = 1 := fun i => by
        rcases hx i with h | h
        · exact Or.inl h
        · exact Or.inr (Set.mem_singleton_iff.1 h)
      have hcube : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1 := fun i => by
        rcases hx' i with h | h <;> simp [h]
      refine max_le ?_ (worstMean_mem_Icc hm hmn hcube).1
      have h1 := (worstMean_spec hm hmn x).1.2 ⟨1, rfl⟩
      have hmax : ∀ i, max (1 - x i) 0 = if x i = 0 then 1 else 0 := fun i => by
        rcases hx' i with h | h <;> simp [h]
      simp only [hmax, sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul,
        mul_one] at h1
      convert h1 using 3
    rw [integral_finsetSum _ fun T _ => (hint_w T).mul_const _] at hle
    simp only [integral_mul_const] at hle
    rw [sum_congr rfl fun T _ => by rw [integral_selectWeight hθm hθ hθα T],
      sum_powerset_card_weight (m / n) (fun k => max (1 - (k : ℝ) / m) 0)] at hle
    unfold unfilledShare
    exact hle

/-- **For $n$ independent runs with a common law $\mu$ on $[0, 1]$ and $1 \le m \le n$, the mean
$\hat c$ of the $m$ smallest runs has variance at most $n/(4 m^2)$, each tail of $\hat c$ around its
expectation at $s \ge 0$ has probability at most $\exp(-2 m^2 s^2 / n)$, and
$E (\hat c - c)^2 \le n/(4 m^2) + (1 - \alpha)/(4 m)$ with $\alpha = m/n$ and $c$ the mean of the
worst share $\alpha$ of $\mu$.**

The runs are the coordinates under the product law $\mu^{\otimes n}$. Then:

1. $\operatorname{Var} \hat c \le n/(4 m^2)$;
2. $\Pr(\hat c - E \hat c \ge s) \le \exp(-2 m^2 s^2 / n)$ for every $s \ge 0$;
3. $\Pr(E \hat c - \hat c \ge s) \le \exp(-2 m^2 s^2 / n)$ for every $s \ge 0$;
4. $E (\hat c - c)^2 \le n/(4 m^2) + (1 - \alpha)/(4 m)$.

Source: derived here, except for the following. Items 2 and 3 are McDiarmid's inequality, applied
with the bounded differences $1/m$ of $\hat c$: C. McDiarmid, *On the method of bounded
differences*, Surveys in Combinatorics 1989, London Mathematical Society Lecture Note Series 141,
Cambridge University Press, 1989, 148–188 (not read; unverified); M. J. Wainwright,
*High-Dimensional Statistics: A Non-Asymptotic Viewpoint*, Cambridge University Press, 2019, §2.2
(the bounded differences inequality) (not read; unverified). For $m = n$, where $\hat c$ is the mean
of the runs, they also follow from Hoeffding's inequality for averages: for the upper tail, F. Bach,
*Learning Theory from First Principles*, MIT Press (2024), Section 1.2.1, Proposition 1.2 (stated
for $Z_i \in [0, 1]$) and the first bullet after Corollary 1.1 (the range $[a, b]$) (not read;
unverified); W. Hoeffding, J. Amer. Statist. Assoc. 58 (1963), Theorem 2 (not read; unverified); for
the lower tail, W. Hoeffding, J. Amer. Statist. Assoc. 58 (1963), Theorem 2, applied to $-Z_i$ (not
read; unverified); F. Bach, *Learning Theory from First Principles*, MIT Press (2024), Section
1.2.1, proof of Corollary 1.1 (not read; unverified). Item 1 applies the sub-Gaussian form of
McDiarmid's inequality and the bound of the second moment by a sub-Gaussian variance proxy. For laws
with finitely many values item 1 also follows from the Efron–Stein inequality, since with the other
runs fixed $\hat c$ stays in an interval of length $1/m$, so that its variance in one run is at most
$1/(4 m^2)$ (not formalized): B. Efron and C. Stein, "The Jackknife Estimate of Variance", Annals of
Statistics 9 (1981), DOI 10.1214/aos/1176345462 (not read; unverified). Item 4 uses the
decomposition of a mean squared error into variance and squared bias: G. Casella and R. L. Berger,
*Statistical Inference*, 2nd ed., Duxbury, 2002, equation (7.3.1) (not read; unverified). -/
theorem worstMean_concentration {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Set.Icc 0 1) = 1) {m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    variance (worstMean m) (Measure.pi fun _ : Fin n => μ) ≤ n / (4 * m ^ 2) ∧
    (∀ s, 0 ≤ s → (Measure.pi fun _ : Fin n => μ).real
      {x | s ≤ worstMean m x - ∫ z, worstMean m z ∂(Measure.pi fun _ : Fin n => μ)} ≤
        Real.exp (-2 * m ^ 2 * s ^ 2 / n)) ∧
    (∀ s, 0 ≤ s → (Measure.pi fun _ : Fin n => μ).real
      {x | s ≤ (∫ z, worstMean m z ∂(Measure.pi fun _ : Fin n => μ)) - worstMean m x} ≤
        Real.exp (-2 * m ^ 2 * s ^ 2 / n)) ∧
    ∫ x, (worstMean m x - worstShareMean μ (m / n)) ^ 2 ∂(Measure.pi fun _ : Fin n => μ) ≤
      n / (4 * m ^ 2) + (1 - m / n) / (4 * m) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  set clamp : ℝ → ℝ := fun y => max 0 (min y 1) with hclampdef
  have hclamp01 : ∀ y, clamp y ∈ Set.Icc (0 : ℝ) 1 := fun y =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  have hclampid : ∀ y ∈ Set.Icc (0 : ℝ) 1, clamp y = y := fun y hy => by
    simp [hclampdef, min_eq_left hy.2, max_eq_right hy.1]
  have hclampm : Measurable clamp := by fun_prop
  set f : (Fin n → ℝ) → ℝ := fun x => worstMean m (fun i => clamp (x i)) with hfdef
  have hfm : Measurable f := (measurable_worstMean m).comp
    (measurable_pi_iff.mpr fun i => hclampm.comp (measurable_pi_apply i))
  have hf01 : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1 := fun x => worstMean_mem_Icc hm hmn fun i => hclamp01 _
  have hfeq : f =ᵐ[Measure.pi fun _ : Fin n => μ] worstMean m :=
    (ae_mem_cube hμ).mono fun x hx => by
      simp only [hfdef]
      congr 1
      funext i
      exact hclampid _ (hx i)
  set c : Fin n → NNReal := fun _ => (m : NNReal)⁻¹ with hcdef
  have hc : ∀ i, (c i : ℝ) = 1 / m := fun i => by
    rw [hcdef, NNReal.coe_inv, NNReal.coe_natCast, one_div]
  have hbd : ∀ x i y, |f (Function.update x i y) - f x| ≤ c i := by
    intro x i y
    have hu : (fun j => clamp (Function.update x i y j)) =
        Function.update (fun j => clamp (x j)) i (clamp y) := by
      funext j
      simp only [Function.update_apply]
      split_ifs <;> rfl
    simp only [hfdef, hu]
    refine ((worstMean_spec hm hmn (fun j => clamp (x j))).2.2.2 i (clamp y)).trans ?_
    rw [hc i]
    have h1 := hclamp01 y
    have h2 := hclamp01 (x i)
    have : |clamp y - clamp (x i)| ≤ 1 := abs_sub_le_iff.2 ⟨by linarith [h1.2, h2.1],
      by linarith [h1.1, h2.2]⟩
    exact div_le_div_of_nonneg_right this hmpos.le
  have hsum : ∑ i, (c i : ℝ) ^ 2 = n / m ^ 2 := by
    simp only [hc, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hEeq : ∫ x, f x ∂(Measure.pi fun _ : Fin n => μ) =
      ∫ x, worstMean m x ∂(Measure.pi fun _ : Fin n => μ) := integral_congr_ae hfeq
  have hexp : ∀ s : ℝ, Real.exp (-2 * s ^ 2 / ∑ i, (c i : ℝ) ^ 2) =
      Real.exp (-2 * m ^ 2 * s ^ 2 / n) := fun s => by
    rw [hsum]
    congr 1
    field_simp
  have hupper : ∀ s, 0 ≤ s → (Measure.pi fun _ : Fin n => μ).real
      {x | s ≤ worstMean m x - ∫ z, worstMean m z ∂(Measure.pi fun _ : Fin n => μ)} ≤
        Real.exp (-2 * m ^ 2 * s ^ 2 / n) := by
    intro s hs
    have h := measureReal_sub_integral_ge_le_of_bounded_differences (μ := fun _ => μ) hfm hbd hs
    rw [hexp, hEeq] at h
    refine le_of_eq_of_le (measureReal_congr ?_) h
    refine Filter.eventuallyEqSet_iff.2 (hfeq.mono fun x hx => ?_)
    simp only [Set.mem_ofPred_eq, hx]
  have hlower : ∀ s, 0 ≤ s → (Measure.pi fun _ : Fin n => μ).real
      {x | s ≤ (∫ z, worstMean m z ∂(Measure.pi fun _ : Fin n => μ)) - worstMean m x} ≤
        Real.exp (-2 * m ^ 2 * s ^ 2 / n) := by
    intro s hs
    have h := measureReal_integral_sub_ge_le_of_bounded_differences (μ := fun _ => μ) hfm hbd hs
    rw [hexp, hEeq] at h
    refine le_of_eq_of_le (measureReal_congr ?_) h
    refine Filter.eventuallyEqSet_iff.2 (hfeq.mono fun x hx => ?_)
    simp only [Set.mem_ofPred_eq, hx]
  have hvar : variance (worstMean m) (Measure.pi fun _ : Fin n => μ) ≤ n / (4 * m ^ 2) := by
    have hsg := hasSubgaussianMGF_sub_integral_of_bounded_differences (μ := fun _ => μ) hfm hbd
    have h := (HasSubgaussianMGF.memLp_two_and_integral_sq_le_and_variance_le hsg).2.1
    rw [variance_eq_integral (measurable_worstMean m).aemeasurable]
    have hcongr : ∫ x, (worstMean m x - ∫ z, worstMean m z ∂(Measure.pi fun _ : Fin n => μ)) ^ 2
        ∂(Measure.pi fun _ : Fin n => μ) =
        ∫ x, (f x - ∫ y, f y ∂(Measure.pi fun _ : Fin n => μ)) ^ 2
        ∂(Measure.pi fun _ : Fin n => μ) := by
      rw [hEeq]
      exact integral_congr_ae (hfeq.mono fun x hx => by simp only [hx])
    rw [hcongr]
    refine h.trans (le_of_eq ?_)
    push_cast
    rw [← sum_div, hsum]
    field_simp
  refine ⟨hvar, hupper, hlower, ?_⟩
  set ν : ProbabilityMeasure (Fin n → ℝ) := ⟨Measure.pi fun _ : Fin n => μ, inferInstance⟩
  have hW : MemLp (worstMean m) 2 (ν : Measure (Fin n → ℝ)) :=
    MemLp.of_bound (measurable_worstMean m).aestronglyMeasurable 1 ((ae_mem_cube hμ).mono
      fun x hx => by
        have h := worstMean_mem_Icc hm hmn hx
        rw [Real.norm_eq_abs, abs_of_nonneg h.1]
        exact h.2)
  have hmse :=
    EstimationRisk.meanSquaredError_eq_variance_add_sq_bias (θ := worstShareMean μ (m / n)) hW
  rw [EstimationRisk.meanSquaredError_eq_integral, EstimationRisk.bias_eq_integral] at hmse
  change ∫ x, (worstMean m x - worstShareMean μ (m / n)) ^ 2 ∂(Measure.pi fun _ : Fin n => μ) =
    variance (worstMean m) (Measure.pi fun _ : Fin n => μ) +
      (∫ x, worstMean m x ∂(Measure.pi fun _ : Fin n => μ) - worstShareMean μ (m / n)) ^ 2
    at hmse
  rw [hmse]
  obtain ⟨hlow, -, -, hup⟩ := integral_worstMean_bounds hμ hm hmn
  have hα : (0 : ℝ) < m / n := by positivity
  have hα1 : (m : ℝ) / n ≤ 1 := by rw [div_le_one hn]; exact_mod_cast hmn
  have hc01 := (worstShareMean_spec hμ hα hα1).2.2.1
  have hsq : 0 ≤ Real.sqrt ((1 - m / n) / m) / 2 := by positivity
  have hb1 : ∫ x, worstMean m x ∂(Measure.pi fun _ : Fin n => μ) - worstShareMean μ (m / n) ≤
      Real.sqrt ((1 - m / n) / m) / 2 := by nlinarith [hc01.1, hc01.2]
  have hb0 : 0 ≤ ∫ x, worstMean m x ∂(Measure.pi fun _ : Fin n => μ) - worstShareMean μ (m / n) :=
    sub_nonneg.2 hlow
  have hroot : (Real.sqrt ((1 - m / n) / m) / 2) ^ 2 = (1 - m / n) / (4 * m) := by
    rw [div_pow, Real.sq_sqrt (div_nonneg (by linarith) hmpos.le)]
    ring
  have : (∫ x, worstMean m x ∂(Measure.pi fun _ : Fin n => μ) - worstShareMean μ (m / n)) ^ 2 ≤
      (1 - m / n) / (4 * m) := by
    rw [← hroot]
    exact pow_le_pow_left₀ hb0 hb1 2
  linarith

end Sample

end MathlibExt.Probability.Statistics.MeanOfWorstShare
