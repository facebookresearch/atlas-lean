/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import MathlibExt.Probability.HoeffdingBounded

/-!
# Estimating the cost per solved problem

Two ways of solving problems are compared by their mean cost, for instance in tokens, per solved
problem, estimated by the total cost over the number of solved problems. How reliable is this
estimate, in the sense of a guaranteed upper bound on the probability of a wrong answer, and which
mistake is easy to make? Attempt $i$ costs $C_i \in [0, M]$ and has the success $S_i \in [0, 1]$
($1$ for a solved problem, $0$ otherwise); the pairs $(C_i, S_i)$ are independent for different $i$,
while the cost and the success of one attempt may depend on each other; $\sum_i E[C_i] = nc$ and
$\sum_i E[S_i] = np$. For $p > 0$ the cost per success is $c/p$, and its estimate is
$R = \sum_i C_i / \sum_i S_i$, read as $+\infty$ when $\sum_i S_i = 0$.

* `ratio_le_iff_sum_sub_nonpos`: when $\sum_i S_i > 0$, $R \le \lambda$ exactly when
  $\sum_i (C_i - \lambda S_i) \le 0$, and $R < \lambda$ exactly when this sum is negative; when
  $\sum_i S_i = 0$ and the costs are nonnegative, the sum is at most $0$ only when every cost is
  $0$.
* `cost_per_success_deviation`: for independent pairs with $C_i \in [0, M]$, $S_i \in [0, 1]$ and
  for $\lambda \ge 0$,
  $P(\sum_i C_i \le \lambda \sum_i S_i) \le \exp(-2n(c - \lambda p)^2/(M + \lambda)^2)$ when
  $\lambda p \le c$, and
  $P(\sum_i C_i \ge \lambda \sum_i S_i) \le \exp(-2n(\lambda p - c)^2/(M + \lambda)^2)$ when
  $\lambda p \ge c$.
* `cost_per_success_order`: for two groups of such attempts on one probability space and
  $\lambda \ge 0$ with $c_1 \le \lambda p_1$ and $\lambda p_2 \le c_2$, the data give
  $\sum_i C^{(1)}_i < \lambda \sum_i S^{(1)}_i$ and $\lambda \sum_i S^{(2)}_i < \sum_i C^{(2)}_i$
  except with probability at most the sum of the two bounds.
* `success_cost_le_cost_per_success`: for an integrable $C \ge 0$ and $S \in [0, 1]$ with
  $E[S] > 0$, $E[CS]/E[S] \le E[C]/E[S]$, with equality exactly when $C(1 - S) = 0$ almost
  everywhere.

**Reading.** Count the cost of the failures: the mean cost of the solved problems alone is below the
cost per success unless failures cost nothing almost surely; with success probability $1/10$ at cost
$1$ and failure at cost $10$ it is $1$ against $91$ (a test). Comparing a ratio of totals with
$\lambda$ is comparing the mean of $C - \lambda S$ with $0$, so the guarantee for that mean applies.
Since $\lambda p - c = p(\lambda - c/p)$ for $p \ne 0$ (a test), the bound is
$\exp(-2np^2(\lambda - c/p)^2/(M + \lambda)^2)$. At a fixed relative distance
$\delta = \lambda p/c - 1 > 0$ of the threshold from the cost per success, with $c, p > 0$, the
exponent is $-2n\delta^2c^2p^2/(Mp + (1 + \delta)c)^2$, of order $np^2$ when $p$ is small, because
the range $M + \lambda$ grows like $1/p$ (not formalized). When $p_1, p_2 > 0$ and
$c_1/p_1 < c_2/p_2$, every $\lambda \ge 0$ strictly between the two ratios satisfies both conditions
(a test), and then both exponents are negative as soon as $M_1 + \lambda > 0$, $M_2 + \lambda > 0$
and $n_1, n_2 \ge 1$ (not formalized). On the event of the comparison the first group has a positive
total success, because its costs are nonnegative (a test), so that it reads $R_1 < \lambda < R_2$,
with $R_2 = +\infty$ when the second group has no success. These bounds are guarantees, upper bounds
on probabilities, not typical errors: with cost $1$ for every attempt, independent successes of
probability $1/100$, $n = 1000$ and $\lambda = 50$, the probability that
$\sum_i C_i \le 50 \sum_i S_i$ is that of at least $20$ successes, about $0.0033$, while the bound
is $\exp(-500/2601) \approx 0.83$ (not formalized). Nothing is claimed about normal approximations,
Fieller's confidence sets, attempts that depend on each other, or a number of attempts chosen in
view of the data.

## References

* W. Hoeffding, J. Amer. Statist. Assoc. 58 (1963), Theorem 2 (not read; unverified).
* F. Bach, *Learning Theory from First Principles*, MIT Press (2024), Section 1.2.1 (not read;
  unverified).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real

namespace MathlibExt.Probability.Statistics.CostPerSuccess

/-- **For real numbers $C_1, \dots, C_n$, $S_1, \dots, S_n$ and $\lambda$ with $\sum_i S_i > 0$, the
ratio $\sum_i C_i / \sum_i S_i$ is at most $\lambda$ exactly when $\sum_i (C_i - \lambda S_i) \le 0$
and below $\lambda$ exactly when this sum is negative; when $\sum_i S_i = 0$ and every $C_i \ge 0$,
the sum is at most $0$ exactly when every $C_i$ is $0$.** Let $n \ge 0$ and let $C_1, \dots, C_n$,
$S_1, \dots, S_n$ and $\lambda$ be real numbers. Then:

1. if $\sum_i S_i > 0$, then $\sum_i C_i / \sum_i S_i \le \lambda$ if and only if
   $\sum_i (C_i - \lambda S_i) \le 0$;
2. if $\sum_i S_i > 0$, then $\sum_i C_i / \sum_i S_i < \lambda$ if and only if
   $\sum_i (C_i - \lambda S_i) < 0$;
3. if $\sum_i S_i = 0$ and $C_i \ge 0$ for every $i$, then $\sum_i (C_i - \lambda S_i) \le 0$ if and
   only if $C_i = 0$ for every $i$.

Source: derived here. -/
theorem ratio_le_iff_sum_sub_nonpos {n : ℕ} (C S : Fin n → ℝ) (t : ℝ) :
    (0 < ∑ i, S i →
      ((∑ i, C i) / ∑ i, S i ≤ t ↔ ∑ i, (C i - t * S i) ≤ 0) ∧
      ((∑ i, C i) / ∑ i, S i < t ↔ ∑ i, (C i - t * S i) < 0)) ∧
    (∑ i, S i = 0 → (∀ i, 0 ≤ C i) → (∑ i, (C i - t * S i) ≤ 0 ↔ ∀ i, C i = 0)) := by
  have hsum : ∑ i, (C i - t * S i) = ∑ i, C i - t * ∑ i, S i := by
    rw [Finset.sum_sub_distrib, Finset.mul_sum]
  refine ⟨fun hS ↦ ⟨?_, ?_⟩, fun hS hC ↦ ?_⟩
  · rw [div_le_iff₀ hS, hsum, sub_nonpos]
  · rw [div_lt_iff₀ hS, hsum, sub_neg]
  · rw [hsum, hS, mul_zero, sub_zero]
    constructor
    · intro h i
      exact le_antisymm ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hC j).1
        (le_antisymm h (Finset.sum_nonneg fun j _ ↦ hC j)) i (Finset.mem_univ i) ▸ le_rfl) (hC i)
    · intro h
      simp [h]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

-- The variables `C i - t S i` of a group: independent, in `[-t, M]`, with mean sum
-- `n (c - t p)`.
private theorem combined_props {n : ℕ} {C S : Fin n → Ω → ℝ}
    (hind : iIndepFun (fun i ω ↦ (C i ω, S i ω)) μ)
    (hC : ∀ i, AEMeasurable (C i) μ) (hS : ∀ i, AEMeasurable (S i) μ) {M : ℝ}
    (hCb : ∀ i, ∀ᵐ ω ∂μ, C i ω ∈ Set.Icc 0 M) (hSb : ∀ i, ∀ᵐ ω ∂μ, S i ω ∈ Set.Icc 0 1)
    {c p : ℝ} (hc : ∑ i, μ[C i] = n * c) (hp : ∑ i, μ[S i] = n * p) {t : ℝ} (ht : 0 ≤ t) :
    iIndepFun (fun i ω ↦ C i ω - t * S i ω) μ ∧
    (∀ i, AEMeasurable (fun ω ↦ C i ω - t * S i ω) μ) ∧
    (∀ i, ∀ᵐ ω ∂μ, C i ω - t * S i ω ∈ Set.Icc (-t) M) ∧
    ∑ i, μ[fun ω ↦ C i ω - t * S i ω] = n * (c - t * p) := by
  have : IsProbabilityMeasure μ := hind.isProbabilityMeasure
  refine ⟨hind.comp (fun _ x ↦ x.1 - t * x.2) (fun _ ↦ by fun_prop), fun i ↦ by fun_prop,
    fun i ↦ ?_, ?_⟩
  · filter_upwards [hCb i, hSb i] with ω h1 h2
    constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]
  · have hCi : ∀ i, Integrable (C i) μ := fun i ↦ Integrable.of_mem_Icc 0 M (hC i) (hCb i)
    have hSi : ∀ i, Integrable (S i) μ := fun i ↦ Integrable.of_mem_Icc 0 1 (hS i) (hSb i)
    have h : ∀ i, μ[fun ω ↦ C i ω - t * S i ω] = μ[C i] - t * μ[S i] := fun i ↦ by
      rw [integral_sub (hCi i) ((hSi i).const_mul t), integral_const_mul]
    simp only [h, Finset.sum_sub_distrib, ← Finset.mul_sum, hc, hp]
    ring

/-- **For $n$ attempts on a probability space whose pairs $(C_i, S_i)$ of cost and success are
independent, with $C_i \in [0, M]$ and $S_i \in [0, 1]$ almost surely, $\sum_i E[C_i] = nc$ and
$\sum_i E[S_i] = np$, and for $\lambda \ge 0$: if $\lambda p \le c$, then
$P(\sum_i C_i \le \lambda \sum_i S_i) \le \exp(-2n(c - \lambda p)^2/(M + \lambda)^2)$, and if
$\lambda p \ge c$, then
$P(\sum_i C_i \ge \lambda \sum_i S_i) \le \exp(-2n(\lambda p - c)^2/(M + \lambda)^2)$.** Let
$(\Omega, P)$ be a probability space, let $n \ge 0$, and let $(C_1, S_1), \dots, (C_n, S_n)$ be
independent pairs of real random variables with $0 \le C_i \le M$ and $0 \le S_i \le 1$ almost
surely, $\sum_i E[C_i] = nc$ and $\sum_i E[S_i] = np$. Let $\lambda \ge 0$. Then:

1. if $\lambda p \le c$, then $P\bigl(\sum_i C_i \le \lambda \sum_i S_i\bigr)$ is at most
   $\exp\bigl(-2n(c - \lambda p)^2/(M + \lambda)^2\bigr)$;
2. if $\lambda p \ge c$, then $P\bigl(\sum_i C_i \ge \lambda \sum_i S_i\bigr)$ is at most
   $\exp\bigl(-2n(\lambda p - c)^2/(M + \lambda)^2\bigr)$.

When $n = 0$, $\lambda p = c$ or $M + \lambda = 0$, the exponent is $0$, a quotient by $0$ being
read as $0$, and the bound is $1$.

Source: derived here, except that, with $Z_i = C_i - \lambda S_i \in [-\lambda, M]$, item 1 is
Hoeffding's lower-tail inequality for the average of the $Z_i$: W. Hoeffding, J. Amer. Statist.
Assoc. 58 (1963), Theorem 2, applied to $-Z_i$ (not read; unverified); F. Bach, *Learning Theory
from First Principles*, MIT Press (2024), Section 1.2.1, proof of Corollary 1.1 (not read;
unverified); and item 2 is Hoeffding's inequality for the average of the $Z_i$: F. Bach, *Learning
Theory from First Principles*, MIT Press (2024), Section 1.2.1, Proposition 1.2 (stated for
$Z_i \in [0, 1]$) and the first bullet after Corollary 1.1 (the range $[a, b]$) (not read;
unverified); W. Hoeffding, J. Amer. Statist. Assoc. 58 (1963), Theorem 2 (not read; unverified). -/
theorem cost_per_success_deviation {n : ℕ} {C S : Fin n → Ω → ℝ}
    (hind : iIndepFun (fun i ω ↦ (C i ω, S i ω)) μ)
    (hC : ∀ i, AEMeasurable (C i) μ) (hS : ∀ i, AEMeasurable (S i) μ) {M : ℝ}
    (hCb : ∀ i, ∀ᵐ ω ∂μ, C i ω ∈ Set.Icc 0 M) (hSb : ∀ i, ∀ᵐ ω ∂μ, S i ω ∈ Set.Icc 0 1)
    {c p : ℝ} (hc : ∑ i, μ[C i] = n * c) (hp : ∑ i, μ[S i] = n * p) {t : ℝ} (ht : 0 ≤ t) :
    (t * p ≤ c → μ.real {ω | ∑ i, C i ω ≤ t * ∑ i, S i ω} ≤
      exp (-2 * n * (c - t * p) ^ 2 / (M + t) ^ 2)) ∧
    (c ≤ t * p → μ.real {ω | t * ∑ i, S i ω ≤ ∑ i, C i ω} ≤
      exp (-2 * n * (t * p - c) ^ 2 / (M + t) ^ 2)) := by
  have : IsProbabilityMeasure μ := hind.isProbabilityMeasure
  obtain ⟨hZi, hZm, hZb, hZs⟩ := combined_props hind hC hS hCb hSb hc hp ht
  have hba : (M - -t) ^ 2 = (M + t) ^ 2 := by ring
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [CharP.cast_eq_zero, mul_zero, zero_mul, zero_div, exp_zero]
    exact ⟨fun _ ↦ measureReal_le_one, fun _ ↦ measureReal_le_one⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  -- the event on the sum is an event on the centred average of `C i - t S i`
  have havg : ∀ ω, (1 / n : ℝ) * ∑ i, (C i ω - t * S i ω) -
      (1 / n : ℝ) * ∑ i, μ[fun ω ↦ C i ω - t * S i ω] =
        (1 / n : ℝ) * (∑ i, C i ω - t * ∑ i, S i ω) - (c - t * p) := by
    intro ω
    rw [hZs, Finset.sum_sub_distrib, ← Finset.mul_sum]
    field_simp
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hlow := MathlibExt.Probability.HoeffdingBounded.measureReal_avg_sub_le_neg_le hZi hZm
      hZb (sub_nonneg.2 h)
    rw [hba] at hlow
    refine le_trans (measureReal_mono fun ω hω ↦ ?_) hlow
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [havg]
    have : (1 / n : ℝ) * (∑ i, C i ω - t * ∑ i, S i ω) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    linarith
  · have hup := MathlibExt.Probability.HoeffdingBounded.measureReal_avg_sub_ge_le hZi hZm
      hZb (sub_nonneg.2 h)
    rw [hba] at hup
    refine le_trans (measureReal_mono fun ω hω ↦ ?_) hup
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [havg]
    have : 0 ≤ (1 / n : ℝ) * (∑ i, C i ω - t * ∑ i, S i ω) :=
      mul_nonneg (by positivity) (by linarith)
    linarith

/-- **For two groups of $n_1$ and $n_2$ attempts on one probability space, each with independent
pairs of cost and success, costs in $[0, M_1]$ and $[0, M_2]$, successes in $[0, 1]$ and mean sums
$n_1 c_1$, $n_1 p_1$ and $n_2 c_2$, $n_2 p_2$, and for $\lambda \ge 0$ with $c_1 \le \lambda p_1$
and $\lambda p_2 \le c_2$, the event that $\sum_i C^{(1)}_i < \lambda \sum_i S^{(1)}_i$ and
$\lambda \sum_i S^{(2)}_i < \sum_i C^{(2)}_i$ fails with probability at most the sum of
$\exp(-2n_1(\lambda p_1 - c_1)^2/(M_1 + \lambda)^2)$ and
$\exp(-2n_2(c_2 - \lambda p_2)^2/(M_2 + \lambda)^2)$.** Let $(\Omega, P)$ be a probability space.
For $k = 1, 2$ let $n_k \ge 0$ and let
$(C^{(k)}_1, S^{(k)}_1), \dots, (C^{(k)}_{n_k}, S^{(k)}_{n_k})$ be independent pairs of real random
variables with $0 \le C^{(k)}_i \le M_k$ and $0 \le S^{(k)}_i \le 1$ almost surely,
$\sum_i E[C^{(k)}_i] = n_k c_k$ and $\sum_i E[S^{(k)}_i] = n_k p_k$; the two groups may depend on
each other. Let $\lambda \ge 0$ with $c_1 \le \lambda p_1$ and $\lambda p_2 \le c_2$. Then the
probability that $\sum_i C^{(1)}_i < \lambda \sum_i S^{(1)}_i$ and
$\lambda \sum_i S^{(2)}_i < \sum_i C^{(2)}_i$ do not both hold is at most
$$\exp\bigl(-2n_1(\lambda p_1 - c_1)^2/(M_1 + \lambda)^2\bigr)
  + \exp\bigl(-2n_2(c_2 - \lambda p_2)^2/(M_2 + \lambda)^2\bigr).$$

When $n_k = 0$, $\lambda p_k = c_k$ or $M_k + \lambda = 0$, the corresponding exponent is $0$, a
quotient by $0$ being read as $0$, and that term is $1$.

Source: derived here, except that, with $Z_i = C^{(k)}_i - \lambda S^{(k)}_i$, the bound for the
first group is Hoeffding's inequality for the average of the $Z_i$: F. Bach, *Learning Theory from
First Principles*, MIT Press (2024), Section 1.2.1, Proposition 1.2 (stated for $Z_i \in [0, 1]$)
and the first bullet after Corollary 1.1 (the range $[a, b]$) (not read; unverified); W. Hoeffding,
J. Amer. Statist. Assoc. 58 (1963), Theorem 2 (not read; unverified); and the bound for the second
group is Hoeffding's lower-tail inequality for the average of the $Z_i$: W. Hoeffding, J. Amer.
Statist. Assoc. 58 (1963), Theorem 2, applied to $-Z_i$ (not read; unverified); F. Bach, *Learning
Theory from First Principles*, MIT Press (2024), Section 1.2.1, proof of Corollary 1.1 (not read;
unverified). -/
theorem cost_per_success_order {n₁ n₂ : ℕ}
    {C₁ S₁ : Fin n₁ → Ω → ℝ} {C₂ S₂ : Fin n₂ → Ω → ℝ}
    (hind₁ : iIndepFun (fun i ω ↦ (C₁ i ω, S₁ i ω)) μ)
    (hind₂ : iIndepFun (fun i ω ↦ (C₂ i ω, S₂ i ω)) μ)
    (hC₁ : ∀ i, AEMeasurable (C₁ i) μ) (hS₁ : ∀ i, AEMeasurable (S₁ i) μ)
    (hC₂ : ∀ i, AEMeasurable (C₂ i) μ) (hS₂ : ∀ i, AEMeasurable (S₂ i) μ) {M₁ M₂ : ℝ}
    (hCb₁ : ∀ i, ∀ᵐ ω ∂μ, C₁ i ω ∈ Set.Icc 0 M₁) (hSb₁ : ∀ i, ∀ᵐ ω ∂μ, S₁ i ω ∈ Set.Icc 0 1)
    (hCb₂ : ∀ i, ∀ᵐ ω ∂μ, C₂ i ω ∈ Set.Icc 0 M₂) (hSb₂ : ∀ i, ∀ᵐ ω ∂μ, S₂ i ω ∈ Set.Icc 0 1)
    {c₁ p₁ c₂ p₂ : ℝ} (hc₁ : ∑ i, μ[C₁ i] = n₁ * c₁) (hp₁ : ∑ i, μ[S₁ i] = n₁ * p₁)
    (hc₂ : ∑ i, μ[C₂ i] = n₂ * c₂) (hp₂ : ∑ i, μ[S₂ i] = n₂ * p₂)
    {t : ℝ} (ht : 0 ≤ t) (h₁ : c₁ ≤ t * p₁) (h₂ : t * p₂ ≤ c₂) :
    μ.real {ω | ¬ (∑ i, C₁ i ω < t * ∑ i, S₁ i ω ∧ t * ∑ i, S₂ i ω < ∑ i, C₂ i ω)} ≤
      exp (-2 * n₁ * (t * p₁ - c₁) ^ 2 / (M₁ + t) ^ 2) +
        exp (-2 * n₂ * (c₂ - t * p₂) ^ 2 / (M₂ + t) ^ 2) := by
  have : IsProbabilityMeasure μ := hind₁.isProbabilityMeasure
  have hsub : {ω | ¬ (∑ i, C₁ i ω < t * ∑ i, S₁ i ω ∧ t * ∑ i, S₂ i ω < ∑ i, C₂ i ω)} ⊆
      {ω | t * ∑ i, S₁ i ω ≤ ∑ i, C₁ i ω} ∪ {ω | ∑ i, C₂ i ω ≤ t * ∑ i, S₂ i ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, not_and_or, not_lt] at hω
    exact hω
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (add_le_add ?_ ?_))
  · exact (cost_per_success_deviation hind₁ hC₁ hS₁ hCb₁ hSb₁ hc₁ hp₁ ht).2 h₁
  · exact (cost_per_success_deviation hind₂ hC₂ hS₂ hCb₂ hSb₂ hc₂ hp₂ ht).1 h₂

/-- **For a measure, an integrable $C \ge 0$ and an $S$ with $0 \le S \le 1$ almost everywhere and
$E[S] > 0$, $E[CS]/E[S] \le E[C]/E[S]$, with equality exactly when $C(1 - S) = 0$ almost
everywhere.** Let $\mu$ be a measure on $\Omega$, write $E[X] = \int X \, d\mu$, and let $C$ be an
integrable real function with $C \ge 0$ almost everywhere and $S$ an almost everywhere strongly
measurable real function with $0 \le S \le 1$ almost everywhere and $E[S] > 0$. Then:

1. $E[CS]/E[S] \le E[C]/E[S]$;
2. $E[CS]/E[S] = E[C]/E[S]$ if and only if $C(1 - S) = 0$ almost everywhere.

When $\mu$ is a probability measure and $S$ takes the values $0$ and $1$, $E[CS]/E[S]$ is the mean
cost of the successful attempts, $E[C]/E[S]$ is the cost per success, and equality means that failed
attempts cost nothing almost surely; for $S$ with values in $[0, 1]$, $E[CS]/E[S]$ is the mean of
$C$ weighted by $S$.

Source: derived here. -/
theorem success_cost_le_cost_per_success {C S : Ω → ℝ} (hC : Integrable C μ)
    (hS : AEStronglyMeasurable S μ) (hC0 : 0 ≤ᵐ[μ] C)
    (hSb : ∀ᵐ ω ∂μ, S ω ∈ Set.Icc 0 1) (hp : 0 < μ[S]) :
    μ[C * S] / μ[S] ≤ μ[C] / μ[S] ∧
    (μ[C * S] / μ[S] = μ[C] / μ[S] ↔ (fun ω ↦ C ω * (1 - S ω)) =ᵐ[μ] 0) := by
  have hbd : ∀ᵐ ω ∂μ, ‖S ω‖ ≤ 1 := by
    filter_upwards [hSb] with ω h
    rw [Real.norm_eq_abs, abs_of_nonneg h.1]
    exact h.2
  have hCS : Integrable (C * S) μ := hC.mul_bdd hS hbd
  have hdiff : Integrable (fun ω ↦ C ω * (1 - S ω)) μ :=
    (hC.sub hCS).congr (Filter.Eventually.of_forall fun ω ↦ by simp [Pi.mul_apply]; ring)
  have hnn : 0 ≤ᵐ[μ] fun ω ↦ C ω * (1 - S ω) := by
    filter_upwards [hC0, hSb] with ω h1 h2
    exact mul_nonneg h1 (by linarith [h2.2])
  have heq : μ[fun ω ↦ C ω * (1 - S ω)] = μ[C] - μ[C * S] := by
    rw [← integral_sub hC hCS]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by simp [Pi.mul_apply]; ring)
  have hle : μ[C * S] ≤ μ[C] := by
    have := integral_nonneg_of_ae hnn
    linarith
  refine ⟨div_le_div_of_nonneg_right hle hp.le, ?_⟩
  rw [div_left_inj₀ hp.ne', ← integral_eq_zero_iff_of_nonneg_ae hnn hdiff, heq, sub_eq_zero,
    eq_comm]

end MathlibExt.Probability.Statistics.CostPerSuccess
