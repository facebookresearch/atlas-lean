/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Statistics.WaldIntervalCoverage
import MathlibExt.Probability.ChebyshevSampleMeanInterval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Tests for the Wald interval for an accuracy, and the Wilson set

For $n \ge 1$ independent answers, each right with probability $p$, with share $\hat p$ of right
answers and a real $z$, the Wald interval is the set of the $q$ with
$|\hat p - q| \le z \sqrt{\hat p (1 - \hat p)/n}$, and the Wilson set, the set of E. B. Wilson,
*Probable Inference, the Law of Succession, and Statistical Inference*, Journal of the American
Statistical Association 22 (1927), is the set of the $q$ with
$(\hat p - q)^2 \le z^2 q (1 - q)/n$.

* For $20$ independent answers, each right with probability $99/100$, the Wald interval contains
  $99/100$ with probability less than $19/100$, for every real $z$.
* For $n \ge 1$ independent answers, each right with probability $0 < p < 1$, and every $z > 0$,
  the Wilson set contains $p$ with probability at least $1 - 1/z^2$, by the Chebyshev interval for
  the sample mean, `chebyshev_sample_mean_interval_failure_bound`, with the variance $p(1 - p)$ of
  one answer.
* For $20$ answers, each right with probability $99/100$, and $z = 2$, the Wilson set contains
  $99/100$ with probability at least $3/4$.
* For $20$ answers, every real $z$ and $\varepsilon = 1/100$, there is $p_0 < 1$ above which the
  Wald interval contains the accuracy with probability less than $1/100$.

The first $3$ examples assume independent measurable answers with values in $\{0, 1\}$ on a
probability space, each equal to $1$ with probability $p$ ($p = 99/100$ in the first and the
third; $0 < p < 1$, $n \ge 1$ and $z > 0$ in the second); every other hypothesis is proved. The
last example assumes no hypothesis.
-/

namespace MathlibExtTest.Probability.Statistics.WaldIntervalCoverage

open MeasureTheory ProbabilityTheory Finset MathlibExt.Probability.FiniteProbability
  MathlibExt.Probability.Statistics.WaldIntervalCoverage

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- For $20$ independent answers, each right with probability $99/100$, the Wald interval contains
$99/100$ with probability less than $19/100$, for every real $z$. -/
example {X : Fin 20 → Ω → ℝ} (hX : ∀ k, Measurable (X k)) (hind : iIndepFun X P)
    (h01 : ∀ k ω, X k ω = 0 ∨ X k ω = 1) (hp : ∀ k, P.real {ω | X k ω = 1} = 99 / 100) (z : ℝ) :
    P.real {ω | |sampleMean (fun k => X k ω) - 99 / 100| ≤
        z * √(sampleMean (fun k => X k ω) * (1 - sampleMean (fun k => X k ω)) / (20 : ℕ))} <
      19 / 100 := by
  refine (wald_coverage_le hX hind h01 hp (by norm_num) (by norm_num) (by norm_num) z).2.trans_lt ?_
  norm_num

-- The Wilson set contains `p` with probability at least `1 - 1/z^2`, from the Chebyshev interval
-- for the sample mean.
private theorem wilson_bound {n : ℕ} {X : Fin n → Ω → ℝ} {p : ℝ} (hX : ∀ k, Measurable (X k))
    (hind : iIndepFun X P) (h01 : ∀ k ω, X k ω = 0 ∨ X k ω = 1)
    (hp : ∀ k, P.real {ω | X k ω = 1} = p) (hn : 1 ≤ n) (hp0 : 0 < p) (hp1 : p < 1) {z : ℝ}
    (hz : 0 < z) :
    1 - 1 / z ^ 2 ≤
      P.real {ω | (sampleMean (fun k => X k ω) - p) ^ 2 ≤ z ^ 2 * p * (1 - p) / n} := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  -- each answer has mean `p` and variance `p (1 - p)`
  have hind1 : ∀ k, X k = {ω | X k ω = 1}.indicator (fun _ => (1 : ℝ)) := fun k => by
    funext ω
    rcases h01 k ω with h | h <;> simp [Set.indicator, h]
  have hm1 : ∀ k, MeasurableSet {ω | X k ω = 1} := fun k => hX k (measurableSet_singleton 1)
  have hLp : ∀ k, MemLp (X k) 2 P := fun k => by
    rw [hind1 k]
    exact (memLp_const 1).indicator (hm1 k).nullMeasurableSet
  have hint : ∀ k, ∫ ω, X k ω ∂P = p := fun k => by
    rw [hind1 k, integral_indicator (hm1 k), setIntegral_const, smul_eq_mul, mul_one, hp]
  have hsq : ∀ k, (fun ω => X k ω ^ 2) = X k := fun k => by
    funext ω
    rcases h01 k ω with h | h <;> simp [h]
  have hpq : 0 < p * (1 - p) := mul_pos hp0 (by linarith)
  set σ := √(p * (1 - p)) with hσ
  have hσ0 : 0 < σ := Real.sqrt_pos.2 hpq
  have hvar : ∀ k, variance (X k) P = σ ^ 2 := fun k => by
    rw [variance_eq_sub (hLp k), hσ, Real.sq_sqrt hpq.le]
    simp only [Pi.pow_apply, hsq k]
    rw [hint k]
    ring
  -- the Chebyshev interval of the sample mean
  have hcheb := MathlibExt.Probability.chebyshev_sample_mean_interval_failure_bound
    (by omega : n ≠ 0) hσ0 hLp hind hint hvar hz
  set N := {ω | p ∉ Set.Icc ((∑ k, X k ω) / (n : ℝ) - z * σ / √(n : ℝ))
    ((∑ k, X k ω) / (n : ℝ) + z * σ / √(n : ℝ))}
  have hN : P.real N ≤ 1 / z ^ 2 := by
    rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hcheb
  -- outside `N`, the Wilson inequality holds
  have hr2 : (z * σ / √(n : ℝ)) ^ 2 = z ^ 2 * p * (1 - p) / n := by
    rw [div_pow, mul_pow, hσ, Real.sq_sqrt hpq.le, Real.sq_sqrt hn0.le]
    ring
  have hcover : Set.univ ⊆
      {ω | (sampleMean (fun k => X k ω) - p) ^ 2 ≤ z ^ 2 * p * (1 - p) / n} ∪ N := by
    intro ω _
    by_cases h : ω ∈ N
    · exact Or.inr h
    left
    simp only [N, Set.mem_ofPred_eq, not_not, Set.mem_Icc] at h
    simp only [Set.mem_ofPred_eq]
    rw [sampleMean_eq_sum_div, Fintype.card_fin, ← hr2, ← sq_abs]
    have hr0 : 0 ≤ z * σ / √(n : ℝ) := by positivity
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.2 ⟨by linarith [h.2], by linarith [h.1]⟩) 2
  have h1 := (measureReal_mono hcover (measure_ne_top P _)).trans (measureReal_union_le _ _)
  rw [probReal_univ] at h1
  linarith

/-- For $n \ge 1$ independent answers, each right with probability $0 < p < 1$, and every $z > 0$,
the Wilson set contains $p$ with probability at least $1 - 1/z^2$. -/
example {n : ℕ} {X : Fin n → Ω → ℝ} {p : ℝ} (hX : ∀ k, Measurable (X k)) (hind : iIndepFun X P)
    (h01 : ∀ k ω, X k ω = 0 ∨ X k ω = 1) (hp : ∀ k, P.real {ω | X k ω = 1} = p) (hn : 1 ≤ n)
    (hp0 : 0 < p) (hp1 : p < 1) {z : ℝ} (hz : 0 < z) :
    1 - 1 / z ^ 2 ≤
      P.real {ω | (sampleMean (fun k => X k ω) - p) ^ 2 ≤ z ^ 2 * p * (1 - p) / n} :=
  wilson_bound hX hind h01 hp hn hp0 hp1 hz

/-- For $20$ independent answers, each right with probability $99/100$, the Wilson set with $z = 2$
contains $99/100$ with probability at least $3/4$. -/
example {X : Fin 20 → Ω → ℝ} (hX : ∀ k, Measurable (X k)) (hind : iIndepFun X P)
    (h01 : ∀ k ω, X k ω = 0 ∨ X k ω = 1) (hp : ∀ k, P.real {ω | X k ω = 1} = 99 / 100) :
    3 / 4 ≤ P.real {ω | (sampleMean (fun k => X k ω) - 99 / 100) ^ 2 ≤
      2 ^ 2 * (99 / 100) * (1 - 99 / 100) / (20 : ℕ)} := by
  refine le_trans (le_of_eq ?_)
    (wilson_bound hX hind h01 hp (by norm_num) (by norm_num) (by norm_num) two_pos)
  norm_num

/-- For $20$ answers, every real $z$ and $\varepsilon = 1/100$, there is $p_0 < 1$ such that for
every accuracy $p \in (p_0, 1)$ the Wald interval contains $p$ with probability less than
$1/100$. -/
example (z : ℝ) :
    ∃ p₀ < 1, ∀ p ∈ Set.Ioo p₀ 1, ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (X : Fin 20 → Ω → ℝ), (∀ k, Measurable (X k)) →
      iIndepFun X P → (∀ k ω, X k ω = 0 ∨ X k ω = 1) → (∀ k, P.real {ω | X k ω = 1} = p) →
      P.real {ω | |sampleMean (fun k => X k ω) - p| ≤
        z * √(sampleMean (fun k => X k ω) * (1 - sampleMean (fun k => X k ω)) / (20 : ℕ))} <
          1 / 100 :=
  wald_coverage_inf (by norm_num) z (by norm_num)

end MathlibExtTest.Probability.Statistics.WaldIntervalCoverage
