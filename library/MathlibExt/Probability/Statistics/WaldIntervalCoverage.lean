/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.FiniteProbability
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The Wald interval can miss when almost every answer is right

How often does the Wald interval contain the accuracy it estimates? A model answers $n \ge 1$
questions; the answers are independent, and each is right with probability $p$, $0 < p < 1$. Let
$X_k \in \{0, 1\}$ be $1$ when answer $k$ is right, and let $\hat p = (X_1 + \dots + X_n)/n$ be the
share of right answers. For a real $z$, the Wald interval is the set of the $q$ with
$|\hat p - q| \le z \sqrt{\hat p (1 - \hat p)/n}$. It misses $p$ whenever all answers are right or
all are wrong, so it contains $p$ with probability at most $1 - p^n - (1 - p)^n$, and for every
$\varepsilon > 0$ the probability that it contains $p$ is less than $\varepsilon$ for every $p$
close enough to $1$.

* `wald_coverage_le`: for $n \ge 1$, $0 < p < 1$ and every real $z$, the Wald interval misses $p$
  whenever all answers are right or all are wrong, and it contains $p$ with probability at most
  $1 - p^n - (1 - p)^n$.
* `wald_coverage_inf`: for every $n \ge 1$, every real $z$ and every $\varepsilon > 0$ there is
  $p_0 < 1$ such that for every $p$ in $(p_0, 1)$, on every probability space, the Wald interval
  contains $p$ with probability less than $\varepsilon$.

**Reading.** For $20$ answers each right with probability $99/100$, the Wald interval contains the
accuracy with probability at most $1 - (99/100)^{20} - (1/100)^{20}$, less than $19/100$, whatever
$z$.

## References

* L. D. Brown, T. T. Cai and A. DasGupta, *Interval Estimation for a Binomial Proportion*,
  Statistical Science 16 (2001).
-/

@[expose] public section

namespace MathlibExt.Probability.Statistics.WaldIntervalCoverage

open MeasureTheory ProbabilityTheory Finset MathlibExt.Probability.FiniteProbability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
  {X : Fin n → Ω → ℝ} {p : ℝ}

-- The probability that an answer is wrong.
private lemma real_eq_zero {X' : Ω → ℝ} (hX : Measurable X') (h01 : ∀ ω, X' ω = 0 ∨ X' ω = 1)
    (hp : P.real {ω | X' ω = 1} = p) : P.real {ω | X' ω = 0} = 1 - p := by
  have hc : {ω | X' ω = 0} = {ω | X' ω = 1}ᶜ := by
    ext ω
    rcases h01 ω with h | h <;> simp [h]
  have hm : MeasurableSet {ω | X' ω = 1} := hX (measurableSet_singleton 1)
  rw [hc, probReal_compl_eq_one_sub hm, hp]

omit [IsProbabilityMeasure P] in
-- By independence, all answers equal `c` with probability `∏ P(X_k = c)`.
private lemma real_all (hind : iIndepFun X P) (c q : ℝ)
    (hq : ∀ k, P.real {ω | X k ω = c} = q) :
    P.real {ω | ∀ k, X k ω = c} = q ^ n := by
  have hset : {ω | ∀ k, X k ω = c} = ⋂ k ∈ (univ : Finset (Fin n)), X k ⁻¹' {c} := by
    ext ω
    simp
  rw [hset, measureReal_def,
    hind.measure_inter_preimage_eq_mul univ fun k _ => measurableSet_singleton c,
    ENNReal.toReal_prod]
  simp only [← measureReal_def]
  have hq' : ∀ k, P.real (X k ⁻¹' {c}) = q := hq
  rw [prod_congr rfl fun k _ => hq' k, prod_const, card_univ, Fintype.card_fin]

/-- **For $n \ge 1$ independent answers, each right with probability $0 < p < 1$, and every real
$z$, the Wald interval misses $p$ whenever all answers are right or all are wrong, and it contains
$p$ with probability at most $1 - p^n - (1 - p)^n$.** On a probability space, let $X_1, \dots, X_n$,
$n \ge 1$, be independent measurable random variables with values in $\{0, 1\}$ and $P(X_k = 1) = p$
for every $k$, where $0 < p < 1$, and let $\hat p$ be their sample mean. Let $z$ be real. At every
outcome where all $X_k$ are $1$, or all are $0$, the inequality
$|\hat p - p| \le z \sqrt{\hat p (1 - \hat p)/n}$ fails, and

$$P\left(|\hat p - p| \le z \sqrt{\hat p (1 - \hat p)/n}\right) \le 1 - p^n - (1 - p)^n.$$

Source: in substance, L. D. Brown, T. T. Cai and A. DasGupta, *Interval Estimation for a Binomial
Proportion*, Statistical Science 16 (2001), for the collapse of the Wald interval when
$\hat p \in \{0, 1\}$; derived here: the bound $1 - p^n - (1 - p)^n$. -/
theorem wald_coverage_le (hX : ∀ k, Measurable (X k)) (hind : iIndepFun X P)
    (h01 : ∀ k ω, X k ω = 0 ∨ X k ω = 1) (hp : ∀ k, P.real {ω | X k ω = 1} = p)
    (hn : 1 ≤ n) (hp0 : 0 < p) (hp1 : p < 1) (z : ℝ) :
    (∀ ω, ((∀ k, X k ω = 1) ∨ ∀ k, X k ω = 0) → ¬ |sampleMean (fun k => X k ω) - p| ≤
        z * √(sampleMean (fun k => X k ω) * (1 - sampleMean (fun k => X k ω)) / n)) ∧
    P.real {ω | |sampleMean (fun k => X k ω) - p| ≤
        z * √(sampleMean (fun k => X k ω) * (1 - sampleMean (fun k => X k ω)) / n)} ≤
      1 - p ^ n - (1 - p) ^ n := by
  set A1 := {ω | ∀ k, X k ω = 1}
  set A0 := {ω | ∀ k, X k ω = 0}
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hmean : ∀ ω (c : ℝ), (∀ k, X k ω = c) → sampleMean (fun k => X k ω) = c := by
    intro ω c h
    rw [sampleMean_eq_sum_div]
    simp only [h, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  -- on `A1` and on `A0` the interval is a point other than `p`
  have hmiss : ∀ ω, ((∀ k, X k ω = 1) ∨ ∀ k, X k ω = 0) → ¬ |sampleMean (fun k => X k ω) - p| ≤
      z * √(sampleMean (fun k => X k ω) * (1 - sampleMean (fun k => X k ω)) / n) := by
    intro ω hA hω
    rcases hA with h | h
    · rw [hmean ω 1 h] at hω
      simp only [sub_self, mul_zero, zero_div, Real.sqrt_zero] at hω
      rw [abs_le] at hω
      linarith [hω.1]
    · rw [hmean ω 0 h] at hω
      simp only [zero_mul, zero_div, Real.sqrt_zero, mul_zero, zero_sub, abs_neg] at hω
      rw [abs_le] at hω
      linarith [hω.2]
  have hsub : {ω | |sampleMean (fun k => X k ω) - p| ≤
      z * √(sampleMean (fun k => X k ω) * (1 - sampleMean (fun k => X k ω)) / n)} ⊆
        (A1 ∪ A0)ᶜ := fun ω hω hA => hmiss ω hA hω
  refine ⟨hmiss, ?_⟩
  have hm1 : MeasurableSet A1 := by
    have : A1 = ⋂ k, X k ⁻¹' {1} := by ext ω; simp [A1]
    rw [this]; exact MeasurableSet.iInter fun k => hX k (measurableSet_singleton 1)
  have hm0 : MeasurableSet A0 := by
    have : A0 = ⋂ k, X k ⁻¹' {0} := by ext ω; simp [A0]
    rw [this]; exact MeasurableSet.iInter fun k => hX k (measurableSet_singleton 0)
  have hdisj : Disjoint A1 A0 := by
    refine Set.disjoint_left.2 fun ω h1 h0 => ?_
    have := (h1 ⟨0, hn⟩).symm.trans (h0 ⟨0, hn⟩)
    norm_num at this
  have hP1 : P.real A1 = p ^ n := real_all hind 1 p hp
  have hP0 : P.real A0 = (1 - p) ^ n :=
    real_all hind 0 (1 - p) fun k => real_eq_zero (hX k) (h01 k) (hp k)
  calc _ ≤ P.real (A1 ∪ A0)ᶜ := measureReal_mono hsub
    _ = 1 - p ^ n - (1 - p) ^ n := by
      rw [probReal_compl_eq_one_sub (hm1.union hm0), measureReal_union hdisj hm0, hP1, hP0]
      ring

/-- **For $n \ge 1$, every real $z$ and every $\varepsilon > 0$, there is $p_0 < 1$ such that for
$n$ independent answers, each right with probability $p \in (p_0, 1)$, the Wald interval contains
$p$ with probability less than $\varepsilon$.** For every $n \ge 1$, every real $z$ and every
$\varepsilon > 0$ there is $p_0 < 1$ with the following property: for every $p$ with
$p_0 < p < 1$, on every probability space, for independent measurable $X_1, \dots, X_n$ with values
in $\{0, 1\}$ and $P(X_k = 1) = p$, the probability that
$|\hat p - p| \le z \sqrt{\hat p (1 - \hat p)/n}$ is less than $\varepsilon$.

Source: in substance, L. D. Brown, T. T. Cai and A. DasGupta, *Interval Estimation for a Binomial
Proportion*, Statistical Science 16 (2001), for the poor coverage of the Wald interval near the
ends of $(0, 1)$; derived here: this statement. -/
theorem wald_coverage_inf (hn : 1 ≤ n) (z : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ p₀ < 1, ∀ p ∈ Set.Ioo p₀ 1, ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (X : Fin n → Ω → ℝ), (∀ k, Measurable (X k)) → iIndepFun X P →
      (∀ k ω, X k ω = 0 ∨ X k ω = 1) → (∀ k, P.real {ω | X k ω = 1} = p) →
      P.real {ω | |sampleMean (fun k => X k ω) - p| ≤
        z * √(sampleMean (fun k => X k ω) * (1 - sampleMean (fun k => X k ω)) / n)} < ε := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨max 0 (1 - ε / n), max_lt one_pos (by linarith [div_pos hε hn0]), ?_⟩
  intro p hp Ω _ P _ X hX hind h01 hpX
  have hp0 : 0 < p := lt_of_le_of_lt (le_max_left _ _) hp.1
  have hpε : 1 - ε / n < p := lt_of_le_of_lt (le_max_right _ _) hp.1
  refine (wald_coverage_le hX hind h01 hpX hn hp0 hp.2 z).2.trans_lt ?_
  -- Bernoulli's inequality: `p ^ n ≥ 1 - n (1 - p)`
  have hb := one_add_mul_le_pow (a := p - 1) (by linarith [hp0]) n
  rw [add_sub_cancel] at hb
  have hq : 0 ≤ (1 - p) ^ n := pow_nonneg (by linarith [hp.2]) n
  have : (n : ℝ) * (1 - p) < ε := by
    have := mul_lt_mul_of_pos_left (show 1 - p < ε / n by linarith) hn0
    rwa [mul_div_cancel₀ _ hn0.ne'] at this
  nlinarith

end MathlibExt.Probability.Statistics.WaldIntervalCoverage
