/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Quantile
public import MathlibExt.Analysis.Convex.ConstrainedOptimization

/-!
# Choosing actions by a quantile of the return

In distributional reinforcement learning an agent can rank its actions by a quantile of the law of
their return, for instance the median, instead of the mean. Does the action of larger median from a
decision give the larger median of the whole return? Quantiles here are lower quantiles,
$q_\tau(\mu) = \inf \{x : \mu((-\infty, x]) \ge \tau\}$ for $0 < \tau < 1$.

* `cdfQuantile_chanceNode`: for $0 < \alpha \le 1$, $0 < \tau < 1$ and $\tau \ne \alpha$, the
  $\tau$-quantile of the law that draws from $F$ with probability $\alpha$ and gives $b$ otherwise
  is determined by $b$ and the quantiles of $F$ at the levels $\tau / \alpha$ and
  $(\tau - (1 - \alpha)) / \alpha$: for $1 - \alpha < \tau < \alpha$ it is
  $\min(q_{\tau / \alpha}(F), \max(b, q_{(\tau - (1 - \alpha)) / \alpha}(F)))$, with cases at the
  ends. For every $\tau$ it is characterized by the distribution function of $F$.
* `medianGreedy_loss`: a choice by the median of the return from a decision can lose arbitrarily
  much of the median of the whole return: for every $M \ge 0$, in a process with one chance node and
  one decision, the action of larger median from the decision gives the whole return the median
  $-M$, while the other action gives $9/10$ and has the larger mean.
* `isGreatest_cdfQuantile_mixture`: for $0 < \tau < 1$, every mixture of $n \ge 1$ laws has
  $\tau$-quantile at most the largest $\tau$-quantile of the laws, which is attained.

**Reading.** For $\tau \ne \alpha$ the $\tau$-quantile before a chance node is either the value of
the other branch or a quantile of the continuation at another level, $\tau / \alpha$ or
$(\tau - (1 - \alpha)) / \alpha$, so the level that matters at a decision depends on what else could
have happened; ranking the actions by their median ignores it. A law drawn at random among finitely
many, by contrast, never has a larger $\tau$-quantile than the best of them. Nothing is stated about
dynamic programs over quantile levels.

## References

* P. Cheridito and M. Stadje, *Time-inconsistency of VaR and time-consistent alternatives*, Finance
  Research Letters 6 (2009).
* X. Li, H. Zhong and M. L. Brandeau, *Quantile Markov decision processes*, Operations Research 70
  (2022).
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.QuantileGreedy

open MeasureTheory ProbabilityTheory Set Finset MathlibExt.Analysis.Convex.ConstrainedOptimization
open scoped ENNReal

-- two quantities with the same sets of upper bounds are equal
private lemma eq_of_le_iff {q m : ℝ} {P : ℝ → Prop} (hq : ∀ x, q ≤ x ↔ P x)
    (hm : ∀ x, m ≤ x ↔ P x) : q = m :=
  le_antisymm ((hq m).2 ((hm m).1 le_rfl)) ((hm q).2 ((hq q).1 le_rfl))

-- a finite mixture of probability measures
private lemma mixture_isProbability {ι : Type*} [Fintype ι] (μ : ι → Measure ℝ)
    [∀ k, IsProbabilityMeasure (μ k)] {w : ι → ℝ} (hw : ∀ k, 0 ≤ w k) (hw1 : ∑ k, w k = 1) :
    IsProbabilityMeasure (∑ k, ENNReal.ofReal (w k) • μ k) := by
  constructor
  rw [FunLike.coe_sum, Finset.sum_apply]
  simp only [smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => hw k, hw1, ENNReal.ofReal_one]

-- the distribution function of a finite mixture is the mixture of the distribution functions
private lemma cdf_mixture {ι : Type*} [Fintype ι] (μ : ι → Measure ℝ)
    [∀ k, IsProbabilityMeasure (μ k)] {w : ι → ℝ} (hw : ∀ k, 0 ≤ w k) (hw1 : ∑ k, w k = 1)
    (x : ℝ) : cdf (∑ k, ENNReal.ofReal (w k) • μ k) x = ∑ k, w k * cdf (μ k) x := by
  have := mixture_isProbability μ hw hw1
  rw [cdf_eq_real, measureReal_def, FunLike.coe_sum, Finset.sum_apply,
    ENNReal.toReal_sum fun k _ => by simp [smul_apply, ENNReal.mul_ne_top]]
  refine sum_congr rfl fun k _ => ?_
  rw [smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hw k),
    cdf_eq_real, measureReal_def]

private lemma cdf_dirac (b x : ℝ) : cdf (Measure.dirac b) x = if b ≤ x then 1 else 0 := by
  rw [cdf_eq_real, measureReal_def, Measure.dirac_apply' _ measurableSet_Iic]
  by_cases h : b ≤ x <;> simp [h]

-- two-point mixtures as finite mixtures
private lemma pair_eq (μ ν : Measure ℝ) (a c : ℝ) :
    ENNReal.ofReal a • μ + ENNReal.ofReal c • ν =
      ∑ k : Fin 2, ENNReal.ofReal (![a, c] k) • ![μ, ν] k := by
  simp [Fin.sum_univ_two]

private lemma pair_isProbability (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hac : a + c = 1) :
    IsProbabilityMeasure (ENNReal.ofReal a • μ + ENNReal.ofReal c • ν) := by
  have : ∀ k, IsProbabilityMeasure (![μ, ν] k) := fun k => by
    fin_cases k
    exacts [‹IsProbabilityMeasure μ›, ‹IsProbabilityMeasure ν›]
  rw [pair_eq]
  exact mixture_isProbability _ (fun k => by fin_cases k <;> simp [ha, hc])
    (by simp [Fin.sum_univ_two, hac])

private lemma cdf_pair (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hac : a + c = 1) (x : ℝ) :
    cdf (ENNReal.ofReal a • μ + ENNReal.ofReal c • ν) x = a * cdf μ x + c * cdf ν x := by
  have : ∀ k, IsProbabilityMeasure (![μ, ν] k) := fun k => by
    fin_cases k
    exacts [‹IsProbabilityMeasure μ›, ‹IsProbabilityMeasure ν›]
  rw [pair_eq, cdf_mixture _ (fun k => by fin_cases k <;> simp [ha, hc])
    (by simp [Fin.sum_univ_two, hac])]
  simp [Fin.sum_univ_two]

-- the quantile of a point mass
private lemma cdfQuantile_dirac (c : ℝ) {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 1) :
    cdfQuantile (Measure.dirac c) τ = c := by
  refine eq_of_le_iff (fun x => cdfQuantile_le_iff _ hτ) fun x => ?_
  rw [cdf_dirac]
  split_ifs with h
  · exact ⟨fun _ => hτ.2.le, fun _ => h⟩
  · exact ⟨fun h' => absurd h' h, fun h' => absurd h' (not_le.2 hτ.1)⟩

/-- **For $0 < \alpha \le 1$, $0 < \tau < 1$ and $\tau \ne \alpha$, the $\tau$-quantile of a law
that draws from $F$ with probability $\alpha$ and gives $b$ otherwise is determined by $b$ and the
quantiles of $F$ at the levels $\tau / \alpha$ and $(\tau - (1 - \alpha)) / \alpha$.** Below $b$ the
distribution function of the law is $\alpha F(x)$, and from $b$ on it is $\alpha F(x) + 1 - \alpha$;
so reaching the level $\tau$ asks for $F(x) \ge \tau / \alpha$ before $b$ and for
$F(x) \ge (\tau - (1 - \alpha)) / \alpha$ from $b$ on. Let $F$ be a probability law on $\mathbb{R}$,
with distribution function $F(x) = F((-\infty, x])$, let $0 < \alpha \le 1$ and $b \in \mathbb{R}$,
and let $\nu = \alpha F + (1 - \alpha) \delta_b$. For $0 < u < 1$ let
$q_u(\mu) = \inf \{x : \mu((-\infty, x]) \ge u\}$ be the lower $u$-quantile of a law $\mu$, and let
$0 < \tau < 1$. Then:

1. for every real $x$, $q_\tau(\nu) \le x$ if and only if either $x < b$ and
   $F(x) \ge \tau / \alpha$, or $x \ge b$ and $F(x) \ge (\tau - (1 - \alpha)) / \alpha$;
2. if $1 - \alpha < \tau < \alpha$, then
   $q_\tau(\nu) = \min(q_{\tau / \alpha}(F), \max(b, q_{(\tau - (1 - \alpha)) / \alpha}(F)))$;
3. if $\tau < \alpha$ and $\tau \le 1 - \alpha$, then $q_\tau(\nu) = \min(q_{\tau / \alpha}(F), b)$;
4. if $\alpha < \tau$ and $1 - \alpha < \tau$, then
   $q_\tau(\nu) = \max(b, q_{(\tau - (1 - \alpha)) / \alpha}(F))$;
5. if $\alpha < \tau \le 1 - \alpha$, then $q_\tau(\nu) = b$.

Items 2 to 5 are the formula of item 2 with $q_u(F)$ read as $+\infty$ for $u > 1$ and as $-\infty$
for $u \le 0$. The case $\tau = \alpha$ is covered by item 1 only: there the level
$\tau / \alpha = 1$ is reached by $F(x)$ only if $F(x) = 1$ for some $x$.

Source: in substance, a case of the program over quantile levels of X. Li, H. Zhong and M. L.
Brandeau, *Quantile Markov decision processes*, Operations Research 70 (2022). Written here with the
distribution function and in four cases; the proof is derived here. -/
theorem cdfQuantile_chanceNode (F : Measure ℝ) [IsProbabilityMeasure F] {α : ℝ} (hα : 0 < α)
    (hα1 : α ≤ 1) (b : ℝ) {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 1) :
    let ν := ENNReal.ofReal α • F + ENNReal.ofReal (1 - α) • Measure.dirac b
    (∀ x, cdfQuantile ν τ ≤ x ↔
      (x < b ∧ τ / α ≤ cdf F x) ∨ (b ≤ x ∧ (τ - (1 - α)) / α ≤ cdf F x)) ∧
    (τ < α → 1 - α < τ → cdfQuantile ν τ =
      min (cdfQuantile F (τ / α)) (max b (cdfQuantile F ((τ - (1 - α)) / α)))) ∧
    (τ < α → τ ≤ 1 - α → cdfQuantile ν τ = min (cdfQuantile F (τ / α)) b) ∧
    (α < τ → 1 - α < τ → cdfQuantile ν τ = max b (cdfQuantile F ((τ - (1 - α)) / α))) ∧
    (α < τ → τ ≤ 1 - α → cdfQuantile ν τ = b) := by
  intro ν
  have hpos : 0 ≤ 1 - α := by linarith
  have : IsProbabilityMeasure ν := pair_isProbability F _ hα.le hpos (by ring)
  have hiff : ∀ x, cdfQuantile ν τ ≤ x ↔
      (x < b ∧ τ / α ≤ cdf F x) ∨ (b ≤ x ∧ (τ - (1 - α)) / α ≤ cdf F x) := by
    intro x
    rw [cdfQuantile_le_iff ν hτ, cdf_pair F _ hα.le hpos (by ring), cdf_dirac]
    by_cases hb : b ≤ x
    · simp only [hb, ↓reduceIte, mul_one, not_lt.2 hb, false_and, true_and, false_or]
      rw [div_le_iff₀ hα]
      constructor <;> intro h <;> linarith
    · simp only [hb, ↓reduceIte, mul_zero, add_zero, not_le.1 hb, true_and, false_and,
        or_false]
      rw [div_le_iff₀ hα, mul_comm]
  have huv : (τ - (1 - α)) / α ≤ τ / α := div_le_div_of_nonneg_right (by linarith) hα.le
  have hF1 : ∀ x, cdf F x ≤ 1 := cdf_le_one F
  have hF0 : ∀ x, 0 ≤ cdf F x := cdf_nonneg F
  refine ⟨hiff, fun h1 h2 => ?_, fun h1 h2 => ?_, fun h1 h2 => ?_, fun h1 h2 => ?_⟩
  · have hu : τ / α ∈ Set.Ioo 0 1 := ⟨div_pos hτ.1 hα, (div_lt_one hα).2 h1⟩
    have hv : (τ - (1 - α)) / α ∈ Set.Ioo 0 1 :=
      ⟨div_pos (by linarith) hα, (div_lt_one hα).2 (by linarith [hτ.2])⟩
    refine eq_of_le_iff hiff fun x => ?_
    rw [min_le_iff, max_le_iff, cdfQuantile_le_iff F hu, cdfQuantile_le_iff F hv]
    constructor
    · rintro (h | ⟨hb, h⟩)
      · by_cases hb : x < b
        · exact Or.inl ⟨hb, h⟩
        · exact Or.inr ⟨not_lt.1 hb, huv.trans h⟩
      · exact Or.inr ⟨hb, h⟩
    · rintro (⟨_, h⟩ | ⟨hb, h⟩)
      · exact Or.inl h
      · exact Or.inr ⟨hb, h⟩
  · have hu : τ / α ∈ Set.Ioo 0 1 := ⟨div_pos hτ.1 hα, (div_lt_one hα).2 h1⟩
    have hv : (τ - (1 - α)) / α ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hα.le
    refine eq_of_le_iff hiff fun x => ?_
    rw [min_le_iff, cdfQuantile_le_iff F hu]
    constructor
    · rintro (h | hb)
      · by_cases hb : x < b
        · exact Or.inl ⟨hb, h⟩
        · exact Or.inr ⟨not_lt.1 hb, hv.trans (hF0 x)⟩
      · exact Or.inr ⟨hb, hv.trans (hF0 x)⟩
    · rintro (⟨_, h⟩ | ⟨hb, _⟩)
      · exact Or.inl h
      · exact Or.inr hb
  · have hu : 1 < τ / α := (one_lt_div hα).2 h1
    have hv : (τ - (1 - α)) / α ∈ Set.Ioo 0 1 :=
      ⟨div_pos (by linarith) hα, (div_lt_one hα).2 (by linarith [hτ.2])⟩
    refine eq_of_le_iff hiff fun x => ?_
    rw [max_le_iff, cdfQuantile_le_iff F hv]
    constructor
    · rintro ⟨hb, h⟩
      exact Or.inr ⟨hb, h⟩
    · rintro (⟨_, h⟩ | h)
      · exact absurd (hu.trans_le (h.trans (hF1 x))) (lt_irrefl 1)
      · exact h
  · have hu : 1 < τ / α := (one_lt_div hα).2 h1
    have hv : (τ - (1 - α)) / α ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hα.le
    refine eq_of_le_iff hiff fun x => ⟨fun hb => Or.inr ⟨hb, hv.trans (hF0 x)⟩, ?_⟩
    rintro (⟨_, h⟩ | ⟨hb, _⟩)
    · exact absurd (hu.trans_le (h.trans (hF1 x))) (lt_irrefl 1)
    · exact hb

-- the gamble of the example: `1` with probability `11/20`, otherwise `-(M + 1)`
private lemma gamble_eq (M : ℝ) :
    (11 / 20 : ℝ≥0∞) • Measure.dirac (1 : ℝ) + (9 / 20 : ℝ≥0∞) • Measure.dirac (-(M + 1)) =
      ENNReal.ofReal (11 / 20) • Measure.dirac (1 : ℝ) +
        ENNReal.ofReal (9 / 20) • Measure.dirac (-(M + 1)) := by
  rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_div_of_pos (by norm_num)]
  simp

private lemma root_eq (μ : Measure ℝ) (M : ℝ) :
    (4 / 5 : ℝ≥0∞) • μ + (1 / 5 : ℝ≥0∞) • Measure.dirac (-M) =
      ENNReal.ofReal (4 / 5) • μ + ENNReal.ofReal (1 - 4 / 5) • Measure.dirac (-M) := by
  rw [show (1 : ℝ) - 4 / 5 = 1 / 5 by norm_num, ENNReal.ofReal_div_of_pos (by norm_num),
    ENNReal.ofReal_div_of_pos (by norm_num)]
  simp

private lemma cdfQuantile_gamble {M : ℝ} (hM : 0 ≤ M) {u : ℝ} :
    (9 / 20 < u → u < 1 → cdfQuantile (ENNReal.ofReal (11 / 20) • Measure.dirac (1 : ℝ) +
      ENNReal.ofReal (9 / 20) • Measure.dirac (-(M + 1))) u = 1) ∧
    (0 < u → u ≤ 9 / 20 → cdfQuantile (ENNReal.ofReal (11 / 20) • Measure.dirac (1 : ℝ) +
      ENNReal.ofReal (9 / 20) • Measure.dirac (-(M + 1))) u = -(M + 1)) := by
  have hP := pair_isProbability (Measure.dirac (1 : ℝ)) (Measure.dirac (-(M + 1)))
    (a := 11 / 20) (c := 9 / 20) (by norm_num) (by norm_num) (by norm_num)
  have hcdf := cdf_pair (Measure.dirac (1 : ℝ)) (Measure.dirac (-(M + 1)))
    (a := 11 / 20) (c := 9 / 20) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨fun h1 h2 => eq_of_le_iff (fun x => cdfQuantile_le_iff _ ⟨by linarith, h2⟩) fun x => ?_,
    fun h1 h2 => eq_of_le_iff (fun x => cdfQuantile_le_iff _ ⟨h1, by linarith⟩) fun x => ?_⟩
  · rw [hcdf, cdf_dirac, cdf_dirac]
    by_cases hx : 1 ≤ x
    · simp only [hx, ↓reduceIte, show -(M + 1) ≤ x by linarith, true_iff]
      linarith
    · simp only [hx, ↓reduceIte, false_iff, not_le]
      split_ifs <;> linarith
  · rw [hcdf, cdf_dirac, cdf_dirac]
    by_cases hx : -(M + 1) ≤ x
    · simp only [hx, ↓reduceIte, true_iff]
      split_ifs <;> linarith
    · simp only [hx, ↓reduceIte, false_iff, not_le, show ¬ (1 : ℝ) ≤ x by linarith]
      linarith

/-- **A choice by the median of the return from a decision can lose arbitrarily much of the median
of the whole return: for every $M \ge 0$ there is a process where it gives the median $-M$ against
$9/10$.** The median from the decision ranks the actions at the level $1/2$, but by the formula for
the quantile after a chance node, with $\alpha = 4/5$, the median of the whole return depends on the
levels $5/8$ and $3/8$ of the return from the decision, and at the level $3/8$ the gamble gives
$-(M + 1)$. With probability $4/5$ the process reaches a decision, and otherwise its return is $-M$,
for $M \ge 0$. At the decision the agent chooses between a gamble, whose return is $1$ with
probability $11/20$ and $-(M + 1)$ otherwise, and the sure return $9/10$. Medians are lower
quantiles at $1/2$. The laws are mixtures of point masses, and the law of the whole return is
$\frac{4}{5} \mu + \frac{1}{5} \delta_{-M}$ for the law $\mu$ of the return from the decision. Then:

1. the median of the return from the decision is $1$ for the gamble and $9/10$ for the sure return,
   so the rule that takes the action of larger median from the decision takes the gamble;
2. the median of the whole return is $-M$ with the gamble and $9/10$ with the sure return, so the
   rule loses $M + 9/10$ in the median of the whole return;
3. the mean of the gamble, $(2 - 9M)/20$, is smaller than the mean $9/10$ of the sure return, so a
   choice by means takes the sure return.

So the mean at the decision and the median of the whole return both prefer the sure return.

Source: in substance, that a quantile of a return, as the value at risk, is not consistent in time
is in P. Cheridito and M. Stadje, *Time-inconsistency of VaR and time-consistent alternatives*,
Finance Research Letters 6 (2009). Derived here: this example, with its proof. -/
theorem medianGreedy_loss (M : ℝ) (hM : 0 ≤ M) :
    let gamble := (11 / 20 : ℝ≥0∞) • Measure.dirac (1 : ℝ) +
      (9 / 20 : ℝ≥0∞) • Measure.dirac (-(M + 1))
    let sure := Measure.dirac (9 / 10 : ℝ)
    let root := fun μ : Measure ℝ => (4 / 5 : ℝ≥0∞) • μ + (1 / 5 : ℝ≥0∞) • Measure.dirac (-M)
    cdfQuantile gamble (1 / 2) = 1 ∧ cdfQuantile sure (1 / 2) = 9 / 10 ∧
    cdfQuantile (root gamble) (1 / 2) = -M ∧ cdfQuantile (root sure) (1 / 2) = 9 / 10 ∧
    ∫ x, x ∂gamble < ∫ x, x ∂sure := by
  intro gamble sure root
  have hτ : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hg := cdfQuantile_gamble hM (u := 1 / 2)
  have hg58 := (cdfQuantile_gamble hM (u := 5 / 8)).1 (by norm_num) (by norm_num)
  have hg38 := (cdfQuantile_gamble hM (u := 3 / 8)).2 (by norm_num) (by norm_num)
  have hP := pair_isProbability (Measure.dirac (1 : ℝ)) (Measure.dirac (-(M + 1)))
    (a := 11 / 20) (c := 9 / 20) (by norm_num) (by norm_num) (by norm_num)
  have h58 : (1 / 2 : ℝ) / (4 / 5) = 5 / 8 := by norm_num
  have h38 : ((1 / 2 : ℝ) - (1 - 4 / 5)) / (4 / 5) = 3 / 8 := by norm_num
  have hd58 := cdfQuantile_dirac (9 / 10 : ℝ) (τ := 5 / 8) ⟨by norm_num, by norm_num⟩
  have hd38 := cdfQuantile_dirac (9 / 10 : ℝ) (τ := 3 / 8) ⟨by norm_num, by norm_num⟩
  refine ⟨?_, cdfQuantile_dirac _ hτ, ?_, ?_, ?_⟩
  · simp only [gamble]
    rw [gamble_eq]
    exact hg.1 (by norm_num) (by norm_num)
  · simp only [root, gamble]
    rw [gamble_eq, root_eq, ((cdfQuantile_chanceNode _ (by norm_num) (by norm_num) (-M) hτ).2.1
      (by norm_num) (by norm_num)), h58, h38, hg58, hg38]
    rw [max_eq_left (by linarith), min_eq_right (by linarith)]
  · simp only [root, sure]
    rw [root_eq, ((cdfQuantile_chanceNode _ (by norm_num) (by norm_num) (-M) hτ).2.1
      (by norm_num) (by norm_num)), h58, h38, hd58, hd38]
    rw [max_eq_right (by linarith), min_self]
  · simp only [gamble, sure]
    rw [integral_add_measure ((integrable_dirac (by simp)).smul_measure
      (ENNReal.div_ne_top (by norm_num) (by norm_num))) ((integrable_dirac (by simp)).smul_measure
      (ENNReal.div_ne_top (by norm_num) (by norm_num))), integral_smul_measure,
      integral_smul_measure, integral_dirac, integral_dirac, integral_dirac]
    norm_num
    linarith

/-- **For $0 < \tau < 1$, every mixture of finitely many laws on $\mathbb{R}$ has $\tau$-quantile at
most the largest $\tau$-quantile of the laws, and this largest value is attained.** The distribution
function of a mixture is the weighted mean of those of its parts, so at the largest $\tau$-quantile
of the parts every part, and hence the mixture, has reached the level $\tau$. Let
$\mu_1, \dots, \mu_n$ be $n \ge 1$ probability laws on $\mathbb{R}$ and let $0 < \tau < 1$. Among
the mixtures $\sum_i w_i \mu_i$ with weights $w_i \ge 0$ summing to $1$, the largest lower
$\tau$-quantile is $\max_i q_\tau(\mu_i)$; it is attained by the weights that put mass $1$ on a law
of largest $\tau$-quantile.

Source: derived here. -/
theorem isGreatest_cdfQuantile_mixture {n : ℕ} [NeZero n] (μ : Fin n → Measure ℝ)
    [∀ k, IsProbabilityMeasure (μ k)] {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 1) :
    IsGreatest ((fun w => cdfQuantile (∑ k, ENNReal.ofReal (w k) • μ k) τ) '' simplex n)
      (univ.sup' univ_nonempty fun k => cdfQuantile (μ k) τ) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨k, -, hi⟩ := exists_mem_eq_sup' univ_nonempty fun k => cdfQuantile (μ k) τ
    refine ⟨fun j => if j = k then 1 else 0,
      ⟨fun j => by dsimp only; split_ifs <;> norm_num, by simp⟩, ?_⟩
    dsimp only
    rw [sum_eq_single k (fun j _ hj => by simp [hj]) (by simp), hi]
    simp
  · rintro _ ⟨w, ⟨hw0, hw1⟩, rfl⟩
    have := mixture_isProbability μ hw0 hw1
    rw [cdfQuantile_le_iff _ hτ, cdf_mixture μ hw0 hw1]
    calc τ = ∑ k, w k * τ := by rw [← sum_mul, hw1, one_mul]
      _ ≤ ∑ k, w k * cdf (μ k) (univ.sup' univ_nonempty fun k => cdfQuantile (μ k) τ) :=
        sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ((cdfQuantile_le_iff _ hτ).1
          (le_sup' (fun k => cdfQuantile (μ k) τ) (mem_univ k))) (hw0 k)


end Cslib.Algorithms.Lean.MarkovDecision.QuantileGreedy
