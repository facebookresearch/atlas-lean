/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.OptimisticOptimization.InteractionConcentration
import CSLibExt.MachineLearning.RademacherComplexity
import Mathlib.Analysis.Convex.Integral

/-!
# Several optimizers in parallel

Some optimistic optimizers require a smoothness parameter that may be unknown. Run `N` of them, for
instance one for each guess of the smoothness, with `m` evaluations each, and keep the one whose
rewards were the best on average. On a nonempty measurable point space, each algorithm chooses
points from its own past, possibly at random. Each history is measurable and has the interaction
law: given that algorithm's past and current point `x`, the reward has the evaluation law on `[0,
1]` of mean `f(x)`. For a history of `m` evaluations, `avgPayoff` is the average `F` of `f` over its
points, `avgReward` the average `X̂` of its rewards and `avgRegret` the average regret `R = f* - F`,
where `f* = sup f`. For `m > 0`, `R` is also the mean loss `f* - f(x)` given the history if a round
is chosen uniformly and its point `x` returned (not formalized). Averages and quotients with zero
denominator and real square roots of negative numbers are read as zero. The algorithm `k` that is
kept has the largest average reward, ties being broken in any way.

* `avgRegret_le_add`: for any histories, `R_k ≤ R_j + (F_j - X̂_j) + (X̂_k - F_k)` for every `j`,
  so `R_k ≤ R_j + 2e` when every error `|X̂_i - F_i|` is at most `e`.
* `measure_avgRegret_gt_le` (for `δ > 0`): the probability that `R_k` exceeds `R_j + 2ε` for
  some `j`, with `ε = √(log(2N/δ)/(2m))`, is at most `δ`, as an outer measure, since the choice
  need not be measurable. For `m = 0` all the regrets are equal, and for `N = 0` there is no
  algorithm, so the statement is then trivial.
* `lintegral_avgRegret_le`: in expectation, the kept algorithm loses at most `√(log N/(2m))`
  against each algorithm; the expectation of `R_k` is a lower integral, so the choice need not be
  measurable either.

No independence between the algorithms is assumed, and nothing is used about their regret bounds.
For a total budget `n = N m`, the bound in expectation is `√(N log N/(2n))`; the comparison with a
run of the best algorithm on the whole budget `n` is not formalized.

## Proof outline

* The first result is `F_j - F_k = (F_j - X̂_j) + (X̂_j - X̂_k) + (X̂_k - F_k)` with
  `X̂_j ≤ X̂_k`.
* For `m > 0` and `a ≥ 0`, the Hoeffding–Azuma inequality for the interaction bounds each tail of
  the centred reward sum `m (X̂_i - F_i)` at deviation `a` by `exp(-2a²/m)`. A union bound over the
  algorithms and both tails gives the second result; for `m = 0` the regrets coincide.
* In expectation, `E[F_j - X̂_j] = 0`, as the reward has mean `f(x)` given the past and the point.
  The exponential moment `E[exp(λ (X̂_i - F_i))] ≤ exp(λ²/(8m))` and Jensen's inequality give
  `E[max_i (X̂_i - F_i)] ≤ log N/λ + λ/(8m)` for every `λ > 0`, hence `√(log N/(2m))`.

## References

* J.-B. Grill, M. Valko and R. Munos, *Black-box Optimization of Noisy Functions with Unknown
  Smoothness*, NeurIPS 2015 (not read; unverified)
-/

@[expose] public section

open MeasureTheory ProbabilityTheory unitInterval

open scoped ENNReal

namespace Cslib.MachineLearning.OptimisticOptimization

variable {X : Type*} [MeasurableSpace X] (ν : NoisyEvaluations X)

/-! ### Averages of a history -/

/-- **The average mean payoff of the points of a history of noisy evaluations.** Let $X$ be a
measurable space and let an evaluation at a point $x$ return a reward in $[0, 1]$ drawn from a law
$\nu_x$ of mean $f(x)$. For a history of $m$ rounds with points $x_0, \dots, x_{m-1}$, $F = \frac1m
\sum_{s < m} f(x_s)$, read as $0$ for $m = 0$.

Source: The mean payoff averaged over a run, as used to compare parallel optimizers in J.-B. Grill,
M. Valko and R. Munos, *Black-box Optimization of Noisy Functions with Unknown Smoothness*, NeurIPS
2015 (not read; unverified). -/
noncomputable def avgPayoff {m : ℕ} (η : History X m) : ℝ :=
  (∑ s, meanPayoff ν (η s).1) / m

/-- **The average reward of a history of noisy evaluations.** Let $X$ be a measurable space and let
an evaluation at a point $x$ return a reward in $[0, 1]$ drawn from a law $\nu_x$ of mean $f(x)$.
For a history of $m$ rounds with rewards $r_0, \dots, r_{m-1}$, $\hat X = \frac1m \sum_{s < m} r_s$,
read as $0$ for $m = 0$.

Source: The empirical average used for selection by J.-B. Grill, M. Valko and R. Munos, *Black-box
Optimization of Noisy Functions with Unknown Smoothness*, NeurIPS 2015 (not read; unverified). -/
noncomputable def avgReward {m : ℕ} (η : History X m) : ℝ :=
  (∑ s, ((η s).2 : ℝ)) / m

/-- **The average regret of a history of noisy evaluations.** Let $X$ be a measurable space and let
an evaluation at a point $x$ return a reward in $[0, 1]$ drawn from a law $\nu_x$ of mean $f(x)$.
For a nonempty $X$, with $f^* = \sup_x f(x)$ and $F$ the average of $f$ over the points of a history
of $m$ rounds (read as $0$ for $m = 0$), the average regret is $R = f^* - F$.

Source: The average regret of a run in the setting of J.-B. Grill, M. Valko and R. Munos, *Black-box
Optimization of Noisy Functions with Unknown Smoothness*, NeurIPS 2015 (not read; unverified). The
convention for an empty history is used here. -/
noncomputable def avgRegret [Nonempty X] {m : ℕ} (η : History X m) : ℝ :=
  bestMeanPayoff ν - avgPayoff ν η

variable [Nonempty X]

/-! ### Lemmas on one history -/

omit [MeasurableSpace X] [Nonempty X] in
-- The average reward lies in `[0, 1]`.
private theorem avgReward_mem_Icc {m : ℕ} (η : History X m) :
    0 ≤ avgReward η ∧ avgReward η ≤ 1 := by
  unfold avgReward
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  refine ⟨div_nonneg (Finset.sum_nonneg fun s _ ↦ (η s).2.2.1) hm'.le, ?_⟩
  rw [div_le_one hm']
  calc ∑ s, ((η s).2 : ℝ) ≤ ∑ _s : Fin m, (1 : ℝ) := Finset.sum_le_sum fun s _ ↦ (η s).2.2.2
    _ = m := by simp

-- The average mean payoff lies between `0` and the best mean payoff.
private theorem avgPayoff_mem {m : ℕ} (η : History X m) :
    0 ≤ avgPayoff ν η ∧ avgPayoff ν η ≤ bestMeanPayoff ν := by
  unfold avgPayoff
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simpa using (bestMeanPayoff_mem_Icc ν).1
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  refine ⟨div_nonneg (Finset.sum_nonneg fun s _ ↦ meanPayoff_nonneg ν _) hm'.le, ?_⟩
  rw [div_le_iff₀ hm']
  calc ∑ s, meanPayoff ν (η s).1 ≤ ∑ _s : Fin m, bestMeanPayoff ν :=
        Finset.sum_le_sum fun s _ ↦ meanPayoff_le_bestMeanPayoff ν _
    _ = bestMeanPayoff ν * m := by simp [mul_comm]

omit [Nonempty X] in
-- The average reward is a measurable function of the history.
private theorem measurable_avgReward (m : ℕ) : Measurable fun η : History X m ↦ avgReward η :=
  (Finset.measurable_sum _ fun s _ ↦
    measurable_subtype_coe.comp (measurable_pi_apply s).snd).div_const _

omit [Nonempty X] in
-- The average mean payoff is a measurable function of the history.
private theorem measurable_avgPayoff (m : ℕ) :
    Measurable fun η : History X m ↦ avgPayoff ν η :=
  (Finset.measurable_sum _ fun s _ ↦
    (measurable_meanPayoff ν).comp (measurable_pi_apply s).fst).div_const _

omit [Nonempty X] in
-- With every round selected, the sum of the centred rewards is `m (X̂ - F)`.
private theorem selectedSum_univ {m : ℕ} (η : History X m) :
    selectedSum ν (fun s ↦ (Set.univ : Set (History X s))) η =
      m * (avgReward η - avgPayoff ν η) := by
  unfold selectedSum avgReward avgPayoff
  simp only [Set.indicator_univ, one_mul, Finset.sum_sub_distrib]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  field_simp

omit [MeasurableSpace X] [Nonempty X] in
-- With every round selected, `m` rounds are selected.
private theorem selectedCount_univ {m : ℕ} (η : History X m) :
    selectedCount (fun s ↦ (Set.univ : Set (History X s))) η = m := by
  simp [selectedCount]

omit [Nonempty X] in
-- Under the interaction, the sum of the centred rewards has mean `0`.
private theorem integral_selectedSum_univ (π : Strategy X) (m : ℕ) :
    ∫ η, selectedSum ν (fun s ↦ (Set.univ : Set (History X s))) η ∂interaction ν π m = 0 := by
  have hint : ∀ s : Fin m, Integrable (fun η : History X m ↦ ((η s).2 : ℝ))
      (interaction ν π m) := fun s ↦
    Integrable.of_bound
      (measurable_subtype_coe.comp (measurable_pi_apply s).snd).aestronglyMeasurable 1
      (ae_of_all _ fun η ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (η s).2.2.1]; exact (η s).2.2.2)
  have hint' : ∀ s : Fin m, Integrable (fun η : History X m ↦ meanPayoff ν (η s).1)
      (interaction ν π m) := fun s ↦
    Integrable.of_bound ((measurable_meanPayoff ν).comp
      (measurable_pi_apply s).fst).aestronglyMeasurable 1 (ae_of_all _ fun η ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (meanPayoff_nonneg ν _)]
        exact meanPayoff_le_one ν _)
  have hzero : ∀ s : Fin m, ∫ η, ((η s).2 : ℝ) ∂interaction ν π m =
      ∫ η, meanPayoff ν (η s).1 ∂interaction ν π m := by
    intro s
    rw [← integral_condExp (History.measurable_take_point s).comap_le]
    exact integral_congr_ae (condExp_reward_ae_eq_meanPayoff s)
  simp only [selectedSum, Set.indicator_univ, one_mul]
  have hsum : ∫ η, ∑ s : Fin m, (((η s).2 : ℝ) - meanPayoff ν (η s).1) ∂interaction ν π m =
      ∑ s : Fin m, ∫ η, (((η s).2 : ℝ) - meanPayoff ν (η s).1) ∂interaction ν π m :=
    integral_finsetSum _ fun s _ ↦ (hint s).sub (hint' s)
  rw [hsum]
  refine Finset.sum_eq_zero fun s _ ↦ ?_
  rw [integral_sub (hint s) (hint' s), hzero s, sub_self]

omit [Nonempty X] in
-- The moment-generating bound: `E[exp(λ (X̂ - F))] ≤ exp(λ² / (8m))` under the interaction.
private theorem integral_exp_le (π : Strategy X) {m : ℕ} (hm : 0 < m) (l : ℝ) :
    ∫ η, Real.exp (l * (avgReward η - avgPayoff ν η)) ∂interaction ν π m ≤
      Real.exp (l ^ 2 / (8 * m)) := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have h := lintegral_exp_selectedSum_le_one (ν := ν) π
    (S := fun s ↦ (Set.univ : Set (History X s)))
    (fun _ ↦ MeasurableSet.univ) (l / m) m
  simp only [selectedSum_univ, selectedCount_univ] at h
  have e : ∀ η : History X m, l / m * (m * (avgReward η - avgPayoff ν η)) - (l / m) ^ 2 / 8 * m =
      l * (avgReward η - avgPayoff ν η) - l ^ 2 / (8 * m) := fun η ↦ by
    field_simp
  simp only [e] at h
  have hmeas : Measurable fun η : History X m ↦
      l * (avgReward η - avgPayoff ν η) - l ^ 2 / (8 * m) :=
    (((measurable_avgReward m).sub (measurable_avgPayoff ν m)).const_mul l).sub_const _
  have hint : ∫ η, Real.exp (l * (avgReward η - avgPayoff ν η) - l ^ 2 / (8 * m))
      ∂interaction ν π m ≤ 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
      (Real.measurable_exp.comp hmeas).aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rwa [ENNReal.ofReal_one])
  have hsplit : ∀ η : History X m, Real.exp (l * (avgReward η - avgPayoff ν η)) =
      Real.exp (l ^ 2 / (8 * m)) *
        Real.exp (l * (avgReward η - avgPayoff ν η) - l ^ 2 / (8 * m)) := fun η ↦ by
    rw [← Real.exp_add]
    ring_nf
  simp only [hsplit]
  rw [integral_const_mul]
  calc Real.exp (l ^ 2 / (8 * m)) *
        ∫ η, Real.exp (l * (avgReward η - avgPayoff ν η) - l ^ 2 / (8 * m)) ∂interaction ν π m
      ≤ Real.exp (l ^ 2 / (8 * m)) * 1 := mul_le_mul_of_nonneg_left hint (Real.exp_pos _).le
    _ = Real.exp (l ^ 2 / (8 * m)) := mul_one _

/-- **The algorithm with the largest average reward has an average regret at most that of any other
one plus the two errors of the average rewards.** Let $X$ be a nonempty measurable space and let an
evaluation at a point $x$ return a reward in $[0, 1]$ drawn from a law $\nu_x$, a Markov kernel in
$x$, of mean $f(x)$; let $f^* = \sup_x f(x)$. Consider histories $\eta_i$, for $i$ in any index set,
each of $m$ points in $X$ and corresponding rewards in $[0,1]$. For each $i$ let $F_i$ be the
average of $f$ over the points of $\eta_i$, $\hat X_i$ the average of its rewards and $R_i = f^* -
F_i$ its average regret (with $F_i = \hat X_i = 0$ when $m = 0$). Let $k$ be an index with the
largest average reward: $\hat X_i \le \hat X_k$ for every $i$. Then:

1. for every $j$, $R_k \le R_j + (F_j - \hat X_j) + (\hat X_k - F_k)$;
2. if $|\hat X_i - F_i| \le e$ for every $i$, then $R_k \le R_j + 2e$ for every $j$.

Source: The comparison via the two estimation errors is the selection argument for the parallel
optimizers of J.-B. Grill, M. Valko and R. Munos, *Black-box Optimization of Noisy Functions with
Unknown Smoothness*, NeurIPS 2015 (not read; unverified). Here it is written for arbitrary histories
and any maximizing index. -/
theorem avgRegret_le_add {ι : Type*} {m : ℕ} (η : ι → History X m) {k : ι}
    (hI : ∀ i, avgReward (η i) ≤ avgReward (η k)) :
    (∀ j, avgRegret ν (η k) ≤ avgRegret ν (η j) + (avgPayoff ν (η j) - avgReward (η j)) +
      (avgReward (η k) - avgPayoff ν (η k))) ∧
    ∀ e : ℝ, (∀ i, |avgReward (η i) - avgPayoff ν (η i)| ≤ e) →
      ∀ j, avgRegret ν (η k) ≤ avgRegret ν (η j) + 2 * e := by
  have h1 : ∀ j, avgRegret ν (η k) ≤ avgRegret ν (η j) + (avgPayoff ν (η j) - avgReward (η j)) +
      (avgReward (η k) - avgPayoff ν (η k)) := fun j ↦ by
    have := hI j
    simp only [avgRegret]
    linarith
  refine ⟨h1, fun e he j ↦ ?_⟩
  have h2 := (abs_le.1 (he j)).1
  have h3 := (abs_le.1 (he k)).2
  linarith [h1 j]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ι : Type*} [Fintype ι]

/-- **For $\delta > 0$ and noisy evaluations with rewards in $[0,1]$, the outer probability that
selecting the largest average reward costs more than $2\sqrt{\log(2N/\delta)/(2m)}$ in average
regret against any of the $N$ algorithms run for $m$ rounds each is at most $\delta$.** Let $X$ be a
nonempty measurable space, and let an evaluation at a point $x$ return a reward in $[0, 1]$ drawn
from a law $\nu_x$, a Markov kernel in $x$, of mean $f(x)$; let $f^* = \sup_x f(x)$. Let $N$
algorithms, indexed by a finite set, make $m$ evaluations each: algorithm $i$ chooses each point
from its own earlier points and rewards, possibly at random, and its history $H_i$ of $m$ points and
rewards, a measurable map on a probability space, has the law of its interaction with the
evaluations; the histories of different algorithms may depend on each other in any way. For
algorithm $i$ let $F_i$ be the average of $f$ over its points, $\hat X_i$ the average of its rewards
and $R_i = f^* - F_i$ its average regret (with $F_i = \hat X_i = 0$ when $m = 0$, as a sum divided
by $0$ is $0$). Let $k$ be, at every outcome, an algorithm with the largest average reward, ties
being broken in any way. Then for every $\delta > 0$, the probability that $R_k > R_j +
2\sqrt{\log(2N/\delta)/(2m)}$ for some $j$ is at most $\delta$ (as an outer measure: the choice need
not be measurable).

So, with probability at least $1 - \delta$, the kept algorithm has an average regret at most $\min_j
R_j + 2\sqrt{\log(2N/\delta)/(2m)}$. Read a quotient by zero or a real square root of a negative
number as zero. When $m = 0$ all regrets are equal; when $N = 0$ no selection is possible.

Source: running several optimistic optimizers in parallel, one for each guess of the smoothness, and
keeping the one with the best average reward is the method of J.-B. Grill, M. Valko and R. Munos,
*Black-box Optimization of Noisy Functions with Unknown Smoothness*, NeurIPS 2015 (not read;
unverified), whose analysis bounds the loss of this choice with high probability through the
concentration of the average reward of each optimizer around the average of $f$ over its points (not
read; unverified). Derived here: this statement for histories that may depend on each other in any
way, with the constant $2\sqrt{\log(2N/\delta)/(2m)}$, with its proof. -/
theorem measure_avgRegret_gt_le (π : ι → Strategy X) {m : ℕ}
    {H : ι → Ω → History X m} (hH : ∀ i, Measurable (H i))
    (hlaw : ∀ i, P.map (H i) = interaction ν (π i) m) {k : Ω → ι}
    (hI : ∀ ω i, avgReward (H i ω) ≤ avgReward (H (k ω) ω)) {δ : ℝ} (hδ : 0 < δ) :
    P {ω | ∃ j, avgRegret ν (H j ω) +
        2 * Real.sqrt (Real.log (2 * Fintype.card ι / δ) / (2 * m)) <
          avgRegret ν (H (k ω) ω)} ≤ ENNReal.ofReal δ := by
  classical
  set N := Fintype.card ι with hNdef
  set ε := Real.sqrt (Real.log (2 * N / δ) / (2 * m)) with hε
  have hε0 : 0 ≤ ε := Real.sqrt_nonneg _
  -- the trivial cases: `δ ≥ 1`, no algorithm, and `m = 0`
  by_cases hδ1 : 1 ≤ δ
  · exact prob_le_one.trans (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hδ1)
  push Not at hδ1
  rcases isEmpty_or_nonempty ι with hι | hι
  · have : {ω | ∃ j, avgRegret ν (H j ω) + 2 * ε < avgRegret ν (H (k ω) ω)} = ∅ := by
      ext ω
      exact (hι.false (k ω)).elim
    rw [this, measure_empty]
    exact bot_le
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have : {ω | ∃ j, avgRegret ν (H j ω) + 2 * ε < avgRegret ν (H (k ω) ω)} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_lt]
      intro j
      simp only [avgRegret, avgPayoff, Nat.cast_zero, div_zero]
      linarith
    rw [this, measure_empty]
    exact bot_le
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 Fintype.card_pos
  -- the two tails of every algorithm
  set S : ∀ s : ℕ, Set (History X s) := fun s ↦ Set.univ
  have hS : ∀ s, MeasurableSet (S s) := fun _ ↦ MeasurableSet.univ
  set A : Set (History X m) := {η | m * ε ≤ selectedSum ν S η}
  set B : Set (History X m) := {η | selectedSum ν S η ≤ -(m * ε)}
  have hsub : {ω | ∃ j, avgRegret ν (H j ω) + 2 * ε < avgRegret ν (H (k ω) ω)} ⊆
      ⋃ i, H i ⁻¹' (A ∪ B) := by
    rintro ω ⟨j, hj⟩
    have h1 := (avgRegret_le_add ν (fun i ↦ H i ω) (hI ω)).1 j
    by_cases hk : ε < avgReward (H (k ω) ω) - avgPayoff ν (H (k ω) ω)
    · refine Set.mem_iUnion.2 ⟨k ω, Or.inl ?_⟩
      change m * ε ≤ selectedSum ν S (H (k ω) ω)
      rw [selectedSum_univ]
      exact mul_le_mul_of_nonneg_left hk.le hm'.le
    · have hj' : ε < avgPayoff ν (H j ω) - avgReward (H j ω) := by
        push Not at hk
        linarith
      refine Set.mem_iUnion.2 ⟨j, Or.inr ?_⟩
      change selectedSum ν S (H j ω) ≤ -(m * ε)
      rw [selectedSum_univ]
      nlinarith
  have hval : Real.exp (-(2 * (m * ε) ^ 2 / m)) = δ / (2 * N) := by
    have hlog : 0 ≤ Real.log (2 * N / δ) := Real.log_nonneg (by
      rw [le_div_iff₀ hδ]
      have : (1 : ℝ) ≤ N := Nat.one_le_cast.2 Fintype.card_pos
      linarith)
    have hε2 : ε ^ 2 = Real.log (2 * N / δ) / (2 * m) := Real.sq_sqrt (by positivity)
    have : 2 * (m * ε) ^ 2 / m = Real.log (2 * N / δ) := by
      rw [mul_pow, hε2]
      field_simp
    rw [this, Real.exp_neg, Real.exp_log (by positivity)]
    field_simp
  have htail : ∀ i, P (H i ⁻¹' (A ∪ B)) ≤ 2 * ENNReal.ofReal (δ / (2 * N)) := by
    intro i
    have hA : MeasurableSet A :=
      measurableSet_le measurable_const (measurable_selectedSum hS m)
    have hB : MeasurableSet B :=
      measurableSet_le (measurable_selectedSum hS m) measurable_const
    rw [← Measure.map_apply (hH i) (hA.union hB), hlaw i, ← hval, two_mul]
    calc interaction ν (π i) m (A ∪ B) ≤ interaction ν (π i) m A + interaction ν (π i) m B :=
          measure_union_le _ _
      _ ≤ _ := add_le_add
          (interaction_le_selectedSum_le (π i) hS hm' (fun η ↦ (selectedCount_univ η).le)
            (by positivity))
          (interaction_selectedSum_le_neg_le (π i) hS hm' (fun η ↦ (selectedCount_univ η).le)
            (by positivity))
  calc P {ω | ∃ j, avgRegret ν (H j ω) + 2 * ε < avgRegret ν (H (k ω) ω)}
      ≤ P (⋃ i, H i ⁻¹' (A ∪ B)) := measure_mono hsub
    _ ≤ ∑ i, P (H i ⁻¹' (A ∪ B)) := measure_iUnion_fintype_le _ _
    _ ≤ ∑ _i : ι, 2 * ENNReal.ofReal (δ / (2 * N)) := Finset.sum_le_sum fun i _ ↦ htail i
    _ = ENNReal.ofReal δ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hNdef,
        ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp

/-- **For $N$ algorithms with $m$ noisy evaluations each and rewards in $[0,1]$, selecting the
largest average reward costs at most $\sqrt{\log N/(2m)}$ in expected average regret against each
algorithm.** Let $X$ be a nonempty measurable space, and let an evaluation at a point $x$ return a
reward in $[0, 1]$ drawn from a law $\nu_x$, a Markov kernel in $x$, of mean $f(x)$; let $f^* =
\sup_x f(x)$. Let $N$ algorithms, indexed by a finite set, make $m$ evaluations each: algorithm $i$
chooses each point from its own earlier points and rewards, possibly at random, and its history
$H_i$ of $m$ points and rewards, a measurable map on a probability space, has the law of its
interaction with the evaluations; the histories of different algorithms may depend on each other in
any way. For algorithm $i$ let $F_i$ be the average of $f$ over its points, $\hat X_i$ the average
of its rewards and $R_i = f^* - F_i$ its average regret (with $F_i = \hat X_i = 0$ when $m = 0$, as
a sum divided by $0$ is $0$). Let $k$ be, at every outcome, an algorithm with the largest average
reward, ties being broken in any way. Then for every algorithm $j$,

$$\mathbb{E}[R_k] \le \mathbb{E}[R_j] + \sqrt{\log N / (2m)},$$

where the expectation of $R_k$ is a lower integral, so that the choice need not be measurable,
and the quotient is $0$ when $m = 0$.

Source: derived here. Running several optimistic optimizers in parallel, one for each guess of the
smoothness, and keeping the one with the best average reward is the method of J.-B. Grill, M. Valko
and R. Munos, *Black-box Optimization of Noisy Functions with Unknown Smoothness*, NeurIPS 2015 (not
read; unverified). -/
theorem lintegral_avgRegret_le (π : ι → Strategy X) {m : ℕ}
    {H : ι → Ω → History X m} (hH : ∀ i, Measurable (H i))
    (hlaw : ∀ i, P.map (H i) = interaction ν (π i) m) {k : Ω → ι}
    (hI : ∀ ω i, avgReward (H i ω) ≤ avgReward (H (k ω) ω)) (j : ι) :
    ∫⁻ ω, ENNReal.ofReal (avgRegret ν (H (k ω) ω)) ∂P ≤
      ENNReal.ofReal (∫ ω, avgRegret ν (H j ω) ∂P +
        Real.sqrt (Real.log (Fintype.card ι) / (2 * m))) := by
  classical
  have hne : Nonempty ι := ⟨j⟩
  set N := Fintype.card ι with hNdef
  -- the regrets are measurable and lie in `[0, 1]`
  have hR : ∀ i, Measurable fun ω ↦ avgRegret ν (H i ω) := fun i ↦
    (measurable_const.sub (measurable_avgPayoff ν m)).comp (hH i)
  have hRmem : ∀ i ω, 0 ≤ avgRegret ν (H i ω) ∧ avgRegret ν (H i ω) ≤ 1 := fun i ω ↦ by
    have h1 := avgPayoff_mem ν (H i ω)
    have h2 := (bestMeanPayoff_mem_Icc ν).2
    exact ⟨sub_nonneg.2 h1.2, by simp only [avgRegret]; linarith [h1.1]⟩
  have hRint : ∀ i, Integrable (fun ω ↦ avgRegret ν (H i ω)) P := fun i ↦
    Integrable.of_bound (hR i).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hRmem i ω).1]; exact (hRmem i ω).2)
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · -- with no evaluation all the regrets are equal
    have e : ∀ i ω, avgRegret ν (H i ω) = bestMeanPayoff ν := fun i ω ↦ by
      simp [avgRegret, avgPayoff]
    simp only [e, integral_const, probReal_univ, one_smul, lintegral_const, measure_univ,
      mul_one]
    exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (Real.sqrt_nonneg _))
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  -- the errors of the average rewards and their largest value
  set D : ι → Ω → ℝ := fun i ω ↦ avgReward (H i ω) - avgPayoff ν (H i ω) with hD
  set M : Ω → ℝ := fun ω ↦ Finset.univ.sup' Finset.univ_nonempty fun i ↦ D i ω with hMdef
  have hDm : ∀ i, Measurable (D i) := fun i ↦
    ((measurable_avgReward m).sub (measurable_avgPayoff ν m)).comp (hH i)
  have hDb : ∀ i ω, |D i ω| ≤ 1 := fun i ω ↦ by
    have h1 := avgReward_mem_Icc (H i ω)
    have h2 := avgPayoff_mem ν (H i ω)
    have h3 := (bestMeanPayoff_mem_Icc ν).2
    rw [abs_le]
    constructor <;> linarith [h2.1, h2.2]
  have hMm : Measurable M := by
    have hM' : M = Finset.univ.sup' Finset.univ_nonempty D :=
      funext fun ω ↦ (Finset.sup'_apply _ _ _).symm
    rw [hM']
    exact Finset.measurable_sup' _ fun i _ ↦ hDm i
  have hMb : ∀ ω, |M ω| ≤ 1 := fun ω ↦ by
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty fun i ↦ D i ω
    rw [hMdef]
    dsimp only
    rw [hi]
    exact hDb i ω
  have hDint : ∀ i, Integrable (D i) P := fun i ↦
    Integrable.of_bound (hDm i).aestronglyMeasurable 1 (ae_of_all _ (hDb i))
  have hMint : Integrable M P :=
    Integrable.of_bound hMm.aestronglyMeasurable 1 (ae_of_all _ hMb)
  -- the error of the average reward of `j` has mean `0`
  have hD0 : ∫ ω, D j ω ∂P = 0 := by
    have hf : (fun η : History X m ↦ avgReward η - avgPayoff ν η) =
        fun η ↦ selectedSum ν (fun s ↦ (Set.univ : Set (History X s))) η / m := by
      funext η
      rw [selectedSum_univ]
      field_simp
    have := integral_map (μ := P) (hH j).aemeasurable
      (f := fun η : History X m ↦ avgReward η - avgPayoff ν η)
      ((measurable_avgReward m).sub (measurable_avgPayoff ν m)).aestronglyMeasurable
    rw [hlaw j, hf, integral_div, integral_selectedSum_univ, zero_div] at this
    exact this.symm
  -- the largest error is small on average
  have hMbound : ∀ l : ℝ, 0 < l → ∫ ω, M ω ∂P ≤ Real.log N / l + l * (1 / (8 * m)) := by
    intro l hl
    have hexpM : Integrable (fun ω ↦ Real.exp (l * M ω)) P :=
      Integrable.of_bound (Real.measurable_exp.comp (hMm.const_mul l)).aestronglyMeasurable
        (Real.exp |l|) (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
          calc l * M ω ≤ |l * M ω| := le_abs_self _
            _ = |l| * |M ω| := abs_mul _ _
            _ ≤ |l| * 1 := mul_le_mul_of_nonneg_left (hMb ω) (abs_nonneg _)
            _ = |l| := mul_one _)
    have hjensen : Real.exp (∫ ω, l * M ω ∂P) ≤ ∫ ω, Real.exp (l * M ω) ∂P :=
      ConvexOn.map_integral_le (μ := P) (f := fun ω ↦ l * M ω) convexOn_exp
        Real.continuous_exp.continuousOn isClosed_univ (ae_of_all _ fun _ ↦ Set.mem_univ _)
        (hMint.const_mul l) hexpM
    have hexpint : ∀ i, Integrable (fun ω ↦ Real.exp (l * D i ω)) P := fun i ↦
      Integrable.of_bound (Real.measurable_exp.comp ((hDm i).const_mul l)).aestronglyMeasurable
        (Real.exp |l|) (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
          calc l * D i ω ≤ |l * D i ω| := le_abs_self _
            _ = |l| * |D i ω| := abs_mul _ _
            _ ≤ |l| * 1 := mul_le_mul_of_nonneg_left (hDb i ω) (abs_nonneg _)
            _ = |l| := mul_one _)
    have hle : ∀ ω, Real.exp (l * M ω) ≤ ∑ i, Real.exp (l * D i ω) := fun ω ↦ by
      obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty fun i ↦ D i ω
      have : M ω = D i ω := hi
      rw [this]
      exact Finset.single_le_sum (f := fun i ↦ Real.exp (l * D i ω))
        (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ i)
    have heach : ∀ i, ∫ ω, Real.exp (l * D i ω) ∂P ≤ Real.exp (l ^ 2 / (8 * m)) := fun i ↦ by
      have := integral_map (μ := P) (hH i).aemeasurable
        (f := fun η : History X m ↦ Real.exp (l * (avgReward η - avgPayoff ν η)))
        (Real.measurable_exp.comp (((measurable_avgReward m).sub
          (measurable_avgPayoff ν m)).const_mul l)).aestronglyMeasurable
      rw [hlaw i] at this
      rw [← this]
      exact integral_exp_le ν (π i) hm l
    have hsum : Real.exp (l * ∫ ω, M ω ∂P) ≤ N * Real.exp (l ^ 2 / (8 * m)) := by
      rw [← integral_const_mul]
      calc Real.exp (∫ ω, l * M ω ∂P) ≤ ∫ ω, Real.exp (l * M ω) ∂P := hjensen
        _ ≤ ∫ ω, ∑ i, Real.exp (l * D i ω) ∂P :=
          integral_mono hexpM (integrable_finsetSum _ fun i _ ↦ hexpint i) hle
        _ = ∑ i, ∫ ω, Real.exp (l * D i ω) ∂P := integral_finsetSum _ fun i _ ↦ hexpint i
        _ ≤ ∑ _i : ι, Real.exp (l ^ 2 / (8 * m)) := Finset.sum_le_sum fun i _ ↦ heach i
        _ = N * Real.exp (l ^ 2 / (8 * m)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hN : (0 : ℝ) < N := Nat.cast_pos.2 Fintype.card_pos
    have hlog := (Real.le_log_iff_exp_le (by positivity)).2 hsum
    rw [Real.log_mul hN.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
    rw [div_add' _ _ _ hl.ne', le_div_iff₀ hl]
    have : l * (1 / (8 * m)) * l = l ^ 2 / (8 * m) := by ring
    nlinarith
  have hMle : ∫ ω, M ω ∂P ≤ Real.sqrt (Real.log N / (2 * m)) := by
    have h := Rademacher.le_two_mul_sqrt_of_forall (Real.log_natCast_nonneg N) (by positivity)
      hMbound
    have e : 2 * Real.sqrt (Real.log N * (1 / (8 * m))) = Real.sqrt (Real.log N / (2 * m)) := by
      have h4 : Real.log N / (2 * m) = 2 ^ 2 * (Real.log N * (1 / (8 * m))) := by
        field_simp
        ring
      rw [h4, Real.sqrt_mul (show (0 : ℝ) ≤ 2 ^ 2 by norm_num) (Real.log N * (1 / (8 * m))),
        Real.sqrt_sq (show (0 : ℝ) ≤ 2 by norm_num)]
    linarith
  -- the pointwise bound, and integration
  have hpt : ∀ ω, avgRegret ν (H (k ω) ω) ≤ avgRegret ν (H j ω) - D j ω + M ω := fun ω ↦ by
    have h1 := (avgRegret_le_add ν (fun i ↦ H i ω) (hI ω)).1 j
    have h2 : D (k ω) ω ≤ M ω := Finset.le_sup' (fun i ↦ D i ω) (Finset.mem_univ _)
    simp only [hD] at h2 ⊢
    linarith
  have hgint : Integrable (fun ω ↦ avgRegret ν (H j ω) - D j ω + M ω) P :=
    ((hRint j).sub (hDint j)).add hMint
  have hgnn : ∀ ω, 0 ≤ avgRegret ν (H j ω) - D j ω + M ω := fun ω ↦ by
    have h1 := hpt ω
    have h2 : 0 ≤ avgRegret ν (H (k ω) ω) := by
      have := avgPayoff_mem ν (H (k ω) ω)
      exact sub_nonneg.2 this.2
    linarith
  calc ∫⁻ ω, ENNReal.ofReal (avgRegret ν (H (k ω) ω)) ∂P
      ≤ ∫⁻ ω, ENNReal.ofReal (avgRegret ν (H j ω) - D j ω + M ω) ∂P :=
        lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal (hpt ω)
    _ = ENNReal.ofReal (∫ ω, avgRegret ν (H j ω) - D j ω + M ω ∂P) :=
        (ofReal_integral_eq_lintegral_ofReal hgint (ae_of_all _ hgnn)).symm
    _ ≤ _ := by
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : ∫ ω, (avgRegret ν (H j ω) - D j ω + M ω) ∂P =
          ∫ ω, (avgRegret ν (H j ω) - D j ω) ∂P + ∫ ω, M ω ∂P :=
        integral_add ((hRint j).sub (hDint j)) hMint
      have h2 : ∫ ω, (avgRegret ν (H j ω) - D j ω) ∂P =
          ∫ ω, avgRegret ν (H j ω) ∂P - ∫ ω, D j ω ∂P := integral_sub (hRint j) (hDint j)
      rw [h1, h2, hD0]
      linarith

end Cslib.MachineLearning.OptimisticOptimization
