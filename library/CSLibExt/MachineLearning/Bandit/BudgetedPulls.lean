/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Bandit.CanonicalModel
public import Mathlib.Probability.ConditionalExpectation
public import Mathlib.Probability.Process.Filtration

/-!
# Pulling arms with a budget

Every pull of an arm costs something, and the total cost is limited by a budget `B ≥ 0`. With
known laws, nonnegative costs, a nonnegative best ratio of mean reward to cost and enough rounds to
spend the budget, pulling only the arm with the best ratio is optimal up to the largest mean reward
of one pull.

The bandit model is the canonical one: a stochastic bandit with `k` arms, whose reward laws have
finite means `μ i`, played for `n` rounds by a policy that draws each arm from the past rounds. A
pull of arm `i` costs `c i`. With the budget `B`, the round `t` is played only if the pulls before
it cost less than `B`: the last pull starts while the budget is not yet spent, and may exceed it.

* General form: on a finite measure space with a filtration, if the reward `r t` and the cost
  `c t` of every pull are integrable and the conditional mean of `r t` given the information
  before the pull is at most `ρ` times that of `c t`, then for every number of pulls `τ ≤ n`
  decided from the information before each pull, the expected total reward of the first `τ` pulls
  is at most `ρ` times their expected total cost.
* If `μ i ≤ ρ c i` for every arm, every policy collects in expectation at most `ρ` times its
  expected cost. If `0 ≤ c i ≤ c_max` for every arm and `B ≥ 0`, the expected cost is at most
  `B + c_max`. If `ρ ≥ 0`, `B ≥ 0`, `0 ≤ c i` and `μ i ≤ ρ c i` for every arm, and `M ≥ 0` is at
  least every mean, the expected reward is at most `ρ B + M`: the pulls before the last one cost
  less than `B`, and the last one adds at most `M`.
* If `μ i = ρ c i`, the policy that pulls only the arm `i` collects in expectation `ρ` times its
  expected cost. When the rounds suffice to spend the budget, `B ≤ n c i`, this cost is at least
  `B`; for `ρ ≥ 0` the policy then collects at least `ρ B`, and when also `B ≥ 0`, `0 ≤ c j` and
  `μ j ≤ ρ c j` for every arm, and `M ≥ 0` is at least every mean, every policy collects at most
  its reward plus `M`.
* With means `1`, `1/2`, `1/20` and costs `4`, `1`, `1/2`, the budget `4 m` and `n ≥ 8 m` rounds,
  pulling only the first, second or third arm collects `m`, `2 m` or `2 m / 5`, and every policy
  collects at most `2 m + 1`.

## Statements

* `integral_sum_range_le_mul`: the general form for random rewards and costs.
* `integral_budgetedReward_le`: the upper bound for every policy.
* `integral_budgetedReward_armPolicy`: one arm is enough.
* `budgeted_three_arms`: neither the arm of best reward nor the cheapest arm.

## References

* L. Tran-Thanh, A. Chapman, A. Rogers and N. R. Jennings, *Knapsack Based Optimal Policies for
  Budget-Limited Multi-Armed Bandits*, Proceedings of the Twenty-Sixth AAAI Conference on
  Artificial Intelligence, 2012 (not read; unverified).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset

namespace Cslib.MachineLearning.Bandit.BudgetedPulls

/-- **If every pull has a conditional mean reward at most $\rho$ times its conditional mean cost,
the expected reward up to a bounded stopping rule is at most $\rho$ times the expected cost.** Let
$\mu$ be a finite measure on $\Omega$ with a filtration $(\mathcal F_t)$, where $\mathcal F_t$ is
the information before the pull $t$, let $r_t$ and $c_t$ be integrable real random variables, the
reward and the cost of the pull $t$, and let $\rho$ be a real number with
$E[r_t \mid \mathcal F_t] \le \rho\, E[c_t \mid \mathcal F_t]$ almost everywhere for every $t$. Let
$\tau \le n$ be a random number of pulls such that the event $\{\tau > t\}$ belongs to
$\mathcal F_t$ for every $t$. Then
$E\bigl[\sum_{t < \tau} r_t\bigr] \le \rho\, E\bigl[\sum_{t < \tau} c_t\bigr]$.

Source: derived here. Background: L. Tran-Thanh, A. Chapman, A. Rogers and N. R. Jennings,
*Knapsack Based Optimal Policies for Budget-Limited Multi-Armed Bandits*, Proceedings of the
Twenty-Sixth AAAI Conference on Artificial Intelligence, 2012 (not read; unverified). -/
theorem integral_sum_range_le_mul {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] (ℱ : Filtration ℕ mΩ) {r c : ℕ → Ω → ℝ} {ρ : ℝ}
    (hr : ∀ t, Integrable (r t) μ) (hc : ∀ t, Integrable (c t) μ)
    (hmean : ∀ t, μ[r t | ℱ t] ≤ᵐ[μ] fun ω ↦ ρ * μ[c t | ℱ t] ω) {τ : Ω → ℕ} {n : ℕ}
    (hτ : ∀ t, MeasurableSet[ℱ t] {ω | t < τ ω}) (hτn : ∀ ω, τ ω ≤ n) :
    ∫ ω, ∑ t ∈ range (τ ω), r t ω ∂μ ≤ ρ * ∫ ω, ∑ t ∈ range (τ ω), c t ω ∂μ := by
  have hA : ∀ t, MeasurableSet {ω | t < τ ω} := fun t ↦ ℱ.le t _ (hτ t)
  -- The sum up to the stopping rule is a sum up to `n` of the terms of the pulls that are made.
  have hsum : ∀ (f : ℕ → Ω → ℝ) ω,
      ∑ t ∈ range (τ ω), f t ω = ∑ t ∈ range n, {ω | t < τ ω}.indicator (f t) ω := by
    intro f ω
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]
    rw [← Finset.sum_filter]
    congr 1
    ext t
    simp only [mem_filter, mem_range]
    have := hτn ω
    constructor
    · intro h; exact ⟨by omega, h⟩
    · intro h; exact h.2
  simp_rw [hsum]
  rw [integral_finsetSum _ fun t _ ↦ (hr t).indicator (hA t),
    integral_finsetSum _ fun t _ ↦ (hc t).indicator (hA t), Finset.mul_sum]
  refine Finset.sum_le_sum fun t _ ↦ ?_
  -- On the event that pull `t` is made, the reward is compared through the conditional means.
  rw [integral_indicator (hA t), integral_indicator (hA t),
    ← setIntegral_condExp (ℱ.le t) (hr t) (hτ t), ← setIntegral_condExp (ℱ.le t) (hc t) (hτ t),
    ← integral_const_mul]
  exact setIntegral_mono_ae integrable_condExp.integrableOn
    (integrable_condExp.const_mul ρ).integrableOn (hmean t)

variable {k : ℕ}

-- The total cost of the pulls before the round `t` of a history, a pull of arm `i` costing `c i`.
@[nolint docBlame]
def costBefore (c : Fin k → ℝ) {n : ℕ} (h : History k n) (t : Fin n) : ℝ :=
  ∑ s ∈ Iio t, c (h s).1

-- The reward collected with the budget `B`: the round `t` is played only if the pulls before it
-- cost less than `B`.
@[nolint docBlame]
noncomputable def budgetedReward (c : Fin k → ℝ) (B : ℝ) {n : ℕ} (h : History k n) : ℝ :=
  ∑ t, if costBefore c h t < B then (h t).2 else 0

-- The cost spent with the budget `B`.
@[nolint docBlame]
noncomputable def budgetedCost (c : Fin k → ℝ) (B : ℝ) {n : ℕ} (h : History k n) : ℝ :=
  ∑ t, if costBefore c h t < B then c (h t).1 else 0

-- The policy that pulls the arm `i` in every round.
@[nolint docBlame]
noncomputable def armPolicy (i : Fin k) : Policy k where
  kernel _ := Kernel.const _ (Measure.dirac i)
  isMarkovKernel_kernel _ := inferInstance

-- The cost before a round depends only on the arms of the history before that round.
private theorem costBefore_eq_take (c : Fin k → ℝ) {n : ℕ} (h : History k n) (t : Fin n) :
    costBefore c h t = ∑ s : Fin t, c ((Fin.take t t.isLt.le h) s).1 := by
  unfold costBefore
  refine Finset.sum_bij' (fun s hs ↦ ⟨s, Fin.lt_def.1 (Finset.mem_Iio.1 hs)⟩)
    (fun s _ ↦ Fin.castLE t.isLt.le s)
    (fun _ _ ↦ Finset.mem_univ _) (fun s _ ↦ Finset.mem_Iio.2 s.isLt) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) fun _ _ ↦ rfl

-- In every round, a bounded measurable function of the history before the round and of the arm
-- chosen, times the reward, has the expectation of that function times the mean of the arm.
private theorem integral_mul_reward (ν : StochasticBandit k) (hν : ν.HasFiniteMeans)
    (π : Policy k) {n : ℕ} (t : Fin n) {g : History k t × Fin k → ℝ} (hg : Measurable g) {C : ℝ}
    (hgC : ∀ p, |g p| ≤ C) :
    ∫ h, g (Fin.take t t.isLt.le h, (h t).1) * (h t).2 ∂canonicalLaw ν π n =
      ∫ h, g (Fin.take t t.isLt.le h, (h t).1) * ν.mean (h t).1 ∂canonicalLaw ν π n := by
  have hφ := History.measurable_take_action_reward (k := k) t
  have hF : Measurable (fun p : (History k t × Fin k) × ℝ ↦ g p.1 * p.2) :=
    (hg.comp measurable_fst).mul measurable_snd
  have hint : Integrable (fun h ↦ g (Fin.take t t.isLt.le h, (h t).1) * (h t).2)
      (canonicalLaw ν π n) :=
    (integrable_reward ν π hν t).bdd_mul
      (hg.comp (History.measurable_take_action t)).aestronglyMeasurable
      (ae_of_all _ fun h ↦ by rw [Real.norm_eq_abs]; exact hgC _)
  have hint' : Integrable (fun p : (History k t × Fin k) × ℝ ↦ g p.1 * p.2)
      ((canonicalLaw ν π n).map (fun h ↦ ((Fin.take t t.isLt.le h, (h t).1), (h t).2))) :=
    (integrable_map_measure hF.aestronglyMeasurable hφ.aemeasurable).2 hint
  rw [map_take_action_reward_canonicalLaw] at hint'
  have hG : Measurable (fun q : History k t × Fin k ↦ g q * ν.mean q.2) :=
    hg.mul ((measurable_of_countable ν.mean).comp measurable_snd)
  calc ∫ h, g (Fin.take t t.isLt.le h, (h t).1) * (h t).2 ∂canonicalLaw ν π n
      = ∫ p, g p.1 * p.2 ∂(canonicalLaw ν π n).map
          (fun h ↦ ((Fin.take t t.isLt.le h, (h t).1), (h t).2)) :=
        (integral_map hφ.aemeasurable hF.aestronglyMeasurable).symm
    _ = ∫ p, g p.1 * p.2 ∂(canonicalLaw ν π t ⊗ₘ π.kernel t) ⊗ₘ ν.rewardKernel t := by
        rw [map_take_action_reward_canonicalLaw]
    _ = ∫ q, ∫ y, g q * y ∂ν.rewardKernel t q ∂(canonicalLaw ν π t ⊗ₘ π.kernel t) :=
        Measure.integral_compProd hint'
    _ = ∫ q, g q * ν.mean q.2 ∂(canonicalLaw ν π t ⊗ₘ π.kernel t) := by
        congr 1
        funext q
        rw [integral_const_mul, StochasticBandit.rewardKernel_apply]
        rfl
    _ = ∫ q, g q * ν.mean q.2 ∂(canonicalLaw ν π n).map
          (fun h ↦ (Fin.take t t.isLt.le h, (h t).1)) := by
        rw [map_take_action_canonicalLaw]
    _ = ∫ h, g (Fin.take t t.isLt.le h, (h t).1) * ν.mean (h t).1 ∂canonicalLaw ν π n :=
        integral_map (History.measurable_take_action t).aemeasurable hG.aestronglyMeasurable

-- The cost before a round is a measurable function of the history.
private theorem measurable_costBefore (c : Fin k → ℝ) {n : ℕ} (t : Fin n) :
    Measurable (fun h : History k n ↦ costBefore c h t) :=
  Finset.measurable_sum _ fun s _ ↦ (measurable_of_countable c).comp (measurable_pi_apply s).fst

-- A function of the arm of a round, counted only while the budget lasts, is integrable.
private theorem integrable_ite_action (c : Fin k → ℝ) (B : ℝ) {n : ℕ} (μ : Measure (History k n))
    [IsFiniteMeasure μ] (f : Fin k → ℝ) (t : Fin n) :
    Integrable (fun h ↦ if costBefore c h t < B then f (h t).1 else 0) μ := by
  refine Integrable.of_bound (C := ∑ i, |f i|) ?_ (ae_of_all _ fun h ↦ ?_)
  · exact (Measurable.ite (measurableSet_lt (measurable_costBefore c t) measurable_const)
      ((measurable_of_countable f).comp (measurable_pi_apply t).fst)
      measurable_const).aestronglyMeasurable
  · rw [Real.norm_eq_abs]
    split_ifs
    · exact Finset.single_le_sum (f := fun i ↦ |f i|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_univ _)
    · simpa using Finset.sum_nonneg fun i (_ : i ∈ univ) ↦ abs_nonneg (f i)

-- The expected reward with the budget is the expected sum of the means of the arms pulled.
private theorem integral_budgetedReward_eq (ν : StochasticBandit k) (hν : ν.HasFiniteMeans)
    (π : Policy k) (n : ℕ) (c : Fin k → ℝ) (B : ℝ) :
    ∫ h, budgetedReward c B h ∂canonicalLaw ν π n =
      ∫ h, ∑ t, (if costBefore c h t < B then ν.mean (h t).1 else 0) ∂canonicalLaw ν π n := by
  -- The indicator that the round `t` is played, as a function of the earlier history.
  set g : (t : Fin n) → History k t × Fin k → ℝ :=
    fun t q ↦ if ∑ s : Fin t, c (q.1 s).1 < B then 1 else 0 with hgdef
  have hg : ∀ t, Measurable (g t) := fun t ↦
    Measurable.ite (measurableSet_lt (Finset.measurable_sum _ fun s _ ↦
      (measurable_of_countable c).comp (((measurable_pi_apply s).comp measurable_fst).fst))
      measurable_const) measurable_const measurable_const
  have hgC : ∀ t q, |g t q| ≤ 1 := fun t q ↦ by
    simp only [hgdef]; split_ifs <;> norm_num
  have hite : ∀ (h : History k n) t (x : ℝ),
      (if costBefore c h t < B then x else 0) = g t (Fin.take t t.isLt.le h, (h t).1) * x :=
    fun h t x ↦ by rw [costBefore_eq_take]; simp only [hgdef]; split_ifs <;> simp
  have hint : ∀ t, Integrable (fun h ↦ g t (Fin.take t t.isLt.le h, (h t).1) * (h t).2)
      (canonicalLaw ν π n) := fun t ↦
    (integrable_reward ν π hν t).bdd_mul
      ((hg t).comp (History.measurable_take_action t)).aestronglyMeasurable
      (ae_of_all _ fun h ↦ by rw [Real.norm_eq_abs]; exact hgC _ _)
  have hint2 : ∀ t, Integrable (fun h ↦ g t (Fin.take t t.isLt.le h, (h t).1) * ν.mean (h t).1)
      (canonicalLaw ν π n) := fun t ↦
    (integrable_mean_action ν (canonicalLaw ν π n) t).bdd_mul
      ((hg t).comp (History.measurable_take_action t)).aestronglyMeasurable
      (ae_of_all _ fun h ↦ by rw [Real.norm_eq_abs]; exact hgC _ _)
  simp only [budgetedReward, hite]
  rw [integral_finsetSum _ fun t _ ↦ hint t, integral_finsetSum _ fun t _ ↦ hint2 t]
  exact Finset.sum_congr rfl fun t _ ↦ integral_mul_reward ν hν π t (hg t) (hgC t)

-- The cost spent with the budget exceeds the budget by at most the cost of one pull.
private theorem budgetedCost_le (c : Fin k → ℝ) {B cmax : ℝ} (hc : ∀ i, 0 ≤ c i)
    (hcmax : ∀ i, c i ≤ cmax) (hB : 0 ≤ B) (hcmax0 : 0 ≤ cmax) {n : ℕ} (h : History k n) :
    budgetedCost c B h ≤ B + cmax := by
  unfold budgetedCost
  rw [← Finset.sum_filter]
  set T := univ.filter fun t : Fin n ↦ costBefore c h t < B with hT
  rcases T.eq_empty_or_nonempty with hE | hne
  · rw [hE, Finset.sum_empty]; linarith
  -- The last round played: the rounds played come before it, and it starts below the budget.
  set t₀ := T.max' hne
  have ht₀ : costBefore c h t₀ < B := (Finset.mem_filter.1 (T.max'_mem hne)).2
  have hsub : T ⊆ insert t₀ (Iio t₀) := fun t ht ↦ by
    rcases (T.le_max' t ht).lt_or_eq with h' | h'
    · exact Finset.mem_insert_of_mem (Finset.mem_Iio.2 h')
    · exact h' ▸ Finset.mem_insert_self _ _
  calc ∑ t ∈ T, c (h t).1 ≤ ∑ t ∈ insert t₀ (Iio t₀), c (h t).1 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ hc _
    _ = c (h t₀).1 + costBefore c h t₀ :=
        Finset.sum_insert (fun hm ↦ lt_irrefl _ (Finset.mem_Iio.1 hm))
    _ ≤ B + cmax := by linarith [hcmax (h t₀).1]

-- The means of the arms pulled with the budget sum to at most `ρ B + M`: the pulls before the last
-- one cost less than `B`, and the mean of the last one is at most `M`.
private theorem sum_mean_le (μ c : Fin k → ℝ) {ρ B M : ℝ} (hρ : 0 ≤ ρ) (hB : 0 ≤ B)
    (hc : ∀ i, 0 ≤ c i) (hμc : ∀ i, μ i ≤ ρ * c i) (hM : 0 ≤ M) (hμM : ∀ i, μ i ≤ M) {n : ℕ}
    (h : History k n) :
    ∑ t, (if costBefore c h t < B then μ (h t).1 else 0) ≤ ρ * B + M := by
  rw [← Finset.sum_filter]
  set T := univ.filter fun t : Fin n ↦ costBefore c h t < B with hT
  rcases T.eq_empty_or_nonempty with hE | hne
  · rw [hE, Finset.sum_empty]; positivity
  -- The last round played: the other rounds played come before it, and it starts below the
  -- budget.
  set t₀ := T.max' hne
  have ht₀ : costBefore c h t₀ < B := (Finset.mem_filter.1 (T.max'_mem hne)).2
  have hsub : T.erase t₀ ⊆ Iio t₀ := fun t ht ↦ Finset.mem_Iio.2
    (lt_of_le_of_ne (T.le_max' t (Finset.mem_of_mem_erase ht)) (Finset.ne_of_mem_erase ht))
  calc ∑ t ∈ T, μ (h t).1 = μ (h t₀).1 + ∑ t ∈ T.erase t₀, μ (h t).1 :=
        (Finset.add_sum_erase T _ (T.max'_mem hne)).symm
    _ ≤ M + ∑ t ∈ Iio t₀, ρ * c (h t).1 := by
        refine add_le_add (hμM _) ((Finset.sum_le_sum fun t _ ↦ hμc _).trans ?_)
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ mul_nonneg hρ (hc _)
    _ = M + ρ * costBefore c h t₀ := by rw [costBefore, Finset.mul_sum]
    _ ≤ ρ * B + M := by nlinarith

/-- **With a budget $B$, every policy collects in expectation at most $\rho$ times its expected cost
when no arm has a mean above $\rho$ times its cost, spends at most $B + c_{\max}$ when $B \ge 0$ and
the costs lie in $[0, c_{\max}]$, and collects at most $\rho B + M$ when $\rho \ge 0$, $B \ge 0$,
the costs are nonnegative, no arm has a mean above $\rho$ times its cost and every mean is at most
$M \ge 0$.** Consider a stochastic bandit with $k$ arms whose reward laws have finite means $\mu_i$,
played for $n$ rounds by a policy that draws each arm from the past rounds. A pull of arm $i$ costs
$c_i$, and with the budget $B$ the round $t$ is played only if the pulls before it cost less than
$B$, so that the last pull may exceed the budget. Let $\rho$ and $B$ be real numbers. Then for every
policy:

1. if $\mu_i \le \rho c_i$ for every arm $i$, the expected total reward is at most $\rho$ times the
   expected total cost;
2. for every real number $c_{\max}$, if $0 \le c_i \le c_{\max}$ for every arm $i$ and $B \ge 0$,
   the expected total cost is at most $B + c_{\max}$;
3. for every real number $M \ge 0$, if $\rho \ge 0$, $B \ge 0$, and $0 \le c_i$,
   $\mu_i \le \rho c_i$ and $\mu_i \le M$ for every arm $i$, the expected total reward is at most
   $\rho B + M$.

Source: derived here. Background: L. Tran-Thanh, A. Chapman, A. Rogers and N. R. Jennings,
*Knapsack Based Optimal Policies for Budget-Limited Multi-Armed Bandits*, Proceedings of the
Twenty-Sixth AAAI Conference on Artificial Intelligence, 2012 (not read; unverified). -/
theorem integral_budgetedReward_le (ν : StochasticBandit k) (hν : ν.HasFiniteMeans)
    (π : Policy k) (n : ℕ) (c : Fin k → ℝ) (ρ B : ℝ) :
    ((∀ i, ν.mean i ≤ ρ * c i) → ∫ h, budgetedReward c B h ∂canonicalLaw ν π n ≤
        ρ * ∫ h, budgetedCost c B h ∂canonicalLaw ν π n) ∧
      (∀ cmax : ℝ, (∀ i, 0 ≤ c i) → (∀ i, c i ≤ cmax) → 0 ≤ B →
        ∫ h, budgetedCost c B h ∂canonicalLaw ν π n ≤ B + cmax) ∧
      ∀ M : ℝ, 0 ≤ ρ → 0 ≤ B → (∀ i, 0 ≤ c i) → (∀ i, ν.mean i ≤ ρ * c i) → 0 ≤ M →
        (∀ i, ν.mean i ≤ M) → ∫ h, budgetedReward c B h ∂canonicalLaw ν π n ≤ ρ * B + M := by
  have h1 : (∀ i, ν.mean i ≤ ρ * c i) → ∫ h, budgetedReward c B h ∂canonicalLaw ν π n ≤
      ρ * ∫ h, budgetedCost c B h ∂canonicalLaw ν π n := by
    intro hρ
    simp only [budgetedCost]
    rw [integral_budgetedReward_eq ν hν π n c B, integral_finsetSum _ fun t _ ↦
      integrable_ite_action c B _ _ t, integral_finsetSum _ fun t _ ↦
      integrable_ite_action c B _ _ t, Finset.mul_sum]
    refine Finset.sum_le_sum fun t _ ↦ ?_
    rw [← integral_const_mul]
    refine integral_mono (integrable_ite_action c B _ _ t)
      ((integrable_ite_action c B _ _ t).const_mul ρ) fun h ↦ ?_
    simp only
    split_ifs
    · exact hρ _
    · simp
  refine ⟨h1, fun cmax hc hcmax hB ↦ ?_, fun M hρ hB hc hμc hM hμM ↦ ?_⟩
  · have hk : Nonempty (Fin k) := nonempty_of_isProbabilityMeasure (π.kernel 0 default)
    have hcmax0 : 0 ≤ cmax := (hc (Classical.arbitrary _)).trans (hcmax _)
    have hint : Integrable (fun h ↦ budgetedCost c B h) (canonicalLaw ν π n) :=
      integrable_finsetSum _ fun t _ ↦ integrable_ite_action c B _ _ t
    calc ∫ h, budgetedCost c B h ∂canonicalLaw ν π n ≤ ∫ _, (B + cmax) ∂canonicalLaw ν π n :=
          integral_mono hint (integrable_const _) fun h ↦ budgetedCost_le c hc hcmax hB hcmax0 h
      _ = B + cmax := by simp
  · rw [integral_budgetedReward_eq ν hν π n c B]
    calc ∫ h, ∑ t, (if costBefore c h t < B then ν.mean (h t).1 else 0) ∂canonicalLaw ν π n
        ≤ ∫ _, (ρ * B + M) ∂canonicalLaw ν π n :=
          integral_mono (integrable_finsetSum _ fun t _ ↦ integrable_ite_action c B _ _ t)
            (integrable_const _) fun h ↦ sum_mean_le ν.mean c hρ hB hc hμc hM hμM h
      _ = ρ * B + M := by simp

-- Under the policy that always pulls the arm `i`, every round pulls `i` almost surely.
private theorem ae_armPolicy (ν : StochasticBandit k) (i : Fin k) (n : ℕ) :
    ∀ᵐ h ∂canonicalLaw ν (armPolicy i) n, ∀ t, (h t).1 = i := by
  rw [ae_all_iff]
  intro t
  have hset : MeasurableSet {p : History k t × Fin k | p.2 ≠ i} :=
    measurable_snd (measurableSet_singleton i).compl
  rw [ae_iff]
  have e : canonicalLaw ν (armPolicy i) n {h | ¬ (h t).1 = i} =
      ((canonicalLaw ν (armPolicy i) n).map (fun h ↦ (Fin.take t t.isLt.le h, (h t).1)))
        {p | p.2 ≠ i} := by
    rw [Measure.map_apply (History.measurable_take_action t) hset]
    rfl
  rw [e, map_take_action_canonicalLaw]
  change (canonicalLaw ν (armPolicy i) t ⊗ₘ Kernel.const _ (Measure.dirac i)) {p | p.2 ≠ i} = 0
  rw [Measure.compProd_const, show {p : History k t × Fin k | p.2 ≠ i} = Set.univ ×ˢ {i}ᶜ by
    ext p; simp, Measure.prod_prod]
  simp

-- Under the policy that always pulls the arm `i`, the expected reward and cost with the budget
-- are those of the rounds `t` with `t c_i < B`.
private theorem integral_armPolicy (ν : StochasticBandit k) (hν : ν.HasFiniteMeans) (n : ℕ)
    (c : Fin k → ℝ) (B : ℝ) (i : Fin k) :
    ∫ h, budgetedReward c B h ∂canonicalLaw ν (armPolicy i) n =
        ∑ t ∈ range n, (if (t : ℝ) * c i < B then ν.mean i else 0) ∧
      ∫ h, budgetedCost c B h ∂canonicalLaw ν (armPolicy i) n =
        ∑ t ∈ range n, (if (t : ℝ) * c i < B then c i else 0) := by
  have hcb : ∀ h : History k n, (∀ t, (h t).1 = i) → ∀ t, costBefore c h t = (t : ℕ) * c i := by
    intro h hh t
    simp only [costBefore, hh, Finset.sum_const, Fin.card_Iio, nsmul_eq_mul]
  constructor
  · rw [integral_budgetedReward_eq ν hν _ n c B, integral_congr_ae (g := fun _ ↦
      ∑ t : Fin n, if ((t : ℕ) : ℝ) * c i < B then ν.mean i else 0) ?_]
    · rw [integral_const, probReal_univ, one_smul,
        Fin.sum_univ_eq_sum_range (fun t ↦ if (t : ℝ) * c i < B then ν.mean i else 0)]
    · filter_upwards [ae_armPolicy ν i n] with h hh
      exact Finset.sum_congr rfl fun t _ ↦ by rw [hcb h hh t, hh t]
  · rw [integral_congr_ae (g := fun _ ↦
      ∑ t : Fin n, if ((t : ℕ) : ℝ) * c i < B then c i else 0) ?_]
    · rw [integral_const, probReal_univ, one_smul,
        Fin.sum_univ_eq_sum_range (fun t ↦ if (t : ℝ) * c i < B then c i else 0)]
    · filter_upwards [ae_armPolicy ν i n] with h hh
      exact Finset.sum_congr rfl fun t _ ↦ by rw [hcb h hh t, hh t]

-- With one arm of cost `a`, the cost spent with the budget `B` is at least the smaller of the
-- cost of all the rounds and the budget.
private theorem min_le_sum_ite (a B : ℝ) (n : ℕ) :
    min (n * a) B ≤ ∑ t ∈ range n, if (t : ℝ) * a < B then a else 0 := by
  induction n with
  | zero => simp only [Nat.cast_zero, zero_mul, Finset.range_zero, Finset.sum_empty]; exact
      min_le_left _ _
  | succ n ih =>
    rw [Finset.sum_range_succ]
    push_cast
    by_cases hn : (n : ℝ) * a < B
    · rw [ite_eq_left hn]
      rw [min_eq_left hn.le] at ih
      calc min (((n : ℝ) + 1) * a) B ≤ ((n : ℝ) + 1) * a := min_le_left _ _
        _ ≤ _ := by linarith
    · rw [ite_eq_right hn]
      rw [min_eq_right (not_lt.1 hn)] at ih
      calc min (((n : ℝ) + 1) * a) B ≤ B := min_le_right _ _
        _ ≤ _ := by linarith

/-- **Pulling only an arm whose mean is $\rho$ times its cost collects $\rho$ times its expected
cost; when the rounds suffice to spend the budget, this cost is at least the budget, and if moreover
$\rho \ge 0$, $B \ge 0$, the costs are nonnegative, no arm has a larger ratio of mean to cost and
every mean is at most $M \ge 0$, no policy collects more than this policy plus $M$.** Consider a
stochastic bandit with $k$ arms whose reward laws have finite means $\mu_i$, played for $n$ rounds
by a policy that draws each arm from the past rounds. A pull of arm $i$ costs $c_i$, and with the
budget $B$ the round $t$ is played only if the pulls before it cost less than $B$, so that the last
pull may exceed the budget. Let $i$ be an arm and $\rho$ a real number with $\mu_i = \rho c_i$. Then
for the policy that pulls the arm $i$ in every round:

1. the expected total reward is $\rho$ times the expected total cost;
2. if $B \le n c_i$, the expected total cost is at least $B$;
3. if $B \le n c_i$ and $\rho \ge 0$, the expected total reward is at least $\rho B$;
4. for every real number $M \ge 0$, if $B \le n c_i$, $B \ge 0$, $\rho \ge 0$, and $0 \le c_j$,
   $\mu_j \le \rho c_j$ and $\mu_j \le M$ for every arm $j$, then every policy has expected total
   reward at most that of this policy plus $M$.

Source: derived here. Background: L. Tran-Thanh, A. Chapman, A. Rogers and N. R. Jennings,
*Knapsack Based Optimal Policies for Budget-Limited Multi-Armed Bandits*, Proceedings of the
Twenty-Sixth AAAI Conference on Artificial Intelligence, 2012 (not read; unverified). -/
theorem integral_budgetedReward_armPolicy (ν : StochasticBandit k) (hν : ν.HasFiniteMeans)
    (n : ℕ) {c : Fin k → ℝ} {ρ : ℝ} (B : ℝ) {i : Fin k} (hi : ν.mean i = ρ * c i) :
    ∫ h, budgetedReward c B h ∂canonicalLaw ν (armPolicy i) n =
        ρ * ∫ h, budgetedCost c B h ∂canonicalLaw ν (armPolicy i) n ∧
      (B ≤ n * c i → B ≤ ∫ h, budgetedCost c B h ∂canonicalLaw ν (armPolicy i) n ∧
      (0 ≤ ρ → ρ * B ≤ ∫ h, budgetedReward c B h ∂canonicalLaw ν (armPolicy i) n) ∧
      ∀ M : ℝ, 0 ≤ B → 0 ≤ ρ → (∀ j, 0 ≤ c j) → (∀ j, ν.mean j ≤ ρ * c j) → 0 ≤ M →
        (∀ j, ν.mean j ≤ M) → ∀ π : Policy k, ∫ h, budgetedReward c B h ∂canonicalLaw ν π n ≤
          ∫ h, budgetedReward c B h ∂canonicalLaw ν (armPolicy i) n + M) := by
  obtain ⟨hr, hcost⟩ := integral_armPolicy ν hν n c B i
  have h1 : ∫ h, budgetedReward c B h ∂canonicalLaw ν (armPolicy i) n =
      ρ * ∫ h, budgetedCost c B h ∂canonicalLaw ν (armPolicy i) n := by
    rw [hr, hcost, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    split_ifs <;> simp [hi]
  refine ⟨h1, fun hB ↦ ?_⟩
  have h2 : B ≤ ∫ h, budgetedCost c B h ∂canonicalLaw ν (armPolicy i) n := by
    have := min_le_sum_ite (c i) B n
    rwa [min_eq_right hB, ← hcost] at this
  have h3 : 0 ≤ ρ → ρ * B ≤ ∫ h, budgetedReward c B h ∂canonicalLaw ν (armPolicy i) n :=
    fun hρ ↦ by rw [h1]; exact mul_le_mul_of_nonneg_left h2 hρ
  refine ⟨h2, h3, fun M hB0 hρ0 hc hρall hM hμM π ↦ ?_⟩
  have h4 := (integral_budgetedReward_le ν hν π n c ρ B).2.2 M hρ0 hB0 hc hρall hM hμM
  linarith [h3 hρ0]

/-- **With three arms, the arm of best reward per unit of cost collects twice as much as the arm of
best reward and five times as much as the cheapest arm.** Consider a stochastic bandit with three
arms whose reward laws have finite means $1$, $1/2$ and $1/20$, a pull of each arm costing $4$, $1$
and $1/2$, played for $n$ rounds with the budget $4m$, where $m$ is a natural number and $8m \le n$;
the round $t$ is played only if the pulls before it cost less than the budget. Then:

1. the policy that pulls only the first arm has expected total reward $m$;
2. the policy that pulls only the second arm has expected total reward $2m$;
3. the policy that pulls only the third arm has expected total reward $2m/5$;
4. every policy has expected total reward at most $2m + 1$.

Source: derived here. Background: L. Tran-Thanh, A. Chapman, A. Rogers and N. R. Jennings,
*Knapsack Based Optimal Policies for Budget-Limited Multi-Armed Bandits*, Proceedings of the
Twenty-Sixth AAAI Conference on Artificial Intelligence, 2012 (not read; unverified). -/
theorem budgeted_three_arms (ν : StochasticBandit 3) (hν : ν.HasFiniteMeans)
    (hμ : ν.mean = ![1, 1 / 2, 1 / 20]) {m n : ℕ} (hn : 8 * m ≤ n) :
    let c : Fin 3 → ℝ := ![4, 1, 1 / 2]
    ∫ h, budgetedReward c (4 * m) h ∂canonicalLaw ν (armPolicy 0) n = m ∧
      ∫ h, budgetedReward c (4 * m) h ∂canonicalLaw ν (armPolicy 1) n = 2 * m ∧
      ∫ h, budgetedReward c (4 * m) h ∂canonicalLaw ν (armPolicy 2) n = 2 * m / 5 ∧
      ∀ π : Policy 3, ∫ h, budgetedReward c (4 * m) h ∂canonicalLaw ν π n ≤ 2 * m + 1 := by
  intro c
  -- Counting the rounds before `j` among the first `n ≥ j`.
  have hcount : ∀ j : ℕ, j ≤ n → ∀ a : ℝ, ∑ t ∈ range n, (if t < j then a else 0) = j * a := by
    intro j hj a
    rw [← Finset.sum_filter, show (range n).filter (· < j) = range j by
      ext t; simp only [mem_filter, mem_range]; omega]
    simp
  have hm : ∀ i, ν.mean i = ![1, 1 / 2, 1 / 20] i := fun i ↦ by rw [hμ]
  refine ⟨?_, ?_, ?_, fun π ↦ ?_⟩
  · rw [(integral_armPolicy ν hν n c _ 0).1, hm]
    rw [Finset.sum_congr rfl fun (t : ℕ) _ ↦ show (if (t : ℝ) * c 0 < 4 * m then
        (![1, 1 / 2, 1 / 20] : Fin 3 → ℝ) 0 else 0) = if t < m then 1 else 0 by
      have : (t : ℝ) * c 0 < 4 * m ↔ t < m := by
        simp only [c, Matrix.cons_val_zero]
        constructor
        · intro h; exact_mod_cast (by linarith : (t : ℝ) < m)
        · intro h; have : (t : ℝ) < m := by exact_mod_cast h
          linarith
      simp only [this, Matrix.cons_val_zero]]
    rw [hcount m (by omega)]; ring
  · rw [(integral_armPolicy ν hν n c _ 1).1, hm]
    rw [Finset.sum_congr rfl fun (t : ℕ) _ ↦ show (if (t : ℝ) * c 1 < 4 * m then
        (![1, 1 / 2, 1 / 20] : Fin 3 → ℝ) 1 else 0) = if t < 4 * m then 1 / 2 else 0 by
      have : (t : ℝ) * c 1 < 4 * m ↔ t < 4 * m := by
        simp only [c, Matrix.cons_val_one, Matrix.cons_val_zero]
        constructor
        · intro h; exact_mod_cast (by linarith : (t : ℝ) < 4 * m)
        · intro h; have : (t : ℝ) < 4 * m := by exact_mod_cast h
          linarith
      simp only [this, Matrix.cons_val_one, Matrix.cons_val_zero]]
    rw [hcount (4 * m) (by omega)]; push_cast; ring
  · rw [(integral_armPolicy ν hν n c _ 2).1, hm]
    rw [Finset.sum_congr rfl fun (t : ℕ) _ ↦ show (if (t : ℝ) * c 2 < 4 * m then
        (![1, 1 / 2, 1 / 20] : Fin 3 → ℝ) 2 else 0) = if t < 8 * m then 1 / 20 else 0 by
      have : (t : ℝ) * c 2 < 4 * m ↔ t < 8 * m := by
        simp only [c]
        norm_num
        constructor
        · intro h; exact_mod_cast (by linarith : (t : ℝ) < 8 * m)
        · intro h; have : (t : ℝ) < 8 * m := by exact_mod_cast h
          linarith
      simp only [this]
      norm_num]
    rw [hcount (8 * m) hn]; push_cast; ring
  · have hρ : ∀ i, ν.mean i ≤ 1 / 2 * c i := fun i ↦ by
      rw [hm]; fin_cases i <;> norm_num [c]
    have h := (integral_budgetedReward_le ν hν π n c (1 / 2) (4 * m)).2.2 1 (by norm_num)
      (by positivity) (fun i ↦ by fin_cases i <;> norm_num [c]) hρ zero_le_one
      (fun i ↦ by rw [hm]; fin_cases i <;> norm_num)
    linarith

end Cslib.MachineLearning.Bandit.BudgetedPulls
