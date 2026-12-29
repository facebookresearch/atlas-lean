/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProductMeasure
public import MathlibExt.Probability.IndependentCoins
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import MathlibExt.Probability.OptimalStopping.SingleThresholdProphet

/-!
# The best of adaptive tries

Many answers are generated and only the best one is kept: programs, proofs, designs. There are
several strategies, and the strategy of the next try may be chosen from all results so far. How
much can such an adaptive mix gain over the single strategy that is best when used in every
round?

* `bestValue`, `score`: the expected largest result of one strategy used in every round, and of
  a policy.
* `IsIidResults`: in each of $n$ rounds every strategy has a nonnegative integrable result, and
  the results of each strategy are independent and of the same law over the rounds.
* `IsPolicy`: the strategy of each round is chosen from information independent of each result of
  that round.
* `excess_le_of_mean_max_le`: for independent nonnegative integrable results $Y_t$ and every
  real $v \ge \mathbb E[\max_t Y_t]$, $\sum_t \mathbb E[(Y_t - v)_+] \le v$.
* `score_le_two_mul`: for a probability space, a finite nonempty set of strategies and results as
  above, every policy has expected best result at most $2v$ when $v$ bounds the value of every
  single strategy, and at most $v$ for $n = 1$.
* `coinsLaw`, `sharpResults`, `sharpPolicy`, `pastCoins`: an example with two strategies.
* `half_is_sharp`: for $n \ge 1$ and $M > 1$, in the example the single strategies have values at
  most $1$ and the policy has expected best result $1 + (M - 1)(1 - (1 - 1/(nM))^{n-1})$, which
  tends to $2 - 1/n$ as $M \to \infty$.

**Reading.** On a probability space, suppose the set of strategies is finite and nonempty, and the
results are nonnegative and integrable and, for each strategy, independent and of the same law over
the rounds. If each choice uses information independent of each result of its round, adaptive mixing
can at most double the expected best result compared with the best single strategy used in every
round, and for $n = 1$ it gains nothing. The factor $2$ cannot be lowered for all $n$: for each $n
\ge 1$ the ratio of the example tends to $2 - 1/n$ as $M \to \infty$.

Nothing is claimed about the best adaptive policy for given laws, or about laws that change
over the rounds.

## References

* E. Samuel-Cahn, *Comparison of threshold stop rules and maximum for independent nonnegative random
  variables*, The Annals of Probability 12 (1984).
* V. A. Cicirello and S. F. Smith, *The max K-armed bandit: a new model of exploration applied to
  search heuristic selection*, Proceedings of the Twentieth National Conference on Artificial
  Intelligence (AAAI 2005).
* A. Carpentier and M. Valko, *Extreme bandits*, Advances in Neural Information Processing Systems
  27 (2014).
-/

@[expose] public section

namespace MathlibExt.Probability.BestOfAdaptiveTries

open MeasureTheory ProbabilityTheory Finset Filter Topology

variable {Ω ι : Type*} [mΩ : MeasurableSpace Ω]

/-- **Value of one strategy used in every round.** For a measure $\mu$ on a space $\Omega$, $n$
rounds, real functions $X_t(i)$ on $\Omega$, the results of the strategies $i$ in the rounds
$t < n$, and a strategy $i$, the value of $i$ is

$$V_i = \int \max_{t < n} X_t(i) \, d\mu.$$

For a probability measure and an integrable maximum, this is the mean of the largest of the $n$
results of $i$. The largest of no results is $0$, and the integral of a function that is not
integrable is $0$.

Source: the expected maximum of repeated pulls of one arm is used in the benchmark of A. Carpentier
and M. Valko, *Extreme bandits*, Advances in Neural Information Processing Systems 27 (2014). -/
noncomputable def bestValue (μ : Measure Ω) {n : ℕ} (X : Fin n → Ω → ι → ℝ) (i : ι) : ℝ :=
  ∫ ω, ⨆ t, X t ω i ∂μ

/-- **Expected best result of a policy.** For a measure $\mu$ on a space $\Omega$, $n$ rounds, real
functions $X_t(i)$ on $\Omega$, the results of the strategies $i$ in the rounds $t < n$, and the
strategy $A_t$ used in round $t$, a function on $\Omega$, the score is

$$\int \max_{t < n} X_t(A_t) \, d\mu.$$

For a probability measure and an integrable maximum, this is the mean of the largest result
obtained. The largest of no results is $0$, and the integral of a function that is not integrable is
$0$.

Source: the expected largest reward is the objective of the max $K$-armed bandit of V. A. Cicirello
and S. F. Smith, *The max K-armed bandit: a new model of exploration applied to search heuristic
selection*, Proceedings of the Twentieth National Conference on Artificial Intelligence
(AAAI 2005). -/
noncomputable def score (μ : Measure Ω) {n : ℕ} (X : Fin n → Ω → ι → ℝ) (A : Fin n → Ω → ι) :
    ℝ :=
  ∫ ω, ⨆ t, X t ω (A t ω) ∂μ

/-- **Results that are nonnegative, integrable, independent and of the same law, strategy by
strategy.** For a measure $\mu$ on a space $\Omega$, $n$ rounds and real functions $X_t(i)$ on
$\Omega$, the results of the strategies $i$ in the rounds $t < n$: each $X_t(i)$ is measurable,
integrable and almost surely nonnegative, and for each strategy $i$ the results $X_0(i), \dots,
X_{n-1}(i)$ are independent and all have the same law. Results of different strategies may depend on
each other.

Source: introduced here as notation. -/
structure IsIidResults (μ : Measure Ω) {n : ℕ} (X : Fin n → Ω → ι → ℝ) : Prop where
  /-- Each result is measurable. -/
  measurable : ∀ t i, Measurable fun ω => X t ω i
  /-- Each result is integrable. -/
  integrable : ∀ t i, Integrable (fun ω => X t ω i) μ
  /-- Each result is almost surely nonnegative. -/
  nonneg : ∀ t i, ∀ᵐ ω ∂μ, 0 ≤ X t ω i
  /-- For each strategy, the results of the rounds are independent. -/
  indep : ∀ i, iIndepFun (fun t ω => X t ω i) μ
  /-- For each strategy, the results of all rounds have the same law. -/
  identDistrib : ∀ t s i, IdentDistrib (fun ω => X t ω i) (fun ω => X s ω i) μ μ

/-- **A policy that chooses the strategy of each round from information independent of each result
of that round.** For a measure $\mu$ on a space $\Omega$ with its $\sigma$-algebra, $n$ rounds,
results $X_t(i)$ of the strategies $i$ in the rounds $t < n$, $\sigma$-algebras $\mathcal F_t$ on
$\Omega$, the information available before round $t$, and the strategy $A_t$ used in round $t$: each
$\mathcal F_t$ is contained in the $\sigma$-algebra of $\Omega$, the event $\{A_t = i\}$ lies in
$\mathcal F_t$ for every strategy $i$, and $\mathcal F_t$ is independent of $X_t(i)$ for every
strategy $i$. The information $\mathcal F_t$ may thus hold the results of earlier rounds, also of
strategies that were not used, and a private random seed, as long as it is independent of the
results of round $t$.

Source: introduced here as notation. -/
structure IsPolicy (μ : Measure Ω) {n : ℕ} (X : Fin n → Ω → ι → ℝ)
    (ℱ : Fin n → MeasurableSpace Ω) (A : Fin n → Ω → ι) : Prop where
  /-- The information of each round is contained in the σ-algebra of the space. -/
  le : ∀ t, ℱ t ≤ mΩ
  /-- The strategy of each round is chosen from the information before it. -/
  measurableSet : ∀ t i, MeasurableSet[ℱ t] {ω | A t ω = i}
  /-- The information before each round is independent of each result of that round. -/
  indep : ∀ t i, Indep (ℱ t) (MeasurableSpace.comap (fun ω => X t ω i) inferInstance) μ

omit mΩ in
-- The value accepted by a threshold rule is at most the largest of nonnegative values.
private theorem reward_le_iSup {n : ℕ} [Nonempty (Fin n)] (Y : Fin n → Ω → ℝ) (S : Set ℝ)
    (ω : Ω) (hω : ∀ t, 0 ≤ Y t ω) : singleThresholdReward Y S ω ≤ ⨆ t, Y t ω := by
  have hbdd : BddAbove (Set.range fun t => Y t ω) := (Set.finite_range _).bddAbove
  unfold singleThresholdReward
  by_cases h : ∃ t, Y t ω ∈ S ∧ ∀ s, s < t → Y s ω ∉ S
  · obtain ⟨t, ht⟩ := h
    rw [sum_eq_single t]
    · rw [Set.indicator_of_mem (show ω ∈ {η | Y t η ∈ S ∧ ∀ s, s < t → Y s η ∉ S} from ht)]
      exact le_ciSup hbdd t
    · intro s _ hst
      refine Set.indicator_of_notMem ?_ _
      rintro ⟨hs1, hs2⟩
      rcases lt_or_gt_of_ne hst with hlt | hlt
      · exact ht.2 s hlt hs1
      · exact hs2 t hlt ht.1
    · intro h
      exact absurd (mem_univ t) h
  · push Not at h
    have h0 : ∀ t, {η | Y t η ∈ S ∧ ∀ s, s < t → Y s η ∉ S}.indicator (Y t) ω = 0 := fun t => by
      refine Set.indicator_of_notMem ?_ _
      rintro ⟨h1, h2⟩
      obtain ⟨s, hs, hs'⟩ := h t h1
      exact h2 s hs hs'
    simp only [h0, sum_const_zero]
    obtain ⟨t⟩ := ‹Nonempty (Fin n)›
    exact (hω t).trans (le_ciSup hbdd t)

-- The largest of finitely many integrable values is integrable.
private theorem integrable_iSup {μ : Measure Ω} {n : ℕ} [Nonempty (Fin n)] (Y : Fin n → Ω → ℝ)
    (hY : ∀ t, Measurable (Y t)) (hint : ∀ t, Integrable (Y t) μ) :
    Integrable (fun ω => ⨆ t, Y t ω) μ := by
  refine (integrable_finsetSum univ fun t _ => (hint t).norm).mono'
    (Measurable.iSup hY).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
  have hbdd : BddAbove (Set.range fun t => Y t ω) := (Set.finite_range _).bddAbove
  obtain ⟨t₀⟩ := ‹Nonempty (Fin n)›
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · calc -(∑ t, ‖Y t ω‖) ≤ -‖Y t₀ ω‖ := neg_le_neg (single_le_sum
          (f := fun t => ‖Y t ω‖) (fun t _ => norm_nonneg _) (mem_univ t₀))
      _ ≤ Y t₀ ω := by rw [Real.norm_eq_abs]; exact neg_abs_le _
      _ ≤ ⨆ t, Y t ω := le_ciSup hbdd t₀
  · exact ciSup_le fun t => (le_abs_self _).trans ((Real.norm_eq_abs (Y t ω)).symm.le.trans
      (single_le_sum (f := fun s => ‖Y s ω‖) (fun s _ => norm_nonneg _) (mem_univ t)))

/-- **For independent, almost surely nonnegative, integrable results $Y_0, \dots, Y_{n-1}$ and every
real $v \ge \mathbb E[\max_t Y_t]$, the expected excesses above $v$ add up to at most $v$; for
results with the same law, $n \, \mathbb E[(Y_s - v)_+] \le v$.** Let $(\Omega, \mu)$ be a
probability space and let $Y_0, \dots, Y_{n-1}$ be measurable, integrable, independent real random
variables that are almost surely nonnegative. Let $v$ be a real number with
$\mathbb E[\max_{t<n} Y_t] \le v$, the largest of no results being $0$, and write
$(x)_+ = \max(x, 0)$. Then:

1. $\sum_{t<n} \mathbb E[(Y_t - v)_+] \le v$;
2. if moreover all $Y_t$ have the same law, then $n \, \mathbb E[(Y_s - v)_+] \le v$ for every
   $s < n$.

Source: derived here, by the threshold argument of prophet inequalities: E. Samuel-Cahn, *Comparison
of threshold stop rules and maximum for independent nonnegative random variables*, The Annals of
Probability 12 (1984). The proof compares $\max_t Y_t$ with the first result above $v$. -/
theorem excess_le_of_mean_max_le {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ}
    (Y : Fin n → Ω → ℝ) (hY : ∀ t, Measurable (Y t)) (hint : ∀ t, Integrable (Y t) μ)
    (hpos : ∀ᵐ ω ∂μ, ∀ t, 0 ≤ Y t ω) (hind : iIndepFun Y μ) {v : ℝ}
    (hv : ∫ ω, ⨆ t, Y t ω ∂μ ≤ v) :
    ∑ t, ∫ ω, max (Y t ω - v) 0 ∂μ ≤ v ∧
      ((∀ t s, IdentDistrib (Y t) (Y s) μ μ) → ∀ s, n * ∫ ω, max (Y s ω - v) 0 ∂μ ≤ v) := by
  classical
  have hsum : ∑ t, ∫ ω, max (Y t ω - v) 0 ∂μ ≤ v := by
    rcases isEmpty_or_nonempty (Fin n) with hn | hn
    · have h0 : (∫ ω, ⨆ t, Y t ω ∂μ) = 0 := by simp
      simp only [univ_eq_empty, sum_empty]
      linarith
    · have hcut := single_threshold_reward_cutoff_bound Y hY hint hind v (Set.Ioi v)
        measurableSet_Ioi subset_rfl Set.Ioi_subset_Ici_self
      simp only at hcut
      set p := μ.real {ω | ∃ t, Y t ω ∈ Set.Ioi v} with hp
      set β := ∑ t, ∫ ω, max (Y t ω - v) 0 ∂μ with hβ
      have hmaxint := integrable_iSup Y hY hint
      have hmax0 : 0 ≤ ∫ ω, ⨆ t, Y t ω ∂μ := integral_nonneg_of_ae (hpos.mono fun ω hω => by
        obtain ⟨t₀⟩ := hn
        exact (hω t₀).trans (le_ciSup (f := fun t => Y t ω) (Set.finite_range _).bddAbove t₀))
      -- the accepted value is at most the largest value
      have hrew : ∫ ω, singleThresholdReward Y (Set.Ioi v) ω ∂μ ≤ ∫ ω, ⨆ t, Y t ω ∂μ := by
        by_cases hi : Integrable (fun ω => singleThresholdReward Y (Set.Ioi v) ω) μ
        · refine integral_mono_ae hi hmaxint (hpos.mono fun ω hω => ?_)
          exact reward_le_iSup Y (Set.Ioi v) ω hω
        · rw [integral_undef hi]
          exact hmax0
      have hp1 : p ≤ 1 := measureReal_le_one
      by_contra hcon
      push Not at hcon
      have hp_eq : p = 1 := by
        by_contra hne
        have hlt : p < 1 := lt_of_le_of_ne hp1 hne
        nlinarith
      -- then the largest value exceeds `v` almost surely, and so does its mean
      have hmeas : MeasurableSet {ω | ∃ t, Y t ω ∈ Set.Ioi v} := by
        have : {ω | ∃ t, Y t ω ∈ Set.Ioi v} = ⋃ t, Y t ⁻¹' Set.Ioi v := by ext; simp
        rw [this]
        exact MeasurableSet.iUnion fun t => hY t measurableSet_Ioi
      have hae : ∀ᵐ ω ∂μ, ω ∈ {ω | ∃ t, Y t ω ∈ Set.Ioi v} := by
        have h1 : μ {ω | ∃ t, Y t ω ∈ Set.Ioi v} = 1 := by
          rw [← ENNReal.toReal_eq_one_iff]
          exact hp_eq
        exact mem_ae_iff.2 ((prob_compl_eq_zero_iff hmeas).2 h1)
      have hgt : v < ∫ ω, ⨆ t, Y t ω ∂μ := by
        have hI : Integrable (fun ω => (⨆ t, Y t ω) - v) μ := hmaxint.sub (integrable_const v)
        have hpos' : 0 < ∫ ω, ((⨆ t, Y t ω) - v) ∂μ := by
          rw [integral_pos_iff_support_of_nonneg_ae (f := fun ω => (⨆ t, Y t ω) - v) _ hI]
          · have hsupp : (Set.univ : Set Ω) ≤ᵐ[μ] Function.support
                (fun ω => (⨆ t, Y t ω) - v) := by
              filter_upwards [hae] with ω hω
              obtain ⟨t, ht⟩ := hω
              intro _
              have : v < ⨆ t, Y t ω :=
                lt_of_lt_of_le ht (le_ciSup (f := fun t => Y t ω) (Set.finite_range _).bddAbove t)
              exact sub_ne_zero.2 (ne_of_gt this)
            have h1 := measure_mono_ae hsupp
            rw [measure_univ] at h1
            exact lt_of_lt_of_le zero_lt_one h1
          · filter_upwards [hae] with ω hω
            obtain ⟨t, ht⟩ := hω
            have : v < ⨆ t, Y t ω :=
              lt_of_lt_of_le ht (le_ciSup (f := fun t => Y t ω) (Set.finite_range _).bddAbove t)
            simp only [Pi.zero_apply]
            linarith
        rw [integral_sub hmaxint (integrable_const v), integral_const, probReal_univ,
          one_smul] at hpos'
        linarith
      linarith
  refine ⟨hsum, fun hid s => ?_⟩
  have he : ∀ t, ∫ ω, max (Y t ω - v) 0 ∂μ = ∫ ω, max (Y s ω - v) 0 ∂μ := fun t =>
    ((hid t s).comp ((measurable_id.sub_const v).max measurable_const)).integral_eq
  rw [sum_congr rfl fun t _ => he t, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  exact hsum

omit mΩ in
-- A function of the result of the chosen strategy, as a sum over the strategies.
private theorem chosen_eq_sum [Fintype ι] {n : ℕ} (X : Fin n → Ω → ι → ℝ) (A : Fin n → Ω → ι)
    (φ : ℝ → ℝ) (t : Fin n) (ω : Ω) :
    φ (X t ω (A t ω)) = ∑ i, {ω | A t ω = i}.indicator (fun ω => φ (X t ω i)) ω := by
  classical
  rw [sum_eq_single (A t ω)]
  · rw [Set.indicator_of_mem (show ω ∈ {η | A t η = A t ω} from rfl)]
  · intro i _ hi
    exact Set.indicator_of_notMem (fun h => hi (Eq.symm h)) _
  · intro h
    exact absurd (mem_univ _) h

-- The mean of a function of the result of the chosen strategy splits by the strategy chosen.
private theorem integral_chosen [Fintype ι] {μ : Measure Ω} {n : ℕ}
    {X : Fin n → Ω → ι → ℝ} (hX : IsIidResults μ X) {ℱ : Fin n → MeasurableSpace Ω}
    {A : Fin n → Ω → ι} (hA : IsPolicy μ X ℱ A) {φ : ℝ → ℝ} (hφ : Measurable φ) (t : Fin n)
    (hφi : ∀ i, Integrable (fun ω => φ (X t ω i)) μ) :
    ∫ ω, φ (X t ω (A t ω)) ∂μ = ∑ i, μ.real {ω | A t ω = i} * ∫ ω, φ (X t ω i) ∂μ := by
  have hS : ∀ i, MeasurableSet {ω | A t ω = i} := fun i => hA.le t _ (hA.measurableSet t i)
  simp_rw [chosen_eq_sum X A φ t]
  rw [integral_finsetSum _ fun i _ => (hφi i).indicator (hS i)]
  refine sum_congr rfl fun i _ => ?_
  have hS' : MeasurableSet[ℱ t] {ω | A t ω = i} := hA.measurableSet t i
  have hind : IndepFun ({ω | A t ω = i}.indicator (1 : Ω → ℝ)) (fun ω => φ (X t ω i)) μ := by
    rw [IndepFun_iff_Indep]
    refine indep_of_indep_of_le_right (indep_of_indep_of_le_left (hA.indep t i) ?_) ?_
    · have hm : Measurable[ℱ t] ({ω | A t ω = i}.indicator (1 : Ω → ℝ)) :=
        measurable_const.indicator hS'
      exact hm.comap_le
    · exact Measurable.comap_le (hφ.comp (comap_measurable _))
  have h := hind.integral_fun_mul_eq_mul_integral
    (measurable_const.indicator (hS i)).aestronglyMeasurable
    (hφ.comp (hX.measurable t i)).aestronglyMeasurable
  have hfun : {ω | A t ω = i}.indicator (fun ω => φ (X t ω i)) =
      fun ω => {ω | A t ω = i}.indicator (1 : Ω → ℝ) ω * φ (X t ω i) := by
    funext ω
    by_cases hω : ω ∈ {ω | A t ω = i}
    · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω, Pi.one_apply, one_mul]
    · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω, zero_mul]
  rw [hfun, h, integral_indicator_one (hS i)]

/-- **For a probability space, a finite nonempty set of strategies and $n$ rounds whose results are
nonnegative, integrable, independent and of the same law for each strategy, every policy that
chooses the strategy of each round from information independent of the results of that round has an
expected best result at most twice every bound $v$ on the values of the single strategies; for
$n = 1$ it is at most $v$.** Let $(\Omega, \mu)$ be a probability space, $n$ a number of rounds and
$\iota$ a finite nonempty set of strategies. For each round $t < n$ and strategy $i$ let $X_t(i)$ be
a real random variable, the result that strategy $i$ would give in round $t$. Assume that each
$X_t(i)$ is measurable, integrable and almost surely nonnegative, and that for each strategy $i$ the
results $X_0(i), \dots, X_{n-1}(i)$ are independent and have the same law. A policy chooses in each
round $t$ a strategy $A_t$ from information $\mathcal F_t$, a $\sigma$-algebra contained in that of
$\Omega$, with $\{A_t = i\} \in \mathcal F_t$ for every $i$, where $\mathcal F_t$ is independent of
$X_t(i)$ for every $i$. Its score is $\mathbb E[\max_{t<n} X_t(A_t)]$, and the value of strategy $i$
used in every round is $V_i = \mathbb E[\max_{t<n} X_t(i)]$; the largest of no results is $0$. Let
$v$ be a real number with $V_i \le v$ for every strategy $i$, for instance $v = \max_i V_i$. Then:

1. $\mathbb E[\max_{t<n} X_t(A_t)] \le 2v$;
2. if $n = 1$, then $\mathbb E[X_0(A_0)] \le v$.

Source: derived here. Bandit problems in which only the best single result counts are the subject of
V. A. Cicirello and S. F. Smith, *The max K-armed bandit: a new model of exploration applied to
search heuristic selection*, Proceedings of the Twentieth National Conference on Artificial
Intelligence (AAAI 2005), and of A. Carpentier and M. Valko, *Extreme bandits*, Advances in Neural
Information Processing Systems 27 (2014). -/
theorem score_le_two_mul [Finite ι] [Nonempty ι] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} {X : Fin n → Ω → ι → ℝ} (hX : IsIidResults μ X) {ℱ : Fin n → MeasurableSpace Ω}
    {A : Fin n → Ω → ι} (hA : IsPolicy μ X ℱ A) {v : ℝ} (hv : ∀ i, bestValue μ X i ≤ v) :
    score μ X A ≤ 2 * v ∧ (n = 1 → score μ X A ≤ v) := by
  classical
  have := Fintype.ofFinite ι
  have hS : ∀ t i, MeasurableSet {ω | A t ω = i} := fun t i => hA.le t _ (hA.measurableSet t i)
  -- the probabilities of the choices add up to one
  have hP : ∀ t, ∑ i, μ.real {ω | A t ω = i} = 1 := fun t => by
    change ∑ i, μ.real (A t ⁻¹' {i}) = 1
    rw [sum_measureReal_preimage_singleton univ (f := A t) fun i _ => hS t i]
    simp
  rcases isEmpty_or_nonempty (Fin n) with hn | hn
  · obtain ⟨i⟩ := ‹Nonempty ι›
    have hv0 : 0 ≤ v := by
      have h := hv i
      simp only [bestValue, Real.iSup_of_isEmpty, integral_zero] at h
      exact h
    refine ⟨?_, fun h1 => ?_⟩
    · simp only [score, Real.iSup_of_isEmpty, integral_zero]
      linarith
    · subst h1
      exact (IsEmpty.false (0 : Fin 1)).elim
  -- the result of the chosen strategy
  set Z : Fin n → Ω → ℝ := fun t ω => X t ω (A t ω) with hZdef
  have hZeq : ∀ t, Z t = fun ω => ∑ i, {ω | A t ω = i}.indicator (fun ω => X t ω i) ω :=
    fun t => funext fun ω => chosen_eq_sum X A (fun x => x) t ω
  have hZm : ∀ t, Measurable (Z t) := fun t => by
    rw [hZeq t]
    exact Finset.measurable_sum _ fun i _ => (hX.measurable t i).indicator (hS t i)
  have hZi : ∀ t, Integrable (Z t) μ := fun t => by
    rw [hZeq t]
    exact integrable_finsetSum _ fun i _ => (hX.integrable t i).indicator (hS t i)
  have hpos : ∀ᵐ ω ∂μ, ∀ t i, 0 ≤ X t ω i :=
    ae_all_iff.2 fun t => ae_all_iff.2 fun i => hX.nonneg t i
  have hZpos : ∀ᵐ ω ∂μ, ∀ t, 0 ≤ Z t ω := hpos.mono fun ω hω t => hω t (A t ω)
  have hscore : score μ X A = ∫ ω, univ.sup' univ_nonempty (fun t => Z t ω) ∂μ := by
    simp only [score, Finset.sup'_univ_eq_ciSup, hZdef]
  -- the excess of one strategy above `v`
  have hφ : Measurable fun x : ℝ => max (x - v) 0 :=
    (measurable_id.sub_const v).max measurable_const
  have hexi : ∀ t i, Integrable (fun ω => max (X t ω i - v) 0) μ := fun t i =>
    ((hX.integrable t i).sub (integrable_const v)).sup (integrable_const 0)
  have hkey : ∀ t i, (n : ℝ) * ∫ ω, max (X t ω i - v) 0 ∂μ ≤ v := fun t i =>
    (excess_le_of_mean_max_le (fun t ω => X t ω i) (fun t => hX.measurable t i)
      (fun t => hX.integrable t i) (ae_all_iff.2 fun t => hX.nonneg t i) (hX.indep i)
      (hv i)).2 (fun t s => hX.identDistrib t s i) t
  have hnpos : (0 : ℝ) < n := by
    obtain ⟨t⟩ := hn
    exact_mod_cast t.pos
  have hexc : ∀ t, ∫ ω, max (Z t ω - v) 0 ∂μ ≤ v / n := fun t => by
    rw [show (fun ω => max (Z t ω - v) 0) = fun ω => (fun x : ℝ => max (x - v) 0)
      (X t ω (A t ω)) from rfl, integral_chosen hX hA hφ t (hexi t)]
    calc ∑ i, μ.real {ω | A t ω = i} * ∫ ω, max (X t ω i - v) 0 ∂μ
        ≤ ∑ i, μ.real {ω | A t ω = i} * (v / n) := by
          refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
          rw [le_div_iff₀ hnpos, mul_comm]
          exact hkey t i
      _ = v / n := by rw [← sum_mul, hP t, one_mul]
  refine ⟨?_, fun h1 => ?_⟩
  · have h := integral_max_le_threshold_add_excess Z hZm hZi hZpos v
    rw [hscore]
    calc ∫ ω, univ.sup' univ_nonempty (fun t => Z t ω) ∂μ
        ≤ v + ∑ t, ∫ ω, max (Z t ω - v) 0 ∂μ := h
      _ ≤ v + ∑ _t : Fin n, v / n := by gcongr with t; exact hexc t
      _ = 2 * v := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp
        ring
  · subst h1
    have hone : score μ X A = ∫ ω, X 0 ω (A 0 ω) ∂μ := by
      simp only [score, ciSup_unique]
      rfl
    rw [hone, show (fun ω => X 0 ω (A 0 ω)) = fun ω => (fun x : ℝ => x) (X 0 ω (A 0 ω)) from rfl,
      integral_chosen hX hA (φ := fun x => x) measurable_id' 0 (fun i => hX.integrable 0 i)]
    calc ∑ i, μ.real {ω | A 0 ω = i} * ∫ ω, X 0 ω i ∂μ
        ≤ ∑ i, μ.real {ω | A 0 ω = i} * v := by
          refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
          have h := hv i
          simp only [bestValue, ciSup_unique] at h
          exact h
      _ = v := by rw [← sum_mul, hP 0, one_mul]

/-- **Independent coins.** For $q \in [0, 1]$, the law on sequences $(\omega_s)_{s \ge 0}$ of
booleans under which the $\omega_s$ are independent and each is true with probability $q$.

Source: introduced here for the example. -/
noncomputable abbrev coinsLaw (q : unitInterval) : Measure (ℕ → Bool) :=
  independentCoins q

/-- **The results of the example.** For $n$ rounds and a real number $M$, two strategies: in round
$t$ the first strategy gives $1$, and the second gives $M$ if the coin $\omega_t$ is true and $0$
otherwise.

Source: introduced here for the example. -/
noncomputable def sharpResults (n : ℕ) (M : ℝ) : Fin n → (ℕ → Bool) → Fin 2 → ℝ :=
  fun t ω => ![1, if ω t then M else 0]

/-- **The policy of the example.** For $n$ rounds, the policy that uses the first strategy in round
$0$ and the second strategy in every later round.

Source: introduced here for the example. -/
def sharpPolicy (n : ℕ) : Fin n → (ℕ → Bool) → Fin 2 :=
  fun t _ => if (t : ℕ) = 0 then 0 else 1

/-- **The information before a round of the example.** For $n$ rounds and a round $t < n$, the
$\sigma$-algebra on sequences of booleans generated by the coins $\omega_s$ with $s < t$.

Source: introduced here for the example. -/
abbrev pastCoins (n : ℕ) : Fin n → MeasurableSpace (ℕ → Bool) :=
  fun t => ⨆ s : ℕ, ⨆ (_ : s < t), MeasurableSpace.comap (fun ω => ω s) inferInstance

-- One coin fails with probability `1 - q`.
private theorem coin_real_false (q : unitInterval) :
    (bernoulliMeasure true false q).real {false} = 1 - q := by
  rw [bernoulliMeasure_real_apply q (measurableSet_singleton false)]
  simp

-- The coins with indices in a finite set `S` all fail with probability `(1 - q) ^ #S`.
private theorem coinsLaw_real_pi (q : unitInterval) (S : Finset ℕ) :
    (coinsLaw q).real (Set.pi (S : Set ℕ) fun _ => {false}) = (1 - q) ^ S.card := by
  have h := Measure.infinitePi_pi (μ := fun _ : ℕ => bernoulliMeasure true false q) (s := S)
    (t := fun _ => ({false} : Set Bool)) (fun _ _ => measurableSet_singleton _)
  rw [measureReal_def, coinsLaw, h, ENNReal.toReal_prod]
  simp only [← measureReal_def, coin_real_false, prod_const]

-- The event that the coins with indices in `S` all fail is measurable.
private theorem measurableSet_pi_false (S : Finset ℕ) :
    MeasurableSet (Set.pi (S : Set ℕ) fun _ => ({false} : Set Bool)) :=
  MeasurableSet.pi S.countable_toSet fun _ _ => measurableSet_singleton false

-- Some coin with index in `S` succeeds with probability `1 - (1 - q) ^ #S`.
private theorem coinsLaw_real_compl_pi (q : unitInterval) (S : Finset ℕ) :
    (coinsLaw q).real (Set.pi (S : Set ℕ) fun _ => {false})ᶜ = 1 - (1 - q) ^ S.card := by
  rw [probReal_compl_eq_one_sub (measurableSet_pi_false S), coinsLaw_real_pi]

-- The results of the example as a function of the coin of the round.
private theorem sharpResults_apply (n : ℕ) (M : ℝ) (t : Fin n) (ω : ℕ → Bool) (i : Fin 2) :
    sharpResults n M t ω i = (fun b : Bool => (![1, if b then M else 0] : Fin 2 → ℝ) i) (ω t) :=
  rfl

-- The result of each strategy of the example is a measurable function of one coin.
private theorem measurable_sharp (M : ℝ) (i : Fin 2) :
    Measurable fun b : Bool => (![1, if b then M else 0] : Fin 2 → ℝ) i :=
  measurable_of_countable _

-- The best result of the second strategy of the example.
private theorem iSup_second {n : ℕ} [Nonempty (Fin n)] {M : ℝ} (hM : 0 ≤ M) (ω : ℕ → Bool) :
    (⨆ t : Fin n, sharpResults n M t ω 1) =
      (Set.pi (↑(range n)) fun _ => ({false} : Set Bool))ᶜ.indicator (fun _ => M) ω := by
  have hbdd : BddAbove (Set.range fun t : Fin n => sharpResults n M t ω 1) :=
    (Set.finite_range _).bddAbove
  by_cases h : ∃ t : Fin n, ω t = true
  · obtain ⟨t, ht⟩ := h
    have hmem : ω ∈ (Set.pi (↑(range n)) fun _ => ({false} : Set Bool))ᶜ := by
      intro hp
      have h1 := hp t (by simp)
      simp [ht] at h1
    rw [Set.indicator_of_mem hmem]
    refine le_antisymm (ciSup_le fun s => ?_) (le_ciSup_of_le hbdd t ?_)
    · simp only [sharpResults, Matrix.cons_val_one, Matrix.cons_val_zero]
      split_ifs <;> linarith
    · simp [sharpResults, ht]
  · push Not at h
    have hnot : ω ∉ (Set.pi (↑(range n)) fun _ => ({false} : Set Bool))ᶜ := by
      rw [Set.notMem_compl_iff]
      intro s hs
      have hs' : s < n := by simpa using hs
      simpa using h ⟨s, hs'⟩
    rw [Set.indicator_of_notMem hnot]
    have h0 : ∀ t : Fin n, sharpResults n M t ω 1 = 0 := fun t => by simp [sharpResults, h t]
    simp only [h0, ciSup_const]

-- The value of the policy of the example in one round.
private theorem sharp_policy_value (n : ℕ) (M : ℝ) (t : Fin n) (ω : ℕ → Bool) :
    sharpResults n M t ω (sharpPolicy n t ω) = if (t : ℕ) = 0 then 1 else if ω t then M else 0 := by
  unfold sharpResults sharpPolicy
  split_ifs <;> simp_all

-- The best result of the policy of the example.
private theorem iSup_policy {n : ℕ} (hn : 1 ≤ n) {M : ℝ} (hM : 1 ≤ M) (ω : ℕ → Bool) :
    (⨆ t : Fin n, sharpResults n M t ω (sharpPolicy n t ω)) =
      1 + (Set.pi (↑(Ico 1 n)) fun _ => ({false} : Set Bool))ᶜ.indicator (fun _ => M - 1) ω := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hbdd : BddAbove (Set.range fun t : Fin n => sharpResults n M t ω (sharpPolicy n t ω)) :=
    (Set.finite_range _).bddAbove
  simp only [sharp_policy_value] at hbdd ⊢
  by_cases h : ∃ s ∈ Ico 1 n, ω s = true
  · obtain ⟨s, hs, hω⟩ := h
    rw [mem_Ico] at hs
    have hmem : ω ∈ (Set.pi (↑(Ico 1 n)) fun _ => ({false} : Set Bool))ᶜ := by
      intro hp
      have h1 := hp s (by simp [hs.1, hs.2])
      simp [hω] at h1
    rw [Set.indicator_of_mem hmem]
    refine le_antisymm (ciSup_le fun t => ?_) (le_ciSup_of_le hbdd ⟨s, hs.2⟩ ?_)
    · split_ifs <;> linarith
    · have hs0 : s ≠ 0 := by omega
      simp [hs0, hω]
  · push Not at h
    have hnot : ω ∉ (Set.pi (↑(Ico 1 n)) fun _ => ({false} : Set Bool))ᶜ := by
      rw [Set.notMem_compl_iff]
      intro s hs
      simpa using h s (by simpa using hs)
    rw [Set.indicator_of_notMem hnot, add_zero]
    refine le_antisymm (ciSup_le fun t => ?_) (le_ciSup_of_le hbdd ⟨0, hn⟩ (by simp))
    split_ifs with h0 h1
    · exact le_rfl
    · exact absurd h1 (by simpa using h t (by simp only [mem_Ico]; omega))
    · norm_num

-- The value of the policy of the example tends to `2 - 1 / n` as the prize grows.
private theorem tendsto_sharp {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun M : ℝ => 1 + (M - 1) * (1 - (1 - 1 / (n * M)) ^ (n - 1))) atTop
      (𝓝 (2 - 1 / n)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hg : Continuous fun y : ℝ => 1 + (1 / n - y) * ∑ k ∈ range (n - 1), (1 - y) ^ k := by
    fun_prop
  have hy : Tendsto (fun M : ℝ => 1 / (n * M)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop hn0)
  have hlim := (hg.tendsto 0).comp hy
  have hval : (1 + (1 / n - 0) * ∑ k ∈ range (n - 1), (1 - 0 : ℝ) ^ k) = 2 - 1 / n := by
    simp only [sub_zero, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one]
    rw [Nat.cast_sub hn, Nat.cast_one]
    field_simp
    ring
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with M hM
  simp only [Function.comp]
  set y := 1 / ((n : ℝ) * M) with hy_def
  have hMy : M * y = 1 / n := by
    rw [hy_def]
    field_simp
  have h1 : 1 - (1 - y) ^ (n - 1) = y * ∑ k ∈ range (n - 1), (1 - y) ^ k := by
    have h := geom_sum_mul (1 - y) (n - 1)
    linear_combination h
  rw [h1]
  linear_combination (-(∑ k ∈ range (n - 1), (1 - y) ^ k)) * hMy

/-- **For $n \ge 1$ rounds and $M > 1$, there are two strategies whose results, for each strategy,
are independent and of the same law over the rounds, with values $V_1 = 1$ and $V_2 = M(1 - (1 -
1/(nM))^n) \le 1$, and a policy with score $1 + (M - 1)(1 - (1 - 1/(nM))^{n-1})$, which tends to
$2 - 1/n$ as $M \to \infty$.** Let $n \ge 1$, $M > 1$ and $q = 1/(nM)$. Let the coins $\omega_0,
\omega_1, \dots$ be independent, each true with probability $q$. In round $t$ the first strategy
gives $1$, and the second gives $M$ if $\omega_t$ is true and $0$ otherwise. The policy uses the
first strategy in round $0$ and the second in every later round, with the information $\mathcal F_t$
generated by the coins $\omega_s$, $s < t$. Write $V_1$ and $V_2$ for the expected largest results
of the first and of the second strategy over the $n$ rounds. Then:

1. the results are measurable, integrable and nonnegative, and for each strategy independent and of
   the same law over the rounds;
2. the policy chooses the strategy of round $t$ from $\mathcal F_t$, and $\mathcal F_t$ is
   independent of the results of round $t$;
3. $V_1 = 1$;
4. $V_2 = M(1 - (1 - 1/(nM))^n)$;
5. $V_2 \le 1$;
6. the expected largest result of the policy is $1 + (M - 1)(1 - (1 - 1/(nM))^{n-1})$;
7. this number tends to $2 - 1/n$ as $M \to \infty$.

Source: derived here. -/
theorem half_is_sharp {n : ℕ} (hn : 1 ≤ n) {M : ℝ} (hM : 1 < M) (q : unitInterval)
    (hq : (q : ℝ) = 1 / (n * M)) :
    IsIidResults (coinsLaw q) (sharpResults n M) ∧
      IsPolicy (coinsLaw q) (sharpResults n M) (pastCoins n) (sharpPolicy n) ∧
      bestValue (coinsLaw q) (sharpResults n M) 0 = 1 ∧
      bestValue (coinsLaw q) (sharpResults n M) 1 = M * (1 - (1 - 1 / (n * M)) ^ n) ∧
      bestValue (coinsLaw q) (sharpResults n M) 1 ≤ 1 ∧
      score (coinsLaw q) (sharpResults n M) (sharpPolicy n) =
        1 + (M - 1) * (1 - (1 - 1 / (n * M)) ^ (n - 1)) ∧
      Tendsto (fun M : ℝ => 1 + (M - 1) * (1 - (1 - 1 / (n * M)) ^ (n - 1))) atTop
        (𝓝 (2 - 1 / n)) := by
  have hne : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hM0 : 0 ≤ M := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  -- the coins are independent with the same law
  have hcoins : iIndepFun (fun (s : ℕ) (ω : ℕ → Bool) => ω s) (coinsLaw q) :=
    iIndepFun_infinitePi (X := fun _ b => b) fun _ => measurable_id
  have hident : ∀ s r : ℕ, IdentDistrib (fun ω : ℕ → Bool => ω s) (fun ω => ω r)
      (coinsLaw q) (coinsLaw q) := fun s r =>
    ⟨(measurable_pi_apply s).aemeasurable, (measurable_pi_apply r).aemeasurable, by
      rw [Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]⟩
  have hres : IsIidResults (coinsLaw q) (sharpResults n M) := by
    refine ⟨fun t i => ?_, fun t i => ?_, fun t i => ?_, fun i => ?_, fun t s i => ?_⟩
    · exact (measurable_sharp M i).comp (measurable_pi_apply (t : ℕ))
    · refine Integrable.of_bound ((measurable_sharp M i).comp
        (measurable_pi_apply (t : ℕ))).aestronglyMeasurable M (Eventually.of_forall fun ω => ?_)
      simp only [Real.norm_eq_abs]
      fin_cases i
      · simp only [sharpResults, Fin.zero_eta, Matrix.cons_val_zero, abs_one]
        linarith
      · simp only [sharpResults, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
        split_ifs
        · rw [abs_of_nonneg hM0]
        · rw [abs_zero]
          exact hM0
    · refine Eventually.of_forall fun ω => ?_
      fin_cases i
      · simp [sharpResults]
      · simp only [sharpResults, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
        split_ifs <;> linarith
    · exact (hcoins.precomp Fin.val_injective).comp _ fun _ => measurable_sharp M i
    · exact (hident t s).comp (measurable_sharp M i)
  have hpol : IsPolicy (coinsLaw q) (sharpResults n M) (pastCoins n) (sharpPolicy n) := by
    refine ⟨fun t => ?_, fun t i => ?_, fun t i => ?_⟩
    · exact iSup_le fun s => iSup_le fun _ => (measurable_pi_apply s).comap_le
    · change MeasurableSet[pastCoins n t]
        {_ω : ℕ → Bool | (if (t : ℕ) = 0 then 0 else 1 : Fin 2) = i}
      exact MeasurableSet.const _
    · have hind := indep_iSup_of_disjoint (m := fun s : ℕ =>
          MeasurableSpace.comap (fun ω : ℕ → Bool => ω s) inferInstance)
        (fun s => (measurable_pi_apply s).comap_le) hcoins.iIndep
        (S := {s | s < (t : ℕ)}) (T := {(t : ℕ)})
        (Set.disjoint_left.2 fun s hs ht => (ne_of_lt hs) ht)
      refine indep_of_indep_of_le_right hind ?_
      refine le_trans ?_ (le_iSup₂ (f := fun s (_ : s ∈ ({(t : ℕ)} : Set ℕ)) =>
        MeasurableSpace.comap (fun ω : ℕ → Bool => ω s) inferInstance) (t : ℕ) rfl)
      exact ((measurable_sharp M i).comp (comap_measurable _)).comap_le
  have hV1 : bestValue (coinsLaw q) (sharpResults n M) 1 = M * (1 - (1 - 1 / (n * M)) ^ n) := by
    simp only [bestValue, iSup_second hM0]
    rw [integral_indicator_const _ (measurableSet_pi_false _).compl, coinsLaw_real_compl_pi,
      card_range, hq, smul_eq_mul, mul_comm]
  refine ⟨hres, hpol, ?_, hV1, ?_, ?_, tendsto_sharp hn⟩
  · have h1 : ∀ ω, (⨆ t : Fin n, sharpResults n M t ω 0) = 1 := fun ω => by
      simp [sharpResults]
    simp only [bestValue, h1, integral_const, probReal_univ, smul_eq_mul, one_mul]
  · rw [hV1]
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ -(1 / (n * M)) by
      have : 1 / ((n : ℝ) * M) ≤ 1 := by
        rw [div_le_one (by positivity)]
        nlinarith
      linarith) n
    have hnM : (n : ℝ) * (1 / (n * M)) = 1 / M := by field_simp
    have h2 : M * (1 / M) = 1 := by field_simp
    rw [mul_neg, hnM, ← sub_eq_add_neg, ← sub_eq_add_neg] at hb
    calc M * (1 - (1 - 1 / (n * M)) ^ n) ≤ M * (1 / M) :=
          mul_le_mul_of_nonneg_left (by linarith) hM0
      _ = 1 := h2
  · simp only [score, iSup_policy hn hM.le]
    rw [integral_add (integrable_const 1) ((integrable_const (M - 1)).indicator
      (measurableSet_pi_false _).compl),
      integral_indicator_const _ (measurableSet_pi_false _).compl, coinsLaw_real_compl_pi,
      Nat.card_Ico, hq, integral_const, probReal_univ, smul_eq_mul, smul_eq_mul, one_mul]
    ring

end MathlibExt.Probability.BestOfAdaptiveTries
