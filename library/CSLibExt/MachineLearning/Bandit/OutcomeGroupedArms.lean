/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Bandit.RegretDecomposition
public import Mathlib.Probability.Distributions.Bernoulli
import CSLibExt.MachineLearning.Bandit.DivergenceDecomposition
import CSLibExt.MachineLearning.Bandit.StoppedChangeOfMeasure
import MathlibExt.InformationTheory.BinaryRelativeEntropyOrder
import MathlibExt.InformationTheory.MeasurePinsker

/-! # Lower bounds for bandits whose arms are grouped by outcomes

In a `K`-armed bandit whose arms are grouped by outcomes, the mean reward of an arm depends only
on its outcome. For language models the arms are reasoning traces and the outcomes their final
answers: without generalization between traces, the cost of finding a trace with the best answer
depends on the number of traces. This file proves two lower bounds for instances in which a set
`A` of `s` arms, with `1 ≤ s ≤ K / 2`, is better than the others, and `A` is unknown.

For laws `P a` and `Q a` on `ℝ`, `groupBandit P Q A` gives arm `a` the law `P a` if `a ∈ A`
and `Q a` otherwise. The law of an arm is that of what the policy observes when it plays the arm,
which may encode the outcome as well as the reward.

* `exists_le_integral_pullCount_compl`: for every policy and every horizon `T`, some set `A` of
  `s` arms is such that, on `groupBandit P Q A`, the arms outside `A` are played at least
  `min (T, K / s) / 8` times in expectation, whatever the laws `P` and `Q`. When the arms of `A`
  have mean `m` and the others mean at most `m - Δ`, the regret is at least
  `Δ min (T, K / s) / 8`.
* `exists_le_regret_bernoulli_groupBandit`: when only Bernoulli rewards are observed, with mean
  `1/2 + Δ` on `A` and `1/2` elsewhere and `0 < Δ ≤ 1/4`, some set `A` of `s` arms gives regret
  at least `min (Δ T, K / (s Δ)) / 200`.

So in these lower bounds, observing the outcome replaces `K / (s Δ)` by `Δ K / s`,
which is smaller by the factor `Δ²`.

Both proofs average over the `K` cyclic blocks `{j, j + 1, …, j + s - 1}` of arms (modulo `K`),
among which each arm belongs to exactly `s` blocks, so that some block is played at most `s n / K`
times in expectation in `n` rounds when no arm is better than another. For the first bound, the
canonical laws of `groupBandit P Q A` and `groupBandit P Q ∅` agree on the histories that play no
arm of `A` (`canonicalLaw_restrict_eq`), and such histories have probability at least `1/2` over the
first `min (T, ⌊K / (2s)⌋)` rounds. For the second, the divergence decomposition
(`klDiv_canonicalLaw_eq_sum`) and Pinsker's inequality bound the change in the expected number of
plays of `A` when `A` becomes better.

## References

* [Y. Song, J. Kempe and R. Munos, *Outcome-based Exploration for LLM Reasoning*][song2025outcome]
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace Cslib.MachineLearning.Bandit

variable {K n : ℕ}

/-- **Bandit with a group of arms.** For $K$ arms, probability laws $P_a$ and $Q_a$ on $\mathbb{R}$
for each arm $a$, and a set $A$ of arms, the stochastic bandit in which arm $a$ has the law $P_a$ if
$a \in A$ and $Q_a$ otherwise. The law of an arm is that of the observation the policy receives when
it plays the arm.

Source: introduced here, for the statements on grouped arms. -/
noncomputable def groupBandit (P Q : Fin K → Measure ℝ) [∀ a, IsProbabilityMeasure (P a)]
    [∀ a, IsProbabilityMeasure (Q a)] (A : Finset (Fin K)) : StochasticBandit K where
  law a := if a ∈ A then P a else Q a
  isProbabilityMeasure_law a := by
    by_cases ha : a ∈ A
    · simp only [ha, ↓reduceIte]; infer_instance
    · simp only [ha, ↓reduceIte]; infer_instance

/-! ### Changing the laws of arms that are not played -/

-- The histories of `n` rounds in which no arm of `A` is played.
private def avoid (A : Finset (Fin K)) (n : ℕ) : Set (History K n) := {h | ∀ t, (h t).1 ∉ A}

private theorem measurableSet_avoid (A : Finset (Fin K)) (n : ℕ) :
    MeasurableSet (avoid A n) := by
  have : avoid A n = ⋂ t, (fun h : History K n ↦ (h t).1) ⁻¹' (↑A)ᶜ := by
    ext h
    simp [avoid]
  rw [this]
  exact MeasurableSet.iInter fun t ↦
    (measurable_pi_apply t).fst (Set.toFinite _).measurableSet

/-- **Two bandits that agree outside a set of arms give the same law to the histories that avoid
it.** Let $\nu$ and $\nu'$ be stochastic bandits with $K$ arms and $A$ a set of arms such that every
arm outside $A$ has the same law under $\nu$ and under $\nu'$. For every policy $\pi$ and every
number $n$ of rounds, the laws of the histories of $n$ rounds of $\pi$ on $\nu$ and on $\nu'$,
restricted to the histories in which no arm of $A$ is played, are equal.

Source: derived here. -/
theorem canonicalLaw_restrict_eq (ν ν' : StochasticBandit K) (π : Policy K)
    (A : Finset (Fin K)) (hνν' : ∀ a ∉ A, ν.law a = ν'.law a) (n : ℕ) :
    (canonicalLaw ν π n).restrict {h | ∀ t, (h t).1 ∉ A} =
      (canonicalLaw ν' π n).restrict {h | ∀ t, (h t).1 ∉ A} := by
  change (canonicalLaw ν π n).restrict (avoid A n) = (canonicalLaw ν' π n).restrict (avoid A n)
  induction n with
  | zero => rfl
  | succ n ih =>
    set G : Set (History K n × Fin K) := avoid A n ×ˢ (↑A : Set (Fin K))ᶜ with hG
    have hGm : MeasurableSet G := (measurableSet_avoid A n).prod (Set.toFinite _).measurableSet
    have hpre : (fun p : (History K n × Fin K) × ℝ ↦
        (Fin.snoc p.1.1 (p.1.2, p.2) : History K (n + 1))) ⁻¹' avoid A (n + 1) =
        G ×ˢ Set.univ := by
      ext p
      simp only [avoid, Set.mem_preimage, Set.mem_ofPred, hG, Set.mem_prod, Set.mem_univ,
        and_true, Set.mem_compl_iff, Finset.mem_coe]
      constructor
      · intro h
        refine ⟨fun t ↦ ?_, ?_⟩
        · simpa using h t.castSucc
        · simpa using h (Fin.last n)
      · rintro ⟨h1, h2⟩ t
        induction t using Fin.lastCases with
        | last => simpa using h2
        | cast t => simpa using h1 t
    -- The joint laws of the history and the next arm agree on `G`.
    have hG' : (canonicalLaw ν π n ⊗ₘ π.kernel n).restrict G =
        (canonicalLaw ν' π n ⊗ₘ π.kernel n).restrict G := by
      have hsplit : G = (Set.univ ×ˢ (↑A : Set (Fin K))ᶜ) ∩ (avoid A n ×ˢ Set.univ) := by
        rw [hG, Set.prod_inter_prod, Set.inter_univ, Set.univ_inter]
      rw [hsplit, ← Measure.restrict_restrict' ((measurableSet_avoid A n).prod
          MeasurableSet.univ),
        ← Measure.restrict_restrict' (s := Set.univ ×ˢ (↑A : Set (Fin K))ᶜ)
          ((measurableSet_avoid A n).prod MeasurableSet.univ),
        Set.prod_univ, restrict_fst_joint _ _ (measurableSet_avoid A n),
        restrict_fst_joint _ _ (measurableSet_avoid A n), ih]
    rw [canonicalLaw_succ, canonicalLaw_succ, Measure.restrict_map (History.measurable_snoc n)
        (measurableSet_avoid A (n + 1)), Measure.restrict_map (History.measurable_snoc n)
        (measurableSet_avoid A (n + 1)), hpre, Set.prod_univ, restrict_fst_joint _ _ hGm,
      restrict_fst_joint _ _ hGm, hG']
    congr 1
    refine Measure.compProd_congr ?_
    filter_upwards [ae_restrict_mem hGm] with p hp
    rw [StochasticBandit.rewardKernel_apply, StochasticBandit.rewardKernel_apply]
    exact hνν' p.2 hp.2

/-! ### Cyclic blocks of arms -/

-- The block of the `s` arms `j, j + 1, …, j + s - 1`, counted modulo `K`.
private def block (s : ℕ) (j : Fin K) : Finset (Fin K) := {a | ((a - j : Fin K) : ℕ) < s}

-- The arms `d` with `d < s`, of which there are `s` when `s ≤ K`.
private theorem card_val_lt {s : ℕ} (hsK : s ≤ K) : #{d : Fin K | (d : ℕ) < s} = s := by
  rw [Fin.card_filter_val_lt]
  exact min_eq_right hsK

-- A block has `s` arms when `s ≤ K`.
private theorem card_block [NeZero K] {s : ℕ} (hsK : s ≤ K) (j : Fin K) : #(block s j) = s := by
  conv_rhs => rw [← card_val_lt hsK]
  rw [block]
  exact card_bij (fun a _ ↦ a - j) (by simp) (fun a _ b _ h ↦ by simpa using h)
    fun d hd ↦ ⟨d + j, by simpa using hd, by simp⟩

-- Each arm lies in exactly `s` blocks when `s ≤ K`.
private theorem card_mem_block [NeZero K] {s : ℕ} (hsK : s ≤ K) (a : Fin K) :
    #{j | a ∈ block s j} = s := by
  conv_rhs => rw [← card_val_lt hsK]
  simp only [block, mem_filter, mem_univ, true_and]
  exact card_bij (fun j _ ↦ a - j) (by simp) (fun i _ j _ h ↦ by simpa using h)
    fun d hd ↦ ⟨a - d, by simpa using hd, by simp⟩

-- Summing a function over the arms of every block counts each arm `s` times.
private theorem sum_sum_block [NeZero K] {s : ℕ} (hsK : s ≤ K) (f : Fin K → ℝ) :
    ∑ j, ∑ a ∈ block s j, f a = s * ∑ a, f a := by
  calc ∑ j, ∑ a ∈ block s j, f a = ∑ j, ∑ a, if a ∈ block s j then f a else 0 :=
        sum_congr rfl fun j _ ↦ by rw [← sum_filter]; simp
    _ = ∑ a, ∑ j, if a ∈ block s j then f a else 0 := sum_comm
    _ = ∑ a, (#{j | a ∈ block s j} : ℝ) * f a := by
        refine sum_congr rfl fun a _ ↦ ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul]
    _ = s * ∑ a, f a := by
        simp only [card_mem_block hsK, mul_sum]

-- Some block of `s` arms carries at most the fraction `s / K` of the total of a function.
private theorem exists_block_le [NeZero K] {s : ℕ} (hsK : s ≤ K) (f : Fin K → ℝ) :
    ∃ j, ∑ a ∈ block s j, f a ≤ s / K * ∑ a, f a := by
  by_contra h
  simp only [not_exists, not_le] at h
  have hK : (0 : ℝ) < K := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne K)
  have h1 : ∑ j : Fin K, s / K * ∑ a, f a < ∑ j, ∑ a ∈ block s j, f a :=
    sum_lt_sum_of_nonempty univ_nonempty fun j _ ↦ h j
  rw [sum_sum_block hsK, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  field_simp at h1
  linarith

/-! ### Counting the plays in a set of arms -/

-- The plays of the arms of `B` in a history: the sum of their pull counts.
private theorem sum_pullCount_eq_card (B : Finset (Fin K)) {n : ℕ} (h : History K n) :
    ∑ a ∈ B, pullCount a h = #{t | (h t).1 ∈ B} := by
  rw [card_filter]
  simp only [pullCount_eq_sum]
  rw [sum_comm]
  refine sum_congr rfl fun t _ ↦ ?_
  rw [sum_ite_eq]

-- The expected number of plays in `B` is the sum over the rounds of the probability that the
-- round plays an arm of `B`.
private theorem integral_sum_pullCount (μ : Measure (History K n)) [IsProbabilityMeasure μ]
    (B : Finset (Fin K)) :
    ∫ h, (∑ a ∈ B, (pullCount a h : ℝ)) ∂μ = ∑ t : Fin n, μ.real {h | (h t).1 ∈ B} := by
  have hpt : ∀ h : History K n, (∑ a ∈ B, (pullCount a h : ℝ)) =
      ∑ t : Fin n, {h : History K n | (h t).1 ∈ B}.indicator 1 h := by
    intro h
    rw [← Nat.cast_sum, sum_pullCount_eq_card, card_filter, Nat.cast_sum]
    refine sum_congr rfl fun t _ ↦ ?_
    by_cases ht : (h t).1 ∈ B <;> simp [ht]
  simp_rw [hpt]
  rw [integral_finsetSum _ fun t _ ↦ ?_]
  · refine sum_congr rfl fun t _ ↦ ?_
    exact integral_indicator_one ((measurable_pi_apply t).fst (Set.toFinite _).measurableSet)
  · exact (integrable_const (1 : ℝ)).indicator
      ((measurable_pi_apply t).fst (Set.toFinite _).measurableSet)

-- Pull counts are integrable under a probability measure on histories.
private theorem integrable_sum_pullCount (μ : Measure (History K n)) [IsProbabilityMeasure μ]
    (B : Finset (Fin K)) : Integrable (fun h ↦ ∑ a ∈ B, (pullCount a h : ℝ)) μ :=
  integrable_finsetSum _ fun a _ ↦ integrable_pullCount μ a

-- Some block of `s` arms is played at most `s n / K` times in expectation.
private theorem exists_block_integral_le [NeZero K] {s : ℕ} (hsK : s ≤ K)
    (μ : Measure (History K n)) [IsProbabilityMeasure μ] :
    ∃ j, ∫ h, (∑ a ∈ block s j, (pullCount a h : ℝ)) ∂μ ≤ s * n / K := by
  obtain ⟨j, hj⟩ := exists_block_le hsK fun a ↦ ∫ h, (pullCount a h : ℝ) ∂μ
  refine ⟨j, ?_⟩
  rw [integral_finsetSum _ fun a _ ↦ integrable_pullCount μ a]
  have htot : ∑ a, ∫ h, (pullCount a h : ℝ) ∂μ = n := by
    rw [← integral_finsetSum _ fun a _ ↦ integrable_pullCount μ a]
    simp_rw [← Nat.cast_sum, sum_pullCount]
    simp
  rw [htot] at hj
  calc _ ≤ (s : ℝ) / K * n := hj
    _ = s * n / K := by ring

/-! ### The price of the search -/

-- If the arms of `A` are played at most `1/2` times in expectation in `n` rounds, then with
-- probability at least `1/2` none of them is played.
private theorem half_le_real_avoid (μ : Measure (History K n)) [IsProbabilityMeasure μ]
    (A : Finset (Fin K)) (hA : ∫ h, (∑ a ∈ A, (pullCount a h : ℝ)) ∂μ ≤ 1 / 2) :
    1 / 2 ≤ μ.real (avoid A n) := by
  have hm := measurableSet_avoid A n
  have hle : ∀ h, (avoid A n)ᶜ.indicator (1 : History K n → ℝ) h ≤
      ∑ a ∈ A, (pullCount a h : ℝ) := by
    intro h
    by_cases hh : h ∈ avoid A n
    · rw [Set.indicator_of_notMem (by simpa using hh)]
      exact sum_nonneg fun a _ ↦ Nat.cast_nonneg _
    · rw [Set.indicator_of_mem (by simpa using hh), Pi.one_apply]
      simp only [avoid, Set.mem_ofPred, not_forall, not_not] at hh
      obtain ⟨t, ht⟩ := hh
      rw [← Nat.cast_sum, sum_pullCount_eq_card, Nat.one_le_cast, Nat.one_le_iff_ne_zero]
      exact (card_pos.2 ⟨t, by simpa using ht⟩).ne'
  have h1 : μ.real (avoid A n)ᶜ ≤ 1 / 2 := by
    rw [← integral_indicator_one hm.compl]
    exact (integral_mono ((integrable_const (1 : ℝ)).indicator hm.compl)
      (integrable_sum_pullCount μ A) hle).trans hA
  rw [measureReal_compl hm, probReal_univ] at h1
  linarith

-- If the first `t ≤ T` rounds of a history play no arm of `A`, the arms outside `A` are played
-- at least `t` times.
private theorem le_sum_pullCount_compl {T t : ℕ} (htT : t ≤ T) (A : Finset (Fin K))
    (h : History K T) (hh : Fin.take t htT h ∈ avoid A t) :
    (t : ℝ) ≤ ∑ a ∈ Aᶜ, (pullCount a h : ℝ) := by
  rw [← Nat.cast_sum, sum_pullCount_eq_card, Nat.cast_le]
  calc t = #{r : Fin T | (r : ℕ) < t} := by
        rw [Fin.card_filter_val_lt]
        exact (min_eq_right htT).symm
    _ ≤ #{r | (h r).1 ∈ Aᶜ} := by
        refine card_le_card fun r hr ↦ ?_
        simp only [mem_filter, mem_univ, true_and] at hr ⊢
        have := hh ⟨r, hr⟩
        rw [Fin.take_apply] at this
        simpa using this

-- From the policy's point of view, the arms outside `A` are played at least `t` times with
-- the probability that the first `t` rounds avoid `A`.
private theorem mul_real_avoid_le (ν : StochasticBandit K) (π : Policy K) {T t : ℕ}
    (htT : t ≤ T) (A : Finset (Fin K)) :
    t * (canonicalLaw ν π t).real (avoid A t) ≤
      ∫ h, (∑ a ∈ Aᶜ, (pullCount a h : ℝ)) ∂canonicalLaw ν π T := by
  have hm : MeasurableSet (Fin.take t htT ⁻¹' avoid A t : Set (History K T)) :=
    History.measurable_take t htT (measurableSet_avoid A t)
  have hreal : (canonicalLaw ν π t).real (avoid A t) =
      (canonicalLaw ν π T).real (Fin.take t htT ⁻¹' avoid A t) := by
    rw [← map_take_canonicalLaw ν π htT, measureReal_def, measureReal_def,
      Measure.map_apply (History.measurable_take t htT) (measurableSet_avoid A t)]
  rw [hreal, ← integral_indicator_one hm, ← integral_const_mul]
  refine integral_mono (((integrable_const (1 : ℝ)).indicator hm).const_mul _)
    (integrable_sum_pullCount _ _) fun h ↦ ?_
  by_cases hh : h ∈ Fin.take t htT ⁻¹' avoid A t
  · rw [Set.indicator_of_mem hh, Pi.one_apply, mul_one]
    exact le_sum_pullCount_compl htT A h hh
  · rw [Set.indicator_of_notMem hh, mul_zero]
    exact sum_nonneg fun a _ ↦ Nat.cast_nonneg _

-- The integer part of `K / (2s)` is at least `K / (4s)` when `2s ≤ K`.
private theorem div_le_nat_div {K s : ℕ} (hs : 1 ≤ s) (hsK : 2 * s ≤ K) :
    (K : ℝ) / (4 * s) ≤ (K / (2 * s) : ℕ) := by
  have hq := Nat.div_add_mod K (2 * s)
  have hr := Nat.mod_lt K (show 0 < 2 * s by omega)
  have h1 : 1 ≤ K / (2 * s) := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  have h2 : K ≤ 4 * s * (K / (2 * s)) := by nlinarith
  rw [div_le_iff₀ (by positivity)]
  exact_mod_cast (show K ≤ (K / (2 * s)) * (4 * s) by linarith)

/-- **For $K$ arms, $1 \le s \le K/2$, any observation laws, every policy and every horizon $T$,
some group of $s$ arms makes the other arms played at least $\min(T, K/s)/8$ times in expectation.**
Let $K$ arms be given, an integer $s$ with $1 \le s \le K/2$, and for each arm $a$ two probability
laws $P_a$ and $Q_a$ on $\mathbb{R}$. For a set $A$ of arms, let $\nu_A$ be the bandit in which arm
$a$ has the law $P_a$ if $a \in A$ and $Q_a$ otherwise; the law of an arm is that of the observation
received when the arm is played, so it may encode an outcome as well as a reward. For every policy
$\pi$ and every horizon $T$, some set $A$ of $s$ arms satisfies:
1. $\mathbb{E}_{\nu_A, \pi}\bigl[\sum_{a \notin A} T_a(T)\bigr] \ge \frac18 \min(T, K/s)$, where
   $T_a(T)$ is the number of plays of arm $a$ in the first $T$ rounds;
2. if every $P_a$ and $Q_a$ has a finite mean, the means of the $P_a$ are all equal to $m$ and
   the means of the $Q_a$ are at most $m - \Delta$, with $\Delta \ge 0$, then the regret of $\pi$ on
   $\nu_A$ over $T$ rounds, that is $T$ times the largest mean minus the expected sum of the means
   of the arms played, is at least $\frac{\Delta}{8} \min(T, K/s)$.

The policy may know the two families of laws and the size $s$, but not the set $A$. The bound holds
for all laws, so also when each observation reveals the outcome of the arm, and even whether the arm
belongs to $A$: until an arm of $A$ is played, the observations have the same law as when no arm is
in $A$.

Source: [Y. Song, J. Kempe and R. Munos, *Outcome-based Exploration for LLM
Reasoning*][song2025outcome], whose lower bound states, for outcomes observed with every play and
for every size $s$ of the optimal group, that some instance has regret at least a universal constant
times $\Delta \min(T, K/s)$. The condition $s \le K/2$ is added here: for $s = K$ every arm is
optimal and the regret is $0$, and the proof in the source uses $s \le K/4$. That proof also bounds
$(1 - 2s/K)^{K/(4s)}$ below by $e^{-1/2}$, whereas this number is at most $e^{-1/2}$, and at least
$1/2$ for $s \le K/4$; only the constant is affected. Derived here: the statement for $s \le K/2$,
with the explicit constant $1/8$ and for arbitrary observation laws, with its proof by averaging
over cyclic blocks of arms. -/
theorem exists_le_integral_pullCount_compl [NeZero K] {s : ℕ} (hs : 1 ≤ s) (hsK : 2 * s ≤ K)
    (P Q : Fin K → Measure ℝ) [∀ a, IsProbabilityMeasure (P a)]
    [∀ a, IsProbabilityMeasure (Q a)] (π : Policy K) (T : ℕ) :
    ∃ A : Finset (Fin K), #A = s ∧
      min (T : ℝ) (K / s) / 8 ≤
        ∫ h, (∑ a ∈ Aᶜ, (pullCount a h : ℝ)) ∂canonicalLaw (groupBandit P Q A) π T ∧
      ∀ m Δ : ℝ, 0 ≤ Δ → (∀ a, Integrable (fun x ↦ x) (P a)) →
        (∀ a, Integrable (fun x ↦ x) (Q a)) → (∀ a, ∫ x, x ∂P a = m) →
        (∀ a, ∫ x, x ∂Q a ≤ m - Δ) →
        Δ * (min (T : ℝ) (K / s) / 8) ≤ regret (groupBandit P Q A) π T := by
  set t := min T (K / (2 * s)) with ht
  have htT : t ≤ T := min_le_left _ _
  have hK : (0 : ℝ) < K := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne K)
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  -- A block that the policy rarely plays when every arm has its law from `Q`.
  obtain ⟨j, hj⟩ := exists_block_integral_le (by omega : s ≤ K)
    (canonicalLaw (groupBandit P Q ∅) π t)
  set A := block s j with hA
  have hhalf : s * (t : ℝ) / K ≤ 1 / 2 := by
    rw [div_le_iff₀ hK]
    have : 2 * s * t ≤ K := by
      have h1 : t ≤ K / (2 * s) := min_le_right _ _
      calc 2 * s * t ≤ 2 * s * (K / (2 * s)) := Nat.mul_le_mul_left _ h1
        _ ≤ K := Nat.mul_div_le K (2 * s)
    have : (2 * s * t : ℝ) ≤ K := by exact_mod_cast this
    linarith
  have h0 := half_le_real_avoid _ A (hj.trans hhalf)
  -- The two bandits agree outside `A`, so the first `t` rounds avoid `A` with the same
  -- probability.
  have hsame : (canonicalLaw (groupBandit P Q A) π t).real (avoid A t) =
      (canonicalLaw (groupBandit P Q ∅) π t).real (avoid A t) := by
    have hr := canonicalLaw_restrict_eq (groupBandit P Q A) (groupBandit P Q ∅) π A
      (fun a ha ↦ by simp [groupBandit, ha]) t
    have := congrArg (fun μ : Measure (History K t) ↦ μ.real Set.univ) hr
    simpa [Measure.real, Measure.restrict_apply MeasurableSet.univ, avoid] using this
  have hmain := mul_real_avoid_le (groupBandit P Q A) π htT A
  rw [hsame] at hmain
  have hbound : min (T : ℝ) (K / s) / 8 ≤ t * (1 / 2) := by
    rcases le_total T (K / (2 * s)) with hT | hT
    · rw [ht, min_eq_left hT]
      have : min (T : ℝ) (K / s) ≤ T := min_le_left _ _
      linarith
    · rw [ht, min_eq_right hT]
      have h1 := div_le_nat_div hs hsK
      have h2 : min (T : ℝ) (K / s) ≤ K / s := min_le_right _ _
      have h3 : (K : ℝ) / (4 * s) = K / s / 4 := by field_simp
      linarith
  have hcount : min (T : ℝ) (K / s) / 8 ≤
      ∫ h, (∑ a ∈ Aᶜ, (pullCount a h : ℝ)) ∂canonicalLaw (groupBandit P Q A) π T :=
    hbound.trans ((mul_le_mul_of_nonneg_left h0 (Nat.cast_nonneg _)).trans hmain)
  refine ⟨A, card_block (by omega) j, hcount, fun m Δ hΔ hPi hQi hPm hQm ↦ ?_⟩
  -- The regret.
  set ν := groupBandit P Q A
  have hlaw : ∀ a, ν.law a = if a ∈ A then P a else Q a := fun a ↦ rfl
  have hfin : ν.HasFiniteMeans := fun a ↦ by
    rw [hlaw]
    split_ifs
    · exact hPi a
    · exact hQi a
  have hmean : ∀ a, ν.mean a = if a ∈ A then m else ∫ x, x ∂Q a := fun a ↦ by
    simp only [StochasticBandit.mean, hlaw]
    split_ifs
    · exact hPm a
    · rfl
  obtain ⟨a₀, ha₀⟩ : A.Nonempty := by
    rw [← card_pos, card_block (by omega) j]
    omega
  have hmax : m ≤ ν.maxMean := by
    have := ν.mean_le_maxMean a₀
    rw [hmean] at this
    simpa [ha₀] using this
  rw [regret_eq_sum_sub_mul_integral_pullCount ν π hfin T,
    ← sum_add_sum_compl A]
  have hA0 : 0 ≤ ∑ i ∈ A, (ν.maxMean - ν.mean i) * ∫ h, (pullCount i h : ℝ) ∂canonicalLaw ν π T :=
    sum_nonneg fun i _ ↦ mul_nonneg (sub_nonneg.2 (ν.mean_le_maxMean i))
      (integral_nonneg fun h ↦ Nat.cast_nonneg _)
  have hAc : Δ * ∫ h, (∑ a ∈ Aᶜ, (pullCount a h : ℝ)) ∂canonicalLaw ν π T ≤
      ∑ i ∈ Aᶜ, (ν.maxMean - ν.mean i) * ∫ h, (pullCount i h : ℝ) ∂canonicalLaw ν π T := by
    rw [integral_finsetSum _ fun a _ ↦ integrable_pullCount _ a, mul_sum]
    refine sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_right ?_
      (integral_nonneg fun h ↦ Nat.cast_nonneg _)
    have hi' : i ∉ A := by simpa using hi
    rw [hmean]
    simp only [hi', ↓reduceIte]
    linarith [hQm i]
  have := mul_le_mul_of_nonneg_left hcount hΔ
  linarith

/-! ### Rewards only -/

-- The binary relative entropy of Bernoulli laws with means `1/2` and `1/2 + Δ`, for
-- `0 < Δ ≤ 1/4`, is at most `(8/3) Δ²`: it is `-log (1 - 4Δ²) / 2`, and
-- `-log (1 - x) ≤ x / (1 - x)`.
private theorem klDiv_bernoulli_le {Δ : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ ≤ 1 / 4)
    (p₀ p₁ : unitInterval) (hp₀ : (p₀ : ℝ) = 1 / 2) (hp₁ : (p₁ : ℝ) = 1 / 2 + Δ) :
    InformationTheory.klDiv (bernoulliMeasure (1 : ℝ) 0 p₀) (bernoulliMeasure (1 : ℝ) 0 p₁) ≤
      ENNReal.ofReal (8 / 3 * Δ ^ 2) := by
  have hne1 : p₁ ≠ 1 := fun h ↦ by
    have := congrArg (fun q : unitInterval ↦ (q : ℝ)) h
    simp only [hp₁, Set.Icc.coe_one] at this
    linarith
  have hne0 : p₁ ≠ 0 := fun h ↦ by
    have := congrArg (fun q : unitInterval ↦ (q : ℝ)) h
    simp only [hp₁, Set.Icc.coe_zero] at this
    linarith
  rw [MathlibExt.InformationTheory.klDiv_bernoulliMeasure one_ne_zero,
    MathlibExt.InformationTheory.binaryRelativeEntropy_eq_ofReal p₀ p₁
      (fun h ↦ absurd h hne0) (fun h ↦ absurd h hne1)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [hp₀, hp₁]
  have ha : (0 : ℝ) < 1 / 2 / (1 / 2 + Δ) := by positivity
  have hb : (0 : ℝ) < (1 - 1 / 2) / (1 - (1 / 2 + Δ)) := div_pos (by norm_num) (by linarith)
  have hab : 1 / 2 / (1 / 2 + Δ) * ((1 - 1 / 2) / (1 - (1 / 2 + Δ))) =
      1 / (1 - 4 * Δ ^ 2) := by
    have e1 : (1 : ℝ) / 2 + Δ = (1 + 2 * Δ) / 2 := by ring
    have e2 : (1 : ℝ) - (1 / 2 + Δ) = (1 - 2 * Δ) / 2 := by ring
    have e3 : (1 : ℝ) - 4 * Δ ^ 2 = (1 + 2 * Δ) * (1 - 2 * Δ) := by ring
    have h1 : (1 : ℝ) + 2 * Δ ≠ 0 := by linarith
    have h2 : (1 : ℝ) - 2 * Δ ≠ 0 := by linarith
    rw [e2, e1, e3]
    field_simp
    ring
  have hlog := Real.log_le_sub_one_of_pos (mul_pos ha hb)
  rw [Real.log_mul ha.ne' hb.ne', hab] at hlog
  have h4 : 4 * Δ ^ 2 ≤ 1 / 4 := by nlinarith
  have hfrac : 1 / (1 - 4 * Δ ^ 2) - 1 ≤ 16 / 3 * Δ ^ 2 := by
    rw [div_sub_one (by linarith), div_le_iff₀ (by linarith)]
    nlinarith
  have : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [this]
  nlinarith

-- Under every policy, pull counts only grow with the horizon.
private theorem integral_sum_pullCount_mono (ν : StochasticBandit K) (π : Policy K) {t T : ℕ}
    (htT : t ≤ T) (B : Finset (Fin K)) :
    ∫ h, (∑ a ∈ B, (pullCount a h : ℝ)) ∂canonicalLaw ν π t ≤
      ∫ h, (∑ a ∈ B, (pullCount a h : ℝ)) ∂canonicalLaw ν π T := by
  have hf : Measurable fun h : History K t ↦ ∑ a ∈ B, (pullCount a h : ℝ) :=
    Finset.measurable_sum B fun a _ ↦ (measurable_of_countable (Nat.cast : ℕ → ℝ)).comp
      (measurable_pullCount a)
  rw [← map_take_canonicalLaw ν π htT, integral_map (History.measurable_take t htT).aemeasurable
    hf.aestronglyMeasurable]
  have hint : Integrable (fun h : History K T ↦
      ∑ a ∈ B, (pullCount a (Fin.take t htT h) : ℝ)) (canonicalLaw ν π T) := by
    refine Integrable.of_bound (C := (t : ℝ) * #B)
      (hf.comp (History.measurable_take t htT)).aestronglyMeasurable (ae_of_all _ fun h ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sum_nonneg fun a _ ↦ Nat.cast_nonneg _)]
    calc ∑ a ∈ B, (pullCount a (Fin.take t htT h) : ℝ) ≤ ∑ a ∈ B, (t : ℝ) :=
          sum_le_sum fun a _ ↦ by exact_mod_cast pullCount_le a _
      _ = t * #B := by rw [sum_const, nsmul_eq_mul, mul_comm]
  refine integral_mono hint (integrable_sum_pullCount _ _) fun h ↦ ?_
  simp only [← Nat.cast_sum, sum_pullCount_eq_card, Nat.cast_le]
  refine card_le_card_of_injOn (fun r ↦ Fin.castLE htT r) (fun r hr ↦ ?_)
    (fun r _ r' _ h ↦ Fin.castLE_injective htT h)
  simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred] at hr ⊢
  rwa [Fin.take_apply] at hr

-- The core of Theorem 2: for a horizon `t ≤ 3K / (64 s Δ²)`, some block `A` of `s` arms has
-- its complement played at least `t / 4` times in expectation.
private theorem exists_block_quarter_le [NeZero K] {s : ℕ} (hs : 1 ≤ s) (hsK : 2 * s ≤ K)
    {Δ : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ ≤ 1 / 4) (p₀ p₁ : unitInterval) (hp₀ : (p₀ : ℝ) = 1 / 2)
    (hp₁ : (p₁ : ℝ) = 1 / 2 + Δ) (π : Policy K) {t : ℕ}
    (ht : (t : ℝ) ≤ 3 * K / (64 * s * Δ ^ 2)) :
    ∃ j, (t : ℝ) / 4 ≤ ∫ h, (∑ a ∈ (block s j)ᶜ, (pullCount a h : ℝ)) ∂canonicalLaw
      (groupBandit (fun _ ↦ bernoulliMeasure (1 : ℝ) 0 p₁)
        (fun _ ↦ bernoulliMeasure (1 : ℝ) 0 p₀) (block s j)) π t := by
  have hK : (0 : ℝ) < K := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne K)
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  set P₁ : Fin K → Measure ℝ := fun _ ↦ bernoulliMeasure (1 : ℝ) 0 p₁
  set P₀ : Fin K → Measure ℝ := fun _ ↦ bernoulliMeasure (1 : ℝ) 0 p₀
  set ν₀ := groupBandit P₁ P₀ ∅
  obtain ⟨j, hj⟩ := exists_block_integral_le (by omega : s ≤ K) (canonicalLaw ν₀ π t)
  refine ⟨j, ?_⟩
  set A := block s j
  set νA := groupBandit P₁ P₀ A
  set μ₀ := canonicalLaw ν₀ π t
  set μA := canonicalLaw νA π t
  -- The divergence between the two canonical laws.
  have hKL : InformationTheory.klDiv μ₀ μA ≤ ENNReal.ofReal (1 / 8) := by
    obtain ⟨hdec, hcount⟩ := klDiv_canonicalLaw_eq_sum ν₀ νA π t
    rw [hdec]
    have hterm : ∀ i, (∑ r : Fin t, μ₀ {h | (h r).1 = i}) *
        InformationTheory.klDiv (ν₀.law i) (νA.law i) ≤
        (if i ∈ A then
          ENNReal.ofReal ((∫ h, (pullCount i h : ℝ) ∂μ₀) * (8 / 3 * Δ ^ 2)) else 0) := by
      intro i
      by_cases hi : i ∈ A
      · simp only [hi, ↓reduceIte]
        rw [hcount i, ENNReal.ofReal_mul (integral_nonneg fun h ↦ Nat.cast_nonneg _),
          ofReal_integral_eq_lintegral_ofReal (integrable_pullCount μ₀ i)
            (ae_of_all _ fun h ↦ Nat.cast_nonneg _)]
        refine mul_le_mul' (le_of_eq (lintegral_congr fun h ↦ by simp)) ?_
        have h0 : ν₀.law i = bernoulliMeasure (1 : ℝ) 0 p₀ := by simp [ν₀, groupBandit, P₀]
        have h1 : νA.law i = bernoulliMeasure (1 : ℝ) 0 p₁ := by simp [νA, groupBandit, P₁, hi]
        rw [h0, h1]
        exact klDiv_bernoulli_le hΔ0 hΔ1 p₀ p₁ hp₀ hp₁
      · have h01 : ν₀.law i = νA.law i := by simp [ν₀, νA, groupBandit, hi]
        simp only [hi, ↓reduceIte]
        rw [h01, InformationTheory.klDiv_self, mul_zero]
    calc ∑ i, (∑ r : Fin t, μ₀ {h | (h r).1 = i}) * InformationTheory.klDiv (ν₀.law i) (νA.law i)
        ≤ ∑ i, (if i ∈ A then
            ENNReal.ofReal ((∫ h, (pullCount i h : ℝ) ∂μ₀) * (8 / 3 * Δ ^ 2)) else 0) :=
          sum_le_sum fun i _ ↦ hterm i
      _ = ∑ i ∈ A, ENNReal.ofReal ((∫ h, (pullCount i h : ℝ) ∂μ₀) * (8 / 3 * Δ ^ 2)) := by
          rw [sum_ite_mem, univ_inter]
      _ = ENNReal.ofReal (∑ i ∈ A, (∫ h, (pullCount i h : ℝ) ∂μ₀) * (8 / 3 * Δ ^ 2)) :=
          (ENNReal.ofReal_sum_of_nonneg fun i _ ↦
            mul_nonneg (integral_nonneg fun h ↦ Nat.cast_nonneg _) (by positivity)).symm
      _ ≤ ENNReal.ofReal (1 / 8) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [← sum_mul, ← integral_finsetSum _ fun a _ ↦ integrable_pullCount μ₀ a]
          have h1 : (∫ h, (∑ a ∈ A, (pullCount a h : ℝ)) ∂μ₀) * (8 / 3 * Δ ^ 2) ≤
              s * t / K * (8 / 3 * Δ ^ 2) := mul_le_mul_of_nonneg_right hj (by positivity)
          have h2 : (s : ℝ) * t / K * (8 / 3 * Δ ^ 2) ≤
              s * (3 * K / (64 * s * Δ ^ 2)) / K * (8 / 3 * Δ ^ 2) := by
            gcongr
          have h3 : (s : ℝ) * (3 * K / (64 * s * Δ ^ 2)) / K * (8 / 3 * Δ ^ 2) = 1 / 8 := by
            field_simp
            ring
          linarith
  -- Pinsker's inequality.
  have hfin : InformationTheory.klDiv μ₀ μA ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hKL
  have hTV : MathlibExt.Probability.TotalVariationDistance.totalVariationDist μ₀ μA ≤ 1 / 4 := by
    refine (MathlibExt.InformationTheory.MeasurePinsker.totalVariationDist_le_sqrt_klDiv
      hfin).trans ?_
    have h1 : (InformationTheory.klDiv μ₀ μA).toReal ≤ 1 / 8 := by
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hKL
      rwa [ENNReal.toReal_ofReal (by norm_num)] at this
    rw [show (1 : ℝ) / 4 = Real.sqrt (1 / 16) by
      rw [show (1 : ℝ) / 16 = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  -- The expected plays of `A` under the two laws.
  have hplays : ∫ h, (∑ a ∈ A, (pullCount a h : ℝ)) ∂μA ≤
      ∫ h, (∑ a ∈ A, (pullCount a h : ℝ)) ∂μ₀ + t / 4 := by
    rw [integral_sum_pullCount, integral_sum_pullCount]
    have hr : ∀ r : Fin t, μA.real {h | (h r).1 ∈ A} ≤ μ₀.real {h | (h r).1 ∈ A} + 1 / 4 := by
      intro r
      have hB : MeasurableSet {h : History K t | (h r).1 ∈ A} :=
        (measurable_pi_apply r).fst (Set.toFinite _).measurableSet
      have := MathlibExt.InformationTheory.MeasurePinsker.abs_sub_le_totalVariationDist
        (μ := μ₀) (ν := μA) hB
      rw [abs_le] at this
      linarith
    calc ∑ r : Fin t, μA.real {h | (h r).1 ∈ A} ≤
          ∑ r : Fin t, (μ₀.real {h | (h r).1 ∈ A} + 1 / 4) := sum_le_sum fun r _ ↦ hr r
      _ = _ := by rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  -- All plays add up to `t`.
  have htot : ∫ h, (∑ a ∈ A, (pullCount a h : ℝ)) ∂μA +
      ∫ h, (∑ a ∈ Aᶜ, (pullCount a h : ℝ)) ∂μA = t := by
    rw [← integral_add (integrable_sum_pullCount _ _) (integrable_sum_pullCount _ _)]
    simp_rw [sum_add_sum_compl, ← Nat.cast_sum, sum_pullCount]
    simp
  have hst : (s : ℝ) * t / K ≤ t / 2 := by
    rw [div_le_iff₀ hK]
    have : (2 * s : ℝ) ≤ K := by exact_mod_cast hsK
    nlinarith [Nat.cast_nonneg (α := ℝ) t]
  linarith

/-- **For $K$ arms, $1 \le s \le K/2$, Bernoulli rewards of mean $1/2 + \Delta$ on the group and
$1/2$ elsewhere with $0 < \Delta \le 1/4$, every policy and every horizon $T$, some group of $s$
arms gives regret at least $\min(\Delta T, K/(s\Delta))/200$.** Let $K$ arms be given, an integer
$s$ with $1 \le s \le K/2$ and $0 < \Delta \le 1/4$. For a set $A$ of arms, let $\nu_A$ be the
bandit whose arm $a$ gives Bernoulli rewards with mean $1/2 + \Delta$ if $a \in A$ and $1/2$
otherwise. For every policy $\pi$ and every horizon $T$, some set $A$ of $s$ arms is such that the
regret of $\pi$ on $\nu_A$ over $T$ rounds is at least $$\frac{1}{200} \min\Bigl(\Delta T,
\frac{K}{s \Delta}\Bigr).$$ The regret over $T$ rounds is $T$ times the largest mean minus the
expected sum of the means of the arms played.

Source: derived here, with the divergence decomposition and Pinsker's inequality, in the setting of
[Y. Song, J. Kempe and R. Munos, *Outcome-based Exploration for LLM Reasoning*][song2025outcome],
which states a lower bound only for observed outcomes. -/
theorem exists_le_regret_bernoulli_groupBandit [NeZero K] {s : ℕ} (hs : 1 ≤ s)
    (hsK : 2 * s ≤ K) {Δ : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ ≤ 1 / 4) (p₀ p₁ : unitInterval)
    (hp₀ : (p₀ : ℝ) = 1 / 2) (hp₁ : (p₁ : ℝ) = 1 / 2 + Δ) (π : Policy K) (T : ℕ) :
    ∃ A : Finset (Fin K), #A = s ∧
      min (Δ * T) (K / (s * Δ)) / 200 ≤
        regret (groupBandit (fun _ ↦ bernoulliMeasure (1 : ℝ) 0 p₁)
          (fun _ ↦ bernoulliMeasure (1 : ℝ) 0 p₀) A) π T := by
  have hK : (0 : ℝ) < K := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne K)
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  set x : ℝ := 3 * K / (64 * s * Δ ^ 2) with hx
  have hx1 : 1 ≤ x := by
    rw [hx, le_div_iff₀ (by positivity)]
    have : (2 * s : ℝ) ≤ K := by exact_mod_cast hsK
    have hsq : Δ ^ 2 ≤ 1 / 16 := by nlinarith
    have : 64 * s * Δ ^ 2 ≤ 64 * s * (1 / 16) := mul_le_mul_of_nonneg_left hsq (by positivity)
    linarith
  set t := min T ⌊x⌋₊ with ht
  have htT : t ≤ T := min_le_left _ _
  have htx : (t : ℝ) ≤ x :=
    (Nat.cast_le.2 (min_le_right _ _)).trans (Nat.floor_le (by linarith))
  obtain ⟨j, hj⟩ := exists_block_quarter_le hs hsK hΔ0 hΔ1 p₀ p₁ hp₀ hp₁ π htx
  set A := block s j
  set ν := groupBandit (fun _ ↦ bernoulliMeasure (1 : ℝ) 0 p₁)
    (fun _ ↦ bernoulliMeasure (1 : ℝ) 0 p₀) A
  refine ⟨A, card_block (by omega) j, ?_⟩
  -- The regret is `Δ` times the expected plays outside `A`.
  have hmean : ∀ a, ν.mean a = if a ∈ A then 1 / 2 + Δ else 1 / 2 := fun a ↦ by
    simp only [StochasticBandit.mean, ν, groupBandit]
    split_ifs <;> simp [integral_bernoulliMeasure, hp₀, hp₁]
  have hfin : ν.HasFiniteMeans := fun a ↦ by
    simp only [ν, groupBandit]
    split_ifs <;> exact integrable_bernoulliMeasure _ _ _ _
  obtain ⟨a₀, ha₀⟩ : A.Nonempty := by
    rw [← card_pos, card_block (by omega) j]
    omega
  have hmax : ν.maxMean = 1 / 2 + Δ := by
    refine le_antisymm ?_ ?_
    · obtain ⟨i, hi⟩ := ν.exists_mean_eq_maxMean
      rw [← hi, hmean]
      split_ifs <;> linarith
    · have := ν.mean_le_maxMean a₀
      rw [hmean] at this
      simpa [ha₀] using this
  have hreg : regret ν π T = Δ * ∫ h, (∑ a ∈ Aᶜ, (pullCount a h : ℝ)) ∂canonicalLaw ν π T := by
    rw [regret_eq_sum_sub_mul_integral_pullCount ν π hfin T, ← sum_add_sum_compl A,
      integral_finsetSum _ fun a _ ↦ integrable_pullCount _ a, mul_sum]
    have h1 : ∑ i ∈ A, (ν.maxMean - ν.mean i) * ∫ h, (pullCount i h : ℝ) ∂canonicalLaw ν π T =
        0 := sum_eq_zero fun i hi ↦ by rw [hmax, hmean]; simp [hi]
    rw [h1, zero_add]
    refine sum_congr rfl fun i hi ↦ ?_
    have hi' : i ∉ A := by simpa using hi
    rw [hmax, hmean]
    simp only [hi', ↓reduceIte]
    ring
  rw [hreg]
  have hmono := integral_sum_pullCount_mono ν π htT Aᶜ
  have hge : Δ * ((t : ℝ) / 4) ≤ Δ * ∫ h, (∑ a ∈ Aᶜ, (pullCount a h : ℝ)) ∂canonicalLaw ν π T :=
    mul_le_mul_of_nonneg_left (hj.trans hmono) hΔ0.le
  refine le_trans ?_ hge
  rcases le_total T ⌊x⌋₊ with hT | hT
  · rw [ht, min_eq_left hT]
    have h1 : min (Δ * T) (K / (s * Δ)) ≤ Δ * T := min_le_left _ _
    have h2 : 0 ≤ Δ * T := by positivity
    linarith
  · rw [ht, min_eq_right hT]
    have hfl : x / 2 ≤ ⌊x⌋₊ := by
      have h1 := Nat.lt_floor_add_one x
      have h2 : (1 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast Nat.one_le_floor_iff _ |>.2 hx1
      linarith
    have h1 : min (Δ * T) (K / (s * Δ)) ≤ K / (s * Δ) := min_le_right _ _
    have h2 : Δ * (x / 2 / 4) = 3 / 512 * (K / (s * Δ)) := by
      rw [hx]
      field_simp
      ring
    have h3 : Δ * (x / 2 / 4) ≤ Δ * ((⌊x⌋₊ : ℝ) / 4) := by gcongr
    have h4 : 0 ≤ K / (s * Δ) := by positivity
    linarith

end Cslib.MachineLearning.Bandit
