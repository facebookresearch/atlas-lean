/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Bandit.SeededPolicy
public import CSLibExt.MachineLearning.UCB.RegretBound
public import Mathlib.Topology.UnitInterval
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.ProductMeasure
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # ε-greedy: exploring at random on a schedule

A common exploration rule plays, in round `t = 0, 1, 2, …`, an arm drawn uniformly at random with
probability `ε_t`, and otherwise the arm that looks best: the least arm of largest empirical mean
of all its rewards so far. Arms not played yet count as larger than every played arm, so the greedy
choice tries them first; the random choice may also pick the best arm. Here ε-greedy is a seeded
policy of this library (`epsilonGreedy`): the seed gives, independently for each round, a coin with
probability `ε_t` of exploring and a uniformly random arm (`roundLaw`), and the greedy choice is
the arm chosen by UCB(δ) with `δ = 1`, whose exploration bonus `√(2 log(1/δ)/s)` is `0`.

The rewards are `1`-subgaussian: a reward `X` of an arm `i` with mean `μ_i` has
`E e^{λ(X - μ_i)} ≤ e^{λ²/2}` for every real `λ`, as for rewards in `[0, 1]`. Let `μ*` be the best
mean, `Δ_i = μ* - μ_i` the gaps, `m_t = ∑_{u < t} ε_u / k` the expected number of random plays of
each arm before round `t`, `b_i = 1 - e^{-Δ_i²/8}`, `E T_i(n)` the expected number of plays of the
arm `i` in `n` rounds (`expectedPullCount`) and `R_n` the expected regret, the expectations being
over the random choices and the rewards.

* `expectedPullCount_epsilonGreedy`: for every schedule, `E T_i(n) ≥ ∑_{t < n} ε_t / k` for every
  arm, `E T_i(n) ≤ ∑_{t < n} (ε_t / k + (2/b_i) e^{-b_i m_t})` for every arm with `Δ_i > 0`, and the
  regret lies between `(∑_{t < n} ε_t / k) ∑_i Δ_i` and `∑_i Δ_i ∑_{t < n} (ε_t / k + (2/b_i)
  e^{-b_i m_t})`. The term `ε_t / k` is the cost of the exploration in round `t`; the term
  `(2/b_i) e^{-b_i m_t}` bounds the probability of a wrong greedy choice, which decreases with the
  total exploration `m_t`. The bound is loose for small `n`.
* `expectedRegret_epsilonGreedy`: if `δ > 0` is at most every positive gap and
  `c ≥ 2 + 16/δ²`, the schedule `ε_t = min(1, ck/(t + 1))` gives
  `R_n ≤ ∑_i Δ_i c (ck + 4 + log n)`, at most of the order of `log n`; the condition on `c` is
  sufficient, and nothing is claimed for a smaller `c`. A constant schedule `ε` gives
  `R_n ≥ (ε/k) n ∑_i Δ_i`: with `ε > 0` the regret grows at least linearly when an arm is worse
  than another.

A greedy choice of a worse arm `j` in round `t` requires that `j` has not been played, or that its
empirical mean is at least `μ_j + Δ_j/2`, or that the empirical mean of a best arm is at most
`μ* - Δ_j/2`. On the reward stacks these are means of the first `T` entries of a stack, where the
number of plays `T` is at least the number `N` of random plays of the arm, which depends only on
the seed; so the probability is at most `∑_s P(N ≤ s) q^s ≤ E[q^N]/(1 - q)` with
`q = e^{-Δ_j²/8}`, and `E[q^N] = ∏_{u < t} (1 - (ε_u / k)(1 - q)) ≤ e^{-(1 - q) m_t}` because the
seeds of the rounds are independent.

## References

* P. Auer, N. Cesa-Bianchi and P. Fischer, *Finite-time analysis of the multiarmed bandit problem*,
  Machine Learning 47 (2002) 235–256 (not read; unverified)
-/

@[expose] public section

open Finset Real MeasureTheory ProbabilityTheory Cslib.MachineLearning.UCB
open scoped unitInterval

namespace Cslib.MachineLearning.Bandit.EpsilonGreedy

variable {k : ℕ}

/-! ### The policy -/

-- The law of the seed of one round: `(false, i)` (greedy choice) with probability `(1 - ε)/k`
-- and `(true, i)` (exploration of the arm `i`) with probability `ε/k`, for every arm `i`.
@[nolint docBlame]
noncomputable def roundLaw [NeZero k] (ε : I) : PMF (Bool × Fin k) :=
  PMF.ofFintype (fun o ↦ ENNReal.ofReal (if o.1 then (ε : ℝ) / k else (1 - ε) / k)) (by
    have hk : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
    have h0 : (0 : ℝ) ≤ ε := ε.2.1
    have h1 : (0 : ℝ) ≤ 1 - ε := sub_nonneg.2 ε.2.2
    rw [← ENNReal.ofReal_sum_of_nonneg fun o _ ↦ by split_ifs <;> positivity,
      Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    rw [← ENNReal.ofReal_one]
    congr 1
    field_simp
    ring)

-- ε-greedy with the schedule `ε` as a seeded policy: the seed `r` gives, for every round `t`, a
-- coin and an arm with law `roundLaw (ε t)`, independently over the rounds; in round `t + 1` the
-- policy plays the arm of the seed if the coin is `true`, and otherwise the least arm of largest
-- empirical mean, an arm not played yet counting as larger than every other.
@[nolint docBlame]
noncomputable def epsilonGreedy [NeZero k] (ε : ℕ → I) : SeededPolicy (ℕ → Bool × Fin k) k where
  seedLaw := Measure.infinitePi fun t ↦ (roundLaw (ε t)).toMeasure
  isProbabilityMeasure_seedLaw := inferInstance
  arm r t h := if (r t).1 then (r t).2 else ucbArm 1 h
  measurable_arm t := by
    have hg : Measurable fun q : History k t × (Bool × Fin k) ↦
        if q.2.1 then q.2.2 else ucbArm 1 q.1 :=
      measurable_from_prod_countable_left fun o ↦ by
        by_cases ho : o.1
        · simp only [ho, ↓reduceIte]; exact measurable_const
        · simp only [ho, ↓reduceIte, Bool.false_eq_true]; exact measurable_ucbArm (k := k) 1 t
    exact hg.comp (measurable_snd.prodMk ((measurable_pi_apply t).comp measurable_fst))

-- The expected number of plays of the arm `j` in `n` rounds of a seeded policy, averaged over the
-- seed.
@[nolint docBlame]
noncomputable def expectedPullCount {Ω : Type*} [MeasurableSpace Ω] (P : SeededPolicy Ω k)
    (ν : StochasticBandit k) (j : Fin k) (n : ℕ) : ℝ :=
  ∫ r, ∫ h, (pullCount j h : ℝ) ∂canonicalLaw ν (P.policy r) n ∂P.seedLaw

/-! ### Seeded policies on reward stacks -/

section Seeded

variable {Ω : Type*} [MeasurableSpace Ω] (P : SeededPolicy Ω k) (ν : StochasticBandit k)

-- The expected number of plays of an arm is the integral of its number of plays on the reward
-- stacks, under the product of the law of the seed and the law of the stacks.
private theorem expectedPullCount_eq (j : Fin k) (n : ℕ) :
    expectedPullCount P ν j n = ∫ q, (pullCount j (detRun (P.arm q.1) q.2 n) : ℝ)
      ∂(P.seedLaw.prod (stackLaw ν)) ∧
    Integrable (fun q : Ω × (ℕ → Fin k → ℝ) ↦ (pullCount j (detRun (P.arm q.1) q.2 n) : ℝ))
      (P.seedLaw.prod (stackLaw ν)) := by
  have hmeas : Measurable fun q : Ω × (ℕ → Fin k → ℝ) ↦
      (pullCount j (detRun (P.arm q.1) q.2 n) : ℝ) :=
    (measurable_of_countable Nat.cast).comp ((measurable_pullCount j).comp
      (P.measurable_detRun_arm n))
  have hint : Integrable (fun q : Ω × (ℕ → Fin k → ℝ) ↦
      (pullCount j (detRun (P.arm q.1) q.2 n) : ℝ)) (P.seedLaw.prod (stackLaw ν)) :=
    (integrable_const (n : ℝ)).mono' hmeas.aestronglyMeasurable (ae_of_all _ fun q ↦ by
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast pullCount_le j _)
  refine ⟨?_, hint⟩
  rw [integral_prod _ hint, expectedPullCount]
  refine integral_congr_ae (ae_of_all _ fun r ↦ ?_)
  exact integral_canonicalLaw_eq_integral_detRun ν (P.policy r) (P.measurable_arm_apply r)
    (fun _ ↦ rfl) n ((measurable_of_countable Nat.cast).comp (measurable_pullCount j))

-- The expected regret is the sum of the gaps times the expected numbers of plays.
private theorem expectedRegret_eq [NeZero k] (hν : ν.HasFiniteMeans) (n : ℕ) :
    P.expectedRegret ν n = ∑ j, (ν.maxMean - ν.mean j) * expectedPullCount P ν j n := by
  have hG : ∀ j, Integrable (fun r ↦ ∫ h, (pullCount j h : ℝ) ∂canonicalLaw ν (P.policy r) n)
      P.seedLaw := by
    intro j
    have h := ((expectedPullCount_eq P ν j n).2).integral_prod_left
    refine h.congr (ae_of_all _ fun r ↦ ?_)
    exact (integral_canonicalLaw_eq_integral_detRun ν (P.policy r) (P.measurable_arm_apply r)
      (fun _ ↦ rfl) n ((measurable_of_countable Nat.cast).comp (measurable_pullCount j))).symm
  rw [SeededPolicy.expectedRegret]
  simp only [regret_eq_sum_sub_mul_integral_pullCount ν _ hν n]
  rw [integral_finsetSum _ fun j _ ↦ (hG j).const_mul _]
  simp only [integral_const_mul, expectedPullCount]

end Seeded

/-! ### ε-greedy on reward stacks -/

-- The number of plays of an arm by a deterministic policy is the number of rounds that choose it.
private theorem pullCount_detRun_eq_sum (f : ∀ t, History k t → Fin k) (x : ℕ → Fin k → ℝ)
    (j : Fin k) : ∀ n, pullCount j (detRun f x n) =
      ∑ t ∈ range n, if f t (detRun f x t) = j then 1 else 0
  | 0 => by simp [pullCount]
  | n + 1 => by
    rw [detRun_succ, pullCount_snoc, pullCount_detRun_eq_sum f x j n, sum_range_succ]

-- The number of rounds before `t` whose seed explores the arm `i`.
private def explorations (r : ℕ → Bool × Fin k) (i : Fin k) (t : ℕ) : ℕ :=
  ((range t).filter fun u ↦ r u = (true, i)).card

-- An arm is played at least as often as the seed explores it.
private theorem explorations_le_pullCount [NeZero k] (ε : ℕ → I) (r : ℕ → Bool × Fin k)
    (x : ℕ → Fin k → ℝ) (i : Fin k) (t : ℕ) :
    explorations r i t ≤ pullCount i (detRun ((epsilonGreedy ε).arm r) x t) := by
  rw [pullCount_detRun_eq_sum, explorations, card_eq_sum_ones, sum_filter]
  refine sum_le_sum fun u _ ↦ ?_
  by_cases h1 : r u = (true, i)
  · have h2 : (epsilonGreedy ε).arm r u (detRun ((epsilonGreedy ε).arm r) x u) = i := by
      simp [epsilonGreedy, h1]
    rw [ite_eq_left h1, ite_eq_left h2]
  · rw [ite_eq_right h1]
    exact Nat.zero_le _

-- On the stacks, a greedy choice of the arm `j` after `t` rounds requires that `j` has not been
-- played or that its empirical mean is at least the level `c`, or that the empirical mean of the
-- arm `a`, played, is at most `c`.
private theorem ucbArm_eq_imp [NeZero k] (f : ∀ t, History k t → Fin k) (x : ℕ → Fin k → ℝ)
    (t : ℕ) {j a : Fin k} (c : ℝ) (hj : ucbArm 1 (detRun f x t) = j) :
    (pullCount j (detRun f x t) = 0 ∨
      c ≤ empMean (fun m ↦ x m j) (pullCount j (detRun f x t))) ∨
    (pullCount a (detRun f x t) ≠ 0 ∧
      empMean (fun m ↦ x m a) (pullCount a (detRun f x t)) ≤ c) := by
  have hle := ucbIndex_le_ucbArm 1 (detRun f x t) a
  rw [hj, ucbIndex_detRun, ucbIndex_detRun] at hle
  simp only [bonus, div_one, Real.log_one, mul_zero, zero_div, Real.sqrt_zero, add_zero] at hle
  by_cases hj0 : pullCount j (detRun f x t) = 0
  · exact Or.inl (Or.inl hj0)
  rw [ite_eq_right hj0] at hle
  by_cases ha0 : pullCount a (detRun f x t) = 0
  · rw [ite_eq_left ha0] at hle
    exact absurd hle (by simp)
  rw [ite_eq_right ha0, EReal.coe_le_coe_iff] at hle
  by_cases hc : c ≤ empMean (fun m ↦ x m j) (pullCount j (detRun f x t))
  · exact Or.inl (Or.inr hc)
  · exact Or.inr ⟨ha0, by linarith⟩

-- An indicator at an unknown count `T` between `N` and `t` is at most the sum over `s ≤ t` of the
-- products of the indicators of `N ≤ s` and of the event at `s`.
private theorem ite_le_sum (B : ℕ → Prop) [DecidablePred B] {N T t : ℕ} (hNT : N ≤ T)
    (hTt : T ≤ t) : (if B T then (1 : ℝ) else 0) ≤
      ∑ s ∈ range (t + 1), (if N ≤ s then 1 else 0) * (if B s then 1 else 0) := by
  have hmem : T ∈ range (t + 1) := mem_range.2 (Nat.lt_succ_of_le hTt)
  rw [← add_sum_erase _ _ hmem, ite_eq_left hNT, one_mul]
  have : 0 ≤ ∑ s ∈ (range (t + 1)).erase T,
      (if N ≤ s then (1 : ℝ) else 0) * (if B s then 1 else 0) :=
    sum_nonneg fun s _ ↦ by split_ifs <;> norm_num
  linarith

-- The pointwise bound on the number of plays of a worse arm `j`, with a best arm `a`.
private theorem pullCount_le_sum [NeZero k] (ε : ℕ → I) (r : ℕ → Bool × Fin k)
    (x : ℕ → Fin k → ℝ) (j a : Fin k) (c : ℝ) (n : ℕ) :
    (pullCount j (detRun ((epsilonGreedy ε).arm r) x n) : ℝ) ≤ ∑ t ∈ range n,
      ((if r t = (true, j) then 1 else 0) + ∑ s ∈ range (t + 1),
        ((if explorations r j t ≤ s then 1 else 0) *
          (if s = 0 ∨ c ≤ empMean (fun m ↦ x m j) s then 1 else 0) +
        (if explorations r a t ≤ s then 1 else 0) *
          (if s ≠ 0 ∧ empMean (fun m ↦ x m a) s ≤ c then 1 else 0))) := by
  set f := (epsilonGreedy ε).arm r
  rw [pullCount_detRun_eq_sum, Nat.cast_sum]
  refine sum_le_sum fun t _ ↦ ?_
  set T := fun i ↦ pullCount i (detRun f x t)
  have hj := ite_le_sum (fun s ↦ s = 0 ∨ c ≤ empMean (fun m ↦ x m j) s)
    (explorations_le_pullCount ε r x j t) (pullCount_le j _)
  have ha := ite_le_sum (fun s ↦ s ≠ 0 ∧ empMean (fun m ↦ x m a) s ≤ c)
    (explorations_le_pullCount ε r x a t) (pullCount_le a _)
  rw [sum_add_distrib]
  have h0 : ∀ P : Prop, [Decidable P] → (0 : ℝ) ≤ if P then 1 else 0 := fun P _ ↦ by
    split_ifs <;> norm_num
  by_cases hf : f t (detRun f x t) = j
  · push_cast
    rw [ite_eq_left hf]
    by_cases hr : (r t).1
    · -- An exploration round of `j`.
      have : r t = (true, j) := by
        have h2 : (r t).2 = j := by simpa [f, epsilonGreedy, hr] using hf
        ext <;> simp [hr, h2]
      rw [ite_eq_left this]
      have := sum_nonneg fun s (_ : s ∈ range (t + 1)) ↦ mul_nonneg
        (h0 (explorations r j t ≤ s)) (h0 (s = 0 ∨ c ≤ empMean (fun m ↦ x m j) s))
      have := sum_nonneg fun s (_ : s ∈ range (t + 1)) ↦ mul_nonneg
        (h0 (explorations r a t ≤ s)) (h0 (s ≠ 0 ∧ empMean (fun m ↦ x m a) s ≤ c))
      linarith
    · -- A greedy choice of `j`.
      have hg : ucbArm 1 (detRun f x t) = j := by simpa [f, epsilonGreedy, hr] using hf
      have := h0 (r t = (true, j))
      rcases ucbArm_eq_imp f x t (a := a) c hg with h | h
      · rw [ite_eq_left h] at hj
        have := le_trans zero_le_one hj
        have := sum_nonneg fun s (_ : s ∈ range (t + 1)) ↦ mul_nonneg
          (h0 (explorations r a t ≤ s)) (h0 (s ≠ 0 ∧ empMean (fun m ↦ x m a) s ≤ c))
        linarith
      · rw [ite_eq_left h] at ha
        have := sum_nonneg fun s (_ : s ∈ range (t + 1)) ↦ mul_nonneg
          (h0 (explorations r j t ≤ s)) (h0 (s = 0 ∨ c ≤ empMean (fun m ↦ x m j) s))
        linarith
  · push_cast
    rw [ite_eq_right hf]
    have := h0 (r t = (true, j))
    have := sum_nonneg fun s (_ : s ∈ range (t + 1)) ↦ mul_nonneg
      (h0 (explorations r j t ≤ s)) (h0 (s = 0 ∨ c ≤ empMean (fun m ↦ x m j) s))
    have := sum_nonneg fun s (_ : s ∈ range (t + 1)) ↦ mul_nonneg
      (h0 (explorations r a t ≤ s)) (h0 (s ≠ 0 ∧ empMean (fun m ↦ x m a) s ≤ c))
    linarith

/-! ### The seed -/

-- Integrals under the law of the seed of one round.
private theorem integral_roundLaw [NeZero k] (ε : I) (g : Bool × Fin k → ℝ) :
    ∫ o, g o ∂(roundLaw ε).toMeasure =
      ∑ i, ((ε : ℝ) / k * g (true, i) + (1 - ε) / k * g (false, i)) := by
  have hk : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
  have h0 : (0 : ℝ) ≤ ε := ε.2.1
  have h1 : (0 : ℝ) ≤ 1 - ε := sub_nonneg.2 ε.2.2
  rw [PMF.integral_eq_sum, Fintype.sum_prod_type, Fintype.sum_bool, ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  simp only [roundLaw, PMF.ofFintype_apply, ↓reduceIte, Bool.false_eq_true, smul_eq_mul]
  rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)]

-- Integrals of a function of the seed of one round under the law of all the seeds.
private theorem integral_seed_apply [NeZero k] (ε : ℕ → I) (t : ℕ) (g : Bool × Fin k → ℝ) :
    ∫ r, g (r t) ∂(epsilonGreedy ε).seedLaw = ∫ o, g o ∂(roundLaw (ε t)).toMeasure := by
  change ∫ r, g (r t) ∂Measure.infinitePi (fun t ↦ (roundLaw (ε t)).toMeasure) = _
  rw [← Measure.infinitePi_map_eval (fun t ↦ (roundLaw (ε t)).toMeasure) t,
    integral_map (measurable_pi_apply t).aemeasurable
      (measurable_of_countable g).aestronglyMeasurable]

-- Integrals of a product of functions of the seeds of the rounds before `t`.
private theorem integral_seed_prod [NeZero k] (ε : ℕ → I) (t : ℕ) (g : ℕ → Bool × Fin k → ℝ) :
    ∫ r, ∏ u ∈ range t, g u (r u) ∂(epsilonGreedy ε).seedLaw =
      ∏ u ∈ range t, ∫ o, g u o ∂(roundLaw (ε u)).toMeasure := by
  change ∫ r, ∏ u ∈ range t, g u (r u) ∂Measure.infinitePi (fun t ↦ (roundLaw (ε t)).toMeasure)
    = _
  have e : ∀ r : ℕ → Bool × Fin k, ∏ u ∈ range t, g u (r u) =
      (fun y : (u : range t) → Bool × Fin k ↦ ∏ u : range t, g u (y u)) ((range t).restrict r) :=
    fun r ↦ (prod_coe_sort (range t) fun u ↦ g u (r u)).symm
  rw [integral_congr_ae (ae_of_all _ e)]
  rw [integral_restrict_infinitePi (fun t ↦ (roundLaw (ε t)).toMeasure)
    (f := fun y : (u : range t) → Bool × Fin k ↦ ∏ u : range t, g u (y u))
    (measurable_of_countable _).aestronglyMeasurable]
  rw [integral_fintype_prod_eq_prod (fun u : range t ↦ g u)]
  exact prod_coe_sort (range t) fun u ↦ ∫ o, g u o ∂(roundLaw (ε u)).toMeasure

-- The number of explorations of an arm before `t` is a measurable function of the seed.
private theorem measurable_explorations (i : Fin k) (t : ℕ) :
    Measurable fun r : ℕ → Bool × Fin k ↦ explorations r i t := by
  have e : (fun r : ℕ → Bool × Fin k ↦ explorations r i t) =
      fun r ↦ ∑ u ∈ range t, if r u = (true, i) then 1 else 0 := by
    funext r; rw [explorations, card_eq_sum_ones, sum_filter]
  rw [e]
  exact Finset.measurable_sum _ fun u _ ↦ Measurable.ite
    ((measurable_pi_apply u) (measurableSet_singleton _)) measurable_const measurable_const

-- The probability that the seed of round `t` explores the arm `j` is `ε_t / k`.
private theorem integral_seed_explore [NeZero k] (ε : ℕ → I) (t : ℕ) (j : Fin k) :
    ∫ r, (if r t = (true, j) then (1 : ℝ) else 0) ∂(epsilonGreedy ε).seedLaw = ε t / k := by
  rw [integral_seed_apply ε t (fun o ↦ if o = (true, j) then (1 : ℝ) else 0), integral_roundLaw]
  simp [Prod.ext_iff]

-- For `q ≥ 0`, the mean of `q` to the power of the number of explorations of an arm before
-- `t` is at most `exp (-(1 - q) m_t)`, where `m_t = ∑_{u < t} ε_u / k`.
private theorem integral_pow_explorations_le [NeZero k] (ε : ℕ → I) (i : Fin k) (t : ℕ) {q : ℝ}
    (hq0 : 0 ≤ q) :
    ∫ r, q ^ explorations r i t ∂(epsilonGreedy ε).seedLaw ≤
      exp (-((1 - q) * ∑ u ∈ range t, (ε u : ℝ) / k)) := by
  have hk : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
  have e : ∀ r : ℕ → Bool × Fin k, q ^ explorations r i t =
      ∏ u ∈ range t, (fun (_ : ℕ) (o : Bool × Fin k) ↦ if o = (true, i) then q else 1) u (r u) := by
    intro r
    rw [explorations, card_eq_sum_ones, sum_filter, ← prod_pow_eq_pow_sum]
    refine prod_congr rfl fun u _ ↦ ?_
    by_cases h : r u = (true, i) <;> simp [h]
  rw [integral_congr_ae (ae_of_all _ e),
    integral_seed_prod ε t (fun (_ : ℕ) (o : Bool × Fin k) ↦ if o = (true, i) then q else 1)]
  -- Each factor is `1 - (ε_u / k)(1 - q) ≤ exp (-(ε_u / k)(1 - q))`.
  have hfac : ∀ u, ∫ o, (if o = (true, i) then q else 1) ∂(roundLaw (ε u)).toMeasure =
      1 - (ε u : ℝ) / k * (1 - q) := by
    intro u
    rw [integral_roundLaw]
    simp only [Prod.mk.injEq, true_and, Bool.false_eq_true, false_and, ↓reduceIte, mul_one]
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
    have : ∑ i' : Fin k, (if i' = i then q else 1) = k - (1 - q) := by
      have h1 : ∑ i' : Fin k, (if i' = i then q else 1) =
          ∑ i' : Fin k, (1 - if i' = i then 1 - q else 0) :=
        sum_congr rfl fun i' _ ↦ by split_ifs <;> ring
      rw [h1, sum_sub_distrib, sum_ite_eq', ite_eq_left (mem_univ _)]
      simp
    rw [this]
    field_simp
    ring
  simp only [hfac]
  rw [mul_sum, ← sum_neg_distrib, exp_sum]
  refine prod_le_prod₀ (fun u _ ↦ ?_) fun u _ ↦ ?_
  · have h1 : (ε u : ℝ) ≤ 1 := (ε u).2.2
    have h0 : (0 : ℝ) ≤ ε u := (ε u).2.1
    have : (ε u : ℝ) / k ≤ 1 := by
      rw [div_le_one hk]
      have : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne k)
      linarith
    nlinarith [div_nonneg h0 hk.le]
  · have := one_sub_le_exp_neg ((ε u : ℝ) / k * (1 - q))
    calc 1 - (ε u : ℝ) / k * (1 - q) ≤ exp (-((ε u : ℝ) / k * (1 - q))) := this
      _ = exp (-((1 - q) * ((ε u : ℝ) / k))) := by ring_nf

-- For `0 ≤ q < 1`, `∑_{s ≤ t} P(N ≤ s) q^s ≤ exp (-(1 - q) m_t) / (1 - q)`, where `N` is the
-- number of explorations of an arm before `t`.
private theorem sum_integral_le [NeZero k] (ε : ℕ → I) (i : Fin k) (t : ℕ) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) :
    ∑ s ∈ range (t + 1), (∫ r, (if explorations r i t ≤ s then (1 : ℝ) else 0)
      ∂(epsilonGreedy ε).seedLaw) * q ^ s ≤
        exp (-((1 - q) * ∑ u ∈ range t, (ε u : ℝ) / k)) / (1 - q) := by
  have hmeas := measurable_explorations (k := k) i t
  have hint : ∀ s, Integrable (fun r : ℕ → Bool × Fin k ↦
      if explorations r i t ≤ s then (1 : ℝ) else 0) (epsilonGreedy ε).seedLaw := fun s ↦
    (integrable_const (1 : ℝ)).mono' (Measurable.ite (hmeas measurableSet_Iic) measurable_const
      measurable_const).aestronglyMeasurable (ae_of_all _ fun r ↦ by split_ifs <;> simp)
  simp only [← integral_mul_const]
  rw [← integral_finsetSum _ fun s _ ↦ (hint s).mul_const _]
  have hpt : ∀ r : ℕ → Bool × Fin k, ∑ s ∈ range (t + 1),
      (if explorations r i t ≤ s then (1 : ℝ) else 0) * q ^ s ≤
        q ^ explorations r i t / (1 - q) := by
    intro r
    have e : ∑ s ∈ range (t + 1), (if explorations r i t ≤ s then (1 : ℝ) else 0) * q ^ s =
        ∑ s ∈ Ico (explorations r i t) (t + 1), q ^ s := by
      rw [← sum_filter_add_sum_filter_not (range (t + 1)) (fun s ↦ explorations r i t ≤ s)]
      have h1 : ∑ s ∈ (range (t + 1)).filter (fun s ↦ explorations r i t ≤ s),
          (if explorations r i t ≤ s then (1 : ℝ) else 0) * q ^ s =
            ∑ s ∈ (range (t + 1)).filter (fun s ↦ explorations r i t ≤ s), q ^ s :=
        sum_congr rfl fun s hs ↦ by simp [(mem_filter.1 hs).2]
      have h2 : ∑ s ∈ (range (t + 1)).filter (fun s ↦ ¬ explorations r i t ≤ s),
          (if explorations r i t ≤ s then (1 : ℝ) else 0) * q ^ s = 0 :=
        sum_eq_zero fun s hs ↦ by simp [(mem_filter.1 hs).2]
      rw [h1, h2, add_zero]
      congr 1
      ext s
      simp only [mem_filter, mem_range, mem_Ico]
      omega
    rw [e]
    exact geom_sum_Ico_le_of_lt_one hq0 hq1
  have hpow : Integrable (fun r : ℕ → Bool × Fin k ↦ q ^ explorations r i t / (1 - q))
      (epsilonGreedy ε).seedLaw :=
    (integrable_const (1 / (1 - q))).mono' ((measurable_of_countable fun n : ℕ ↦
      q ^ n / (1 - q)).comp hmeas).aestronglyMeasurable (ae_of_all _ fun r ↦ by
        have hp := pow_nonneg hq0 (explorations r i t)
        have hq : 0 < 1 - q := by linarith
        rw [Real.norm_of_nonneg (by positivity)]
        exact div_le_div_of_nonneg_right (pow_le_one₀ hq0 hq1.le) (by linarith))
  refine (integral_mono (integrable_finsetSum _ fun s _ ↦ (hint s).mul_const _) hpow hpt).trans ?_
  rw [integral_div]
  exact div_le_div_of_nonneg_right (integral_pow_explorations_le ε i t hq0) (by linarith)

/-! ### The stacks -/

section Stacks

variable {ν : StochasticBandit k}

-- The probability that an arm not played, or the mean of the first `s` entries of its stack, is
-- at least its mean plus `d ≥ 0` is at most `exp (-s d² / 2)`.
private theorem measureReal_upper_le
    (hν : ∀ i, HasSubgaussianMGF (fun x ↦ x - ν.mean i) 1 (ν.law i)) (j : Fin k) {d : ℝ}
    (hd : 0 ≤ d) (s : ℕ) :
    (stackLaw ν).real {x | s = 0 ∨ ν.mean j + d ≤ empMean (fun m ↦ x m j) s} ≤
      exp (-(s * d ^ 2) / 2) := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp
  have hset : {x : ℕ → Fin k → ℝ | s = 0 ∨ ν.mean j + d ≤ empMean (fun m ↦ x m j) s} =
      {x | ν.mean j + d ≤ empMean (fun m ↦ x m j) s} := by
    ext x; simp [hs.ne']
  rw [hset, setOf_le_empMean_eq j _ _ hs]
  have h := HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun
    (iIndepFun_entry_sub ν j (ν.mean j)) (n := s)
    (fun m _ ↦ hasSubgaussianMGF_entry_sub hν m j) (ε := s * d) (by positivity)
  rwa [tail_exponent_eq hs] at h

-- The probability that the mean of the first `s ≥ 1` entries of the stack of an arm is at most
-- its mean minus `d ≥ 0` is at most `exp (-s d² / 2)`.
private theorem measureReal_lower_le
    (hν : ∀ i, HasSubgaussianMGF (fun x ↦ x - ν.mean i) 1 (ν.law i)) (a : Fin k) {d : ℝ}
    (hd : 0 ≤ d) (s : ℕ) :
    (stackLaw ν).real {x | s ≠ 0 ∧ empMean (fun m ↦ x m a) s ≤ ν.mean a - d} ≤
      exp (-(s * d ^ 2) / 2) := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp
  have hset : {x : ℕ → Fin k → ℝ | s ≠ 0 ∧ empMean (fun m ↦ x m a) s ≤ ν.mean a - d} =
      {x | empMean (fun m ↦ x m a) s ≤ ν.mean a - d} := by
    ext x; simp [hs.ne']
  rw [hset, setOf_empMean_le_eq a _ _ hs]
  have h := HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun
    (iIndepFun_sub_entry ν a (ν.mean a)) (n := s)
    (fun m _ ↦ hasSubgaussianMGF_sub_entry hν m a) (ε := s * d) (by positivity)
  rwa [tail_exponent_eq hs] at h

end Stacks

/-! ### Every schedule -/

-- The integral of the indicator of a measurable set, written with `if`.
private theorem integral_ite_mem {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {S : Set X} (hS : MeasurableSet S) [DecidablePred (· ∈ S)] :
    ∫ x, (if x ∈ S then (1 : ℝ) else 0) ∂μ = μ.real S := by
  rw [← integral_indicator_one hS]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by simp [Set.indicator_apply])

-- A measurable function with values in `[0, 1]` is integrable under a probability measure.
private theorem hbdd {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (g : X → ℝ) (hg : Measurable g) (h : ∀ x, 0 ≤ g x ∧ g x ≤ 1) : Integrable g μ :=
  (integrable_const (1 : ℝ)).mono' hg.aestronglyMeasurable
    (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (h x).1]; exact (h x).2)

-- The indicator of a measurable set, written with `if`, is measurable.
private theorem hite {X : Type*} [MeasurableSpace X] {S : Set X} (hS : MeasurableSet S)
    [DecidablePred (· ∈ S)] : Measurable fun x ↦ if x ∈ S then (1 : ℝ) else 0 :=
  Measurable.ite hS measurable_const measurable_const

-- The bounds on the expected numbers of plays.
private theorem expectedPullCount_bounds [NeZero k] {ν : StochasticBandit k}
    (hν : ∀ i, HasSubgaussianMGF (fun x ↦ x - ν.mean i) 1 (ν.law i)) (ε : ℕ → I) (n : ℕ) :
    (∀ j, ∑ t ∈ range n, (ε t : ℝ) / k ≤ expectedPullCount (epsilonGreedy ε) ν j n) ∧
    ∀ j, ν.mean j < ν.maxMean →
      expectedPullCount (epsilonGreedy ε) ν j n ≤ ∑ t ∈ range n, ((ε t : ℝ) / k +
        2 / (1 - exp (-(ν.maxMean - ν.mean j) ^ 2 / 8)) *
          exp (-((1 - exp (-(ν.maxMean - ν.mean j) ^ 2 / 8)) *
            ∑ u ∈ range t, (ε u : ℝ) / k))) := by
  set P := epsilonGreedy (k := k) ε
  set Q := P.seedLaw.prod (stackLaw ν)
  have hk : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
  have hexp : ∀ t j, MeasurableSet {r : ℕ → Bool × Fin k | r t = (true, j)} :=
    fun t j ↦ (measurable_pi_apply t) (measurableSet_singleton _)
  have hcnt : ∀ i t s, MeasurableSet {r : ℕ → Bool × Fin k | explorations r i t ≤ s} :=
    fun i t s ↦ measurable_explorations i t measurableSet_Iic
  have hind : ∀ (t : ℕ) (j : Fin k), Integrable (fun z : (ℕ → Bool × Fin k) × (ℕ → Fin k → ℝ) ↦
      if z.1 t = (true, j) then (1 : ℝ) else 0) Q := fun t j ↦
    hbdd Q _ ((hite (hexp t j)).comp measurable_fst) fun z ↦ by
      constructor <;> split_ifs <;> norm_num
  refine ⟨fun j ↦ ?_, fun j hj ↦ ?_⟩
  · -- The lower bound: the explorations of `j`.
    obtain ⟨heq, hint⟩ := expectedPullCount_eq P ν j n
    rw [heq]
    have hlow : ∀ q : (ℕ → Bool × Fin k) × (ℕ → Fin k → ℝ),
        ∑ t ∈ range n, (if q.1 t = (true, j) then (1 : ℝ) else 0) ≤
          (pullCount j (detRun (P.arm q.1) q.2 n) : ℝ) := by
      intro q
      have := explorations_le_pullCount ε q.1 q.2 j n
      rw [explorations, card_eq_sum_ones, sum_filter] at this
      exact_mod_cast this
    have hsum : ∫ q, ∑ t ∈ range n, (if q.1 t = (true, j) then (1 : ℝ) else 0) ∂Q =
        ∑ t ∈ range n, (ε t : ℝ) / k := by
      rw [integral_finsetSum _ fun t _ ↦ hind t j]
      refine sum_congr rfl fun t _ ↦ ?_
      rw [integral_fun_fst (fun r : ℕ → Bool × Fin k ↦ if r t = (true, j) then (1 : ℝ) else 0),
        probReal_univ, one_smul, integral_seed_explore]
    rw [← hsum]
    exact integral_mono (integrable_finsetSum _ fun t _ ↦ hind t j) hint hlow
  · -- The upper bound.
    obtain ⟨a, ha⟩ := ν.exists_mean_eq_maxMean
    set Δ := ν.maxMean - ν.mean j with hΔ
    have hΔ0 : 0 < Δ := by simp only [Δ]; linarith
    set d := Δ / 2
    have hd : 0 ≤ d := by positivity
    set c := ν.mean j + d
    have hca : c = ν.mean a - d := by simp only [c, d, Δ, ha]; ring
    set q := exp (-Δ ^ 2 / 8)
    have hq0 : 0 ≤ q := (exp_pos _).le
    have hq1 : q < 1 := exp_lt_one_iff.2 (by have := pow_pos hΔ0 2; linarith)
    have hqs : ∀ s : ℕ, exp (-(s * d ^ 2) / 2) = q ^ s := fun s ↦ by
      rw [← exp_nat_mul]; congr 1; simp only [d]; ring
    obtain ⟨heq, hint⟩ := expectedPullCount_eq P ν j n
    rw [heq]
    -- The events on the stacks.
    set Bj : ℕ → Set (ℕ → Fin k → ℝ) := fun s ↦ {x | s = 0 ∨ c ≤ empMean (fun m ↦ x m j) s}
    set Ba : ℕ → Set (ℕ → Fin k → ℝ) := fun s ↦ {x | s ≠ 0 ∧ empMean (fun m ↦ x m a) s ≤ c}
    have hBj : ∀ s, MeasurableSet (Bj s) := fun s ↦
      (MeasurableSet.const _).union (measurableSet_le measurable_const
        (measurable_empMean_entry j s))
    have hBa : ∀ s, MeasurableSet (Ba s) := fun s ↦
      (MeasurableSet.const _).inter (measurableSet_le (measurable_empMean_entry a s)
        measurable_const)
    have hpj : ∀ s, (stackLaw ν).real (Bj s) ≤ q ^ s := fun s ↦ by
      rw [← hqs]; exact measureReal_upper_le hν j hd s
    have hpa : ∀ s, (stackLaw ν).real (Ba s) ≤ q ^ s := fun s ↦ by
      rw [← hqs]
      have h := measureReal_lower_le hν a hd s
      simp only [Ba, hca]
      exact h
    -- The integral of the pointwise bound.
    set G : (ℕ → Bool × Fin k) × (ℕ → Fin k → ℝ) → ℝ := fun z ↦ ∑ t ∈ range n,
      ((if z.1 t = (true, j) then 1 else 0) + ∑ s ∈ range (t + 1),
        ((if explorations z.1 j t ≤ s then 1 else 0) * (if z.2 ∈ Bj s then 1 else 0) +
        (if explorations z.1 a t ≤ s then 1 else 0) * (if z.2 ∈ Ba s then 1 else 0)))
    have hprod : ∀ (i : Fin k) (t s : ℕ) (S : Set (ℕ → Fin k → ℝ)), MeasurableSet S →
        ∀ [DecidablePred (· ∈ S)],
        Integrable (fun z : (ℕ → Bool × Fin k) × (ℕ → Fin k → ℝ) ↦
          (if explorations z.1 i t ≤ s then (1 : ℝ) else 0) * (if z.2 ∈ S then 1 else 0)) Q ∧
        ∫ z, (if explorations z.1 i t ≤ s then (1 : ℝ) else 0) * (if z.2 ∈ S then 1 else 0) ∂Q =
          (∫ r, (if explorations r i t ≤ s then (1 : ℝ) else 0) ∂P.seedLaw) *
            (stackLaw ν).real S := by
      intro i t s S hS _
      refine ⟨hbdd Q (fun z : (ℕ → Bool × Fin k) × (ℕ → Fin k → ℝ) ↦
          (if explorations z.1 i t ≤ s then (1 : ℝ) else 0) * (if z.2 ∈ S then 1 else 0))
        ((((hite (hcnt i t s)).comp measurable_fst)).mul
        ((hite hS).comp measurable_snd)) fun z ↦ ⟨?_, ?_⟩, ?_⟩
      · split_ifs <;> norm_num
      · split_ifs <;> norm_num
      · rw [integral_prod_mul (fun r : ℕ → Bool × Fin k ↦
          if explorations r i t ≤ s then (1 : ℝ) else 0)
          (fun x : ℕ → Fin k → ℝ ↦ if x ∈ S then (1 : ℝ) else 0), integral_ite_mem _ hS]
    have hGint : Integrable G Q := by
      refine integrable_finsetSum _ fun t _ ↦ (hind t j).add
          (integrable_finsetSum _ fun s _ ↦ ?_)
      exact (hprod j t s (Bj s) (hBj s)).1.add (hprod a t s (Ba s) (hBa s)).1
    have hGval : ∫ z, G z ∂Q = ∑ t ∈ range n, ((ε t : ℝ) / k + ∑ s ∈ range (t + 1),
        ((∫ r, (if explorations r j t ≤ s then (1 : ℝ) else 0) ∂P.seedLaw) *
            (stackLaw ν).real (Bj s) +
          (∫ r, (if explorations r a t ≤ s then (1 : ℝ) else 0) ∂P.seedLaw) *
            (stackLaw ν).real (Ba s))) := by
      simp only [G]
      rw [integral_finsetSum]
      swap
      · intro t _
        exact (hind t j).add (integrable_finsetSum _ fun s _ ↦
          (hprod j t s (Bj s) (hBj s)).1.add (hprod a t s (Ba s) (hBa s)).1)
      refine sum_congr rfl fun t _ ↦ ?_
      rw [integral_add (hind t j)]
      swap
      · exact integrable_finsetSum _ fun s _ ↦
          (hprod j t s (Bj s) (hBj s)).1.add (hprod a t s (Ba s) (hBa s)).1
      rw [integral_fun_fst (fun r : ℕ → Bool × Fin k ↦ if r t = (true, j) then (1 : ℝ) else 0),
        probReal_univ, one_smul, integral_seed_explore]
      rw [integral_finsetSum]
      swap
      · intro s _
        exact (hprod j t s (Bj s) (hBj s)).1.add (hprod a t s (Ba s) (hBa s)).1
      congr 1
      refine sum_congr rfl fun s _ ↦ ?_
      rw [integral_add (hprod j t s (Bj s) (hBj s)).1 (hprod a t s (Ba s) (hBa s)).1,
        (hprod j t s (Bj s) (hBj s)).2, (hprod a t s (Ba s) (hBa s)).2]
    refine (integral_mono hint hGint fun z ↦ pullCount_le_sum ε z.1 z.2 j a c n).trans ?_
    rw [hGval]
    refine sum_le_sum fun t _ ↦ add_le_add (le_refl _) ?_
    -- Each arm contributes at most `exp (-(1 - q) m_t) / (1 - q)`.
    have hC0 : ∀ i s, 0 ≤ ∫ r, (if explorations r i t ≤ s then (1 : ℝ) else 0) ∂P.seedLaw :=
      fun i s ↦ integral_nonneg fun r ↦ by split_ifs <;> norm_num
    have hj' := sum_integral_le ε j t hq0 hq1
    have ha' := sum_integral_le ε a t hq0 hq1
    rw [sum_add_distrib]
    calc _ ≤ ∑ s ∈ range (t + 1),
          (∫ r, (if explorations r j t ≤ s then (1 : ℝ) else 0) ∂P.seedLaw) * q ^ s +
          ∑ s ∈ range (t + 1),
          (∫ r, (if explorations r a t ≤ s then (1 : ℝ) else 0) ∂P.seedLaw) * q ^ s :=
          add_le_add (sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (hpj s) (hC0 j s))
            (sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (hpa s) (hC0 a s))
      _ ≤ _ := by
          have e : 2 / (1 - q) * exp (-((1 - q) * ∑ u ∈ range t, (ε u : ℝ) / k)) =
              exp (-((1 - q) * ∑ u ∈ range t, (ε u : ℝ) / k)) / (1 - q) +
                exp (-((1 - q) * ∑ u ∈ range t, (ε u : ℝ) / k)) / (1 - q) := by ring
          rw [e]
          exact add_le_add hj' ha'

/-- **ε-greedy, for every exploration schedule: every arm is played at least ∑_{t<n} ε_t/k times in
expectation, a worse arm at most ∑_{t<n} (ε_t/k + (2/b) e^{−b m_t}) times, and the regret lies
between the corresponding sums.** Let $\nu = (P_1, \dots, P_k)$ be a stochastic bandit with
$k \ge 1$ arms whose rewards are $1$-subgaussian: for every arm $i$, with mean $\mu_i$, a reward
$X \sim P_i$ has $\mathbb{E}\, e^{\lambda(X - \mu_i)} \le e^{\lambda^2/2}$ for every real $\lambda$.
Let $\mu^* = \max_i \mu_i$ and $\Delta_i = \mu^* - \mu_i$. For a schedule
$\varepsilon_0, \varepsilon_1, \dots$ in $[0, 1]$, ε-greedy plays as follows in round
$t = 0, 1, \dots$: with probability $\varepsilon_t$ it plays an arm drawn uniformly at random, and
otherwise the least arm at which the mean of all its rewards so far is largest, an arm not played
yet counting as larger than every played arm; the random choices of the rounds are independent of
each other and of the rewards. Let $T_i(n)$ be the number of plays of the arm $i$ in the first $n$
rounds and $R_n = n\mu^* - \mathbb{E}[X_0 + \dots + X_{n-1}]$ the regret, where $X_t$ is the reward
of round $t$ and the expectations are over the random choices and the rewards. Let
$m_t = \sum_{u < t} \varepsilon_u / k$ and, for an arm $i$, $b_i = 1 - e^{-\Delta_i^2/8}$. For every
$n$:

1. $\mathbb{E}\, T_i(n) \ge \sum_{t < n} \varepsilon_t / k$ for every arm $i$.
2. $\mathbb{E}\, T_i(n) \le \sum_{t < n} (\varepsilon_t / k + (2/b_i) e^{-b_i m_t})$ for every arm
   $i$ with $\Delta_i > 0$.
3. $(\sum_{t < n} \varepsilon_t / k) \sum_i \Delta_i \le R_n$.
4. $R_n \le \sum_i \Delta_i \sum_{t < n} (\varepsilon_t / k + (2/b_i) e^{-b_i m_t})$, where an arm
   with $\Delta_i = 0$ contributes $0$.

Source: derived here. Background: P. Auer, N. Cesa-Bianchi and P. Fischer, *Finite-time analysis
of the multiarmed bandit problem*, Machine Learning 47 (2002) 235–256 (not read; unverified). -/
theorem expectedPullCount_epsilonGreedy [NeZero k] {ν : StochasticBandit k}
    (hν : ∀ i, HasSubgaussianMGF (fun x ↦ x - ν.mean i) 1 (ν.law i)) (ε : ℕ → I) (n : ℕ) :
    (∀ j, ∑ t ∈ range n, (ε t : ℝ) / k ≤ expectedPullCount (epsilonGreedy ε) ν j n) ∧
    (∀ j, ν.mean j < ν.maxMean →
      expectedPullCount (epsilonGreedy ε) ν j n ≤ ∑ t ∈ range n, ((ε t : ℝ) / k +
        2 / (1 - exp (-(ν.maxMean - ν.mean j) ^ 2 / 8)) *
          exp (-((1 - exp (-(ν.maxMean - ν.mean j) ^ 2 / 8)) *
            ∑ u ∈ range t, (ε u : ℝ) / k)))) ∧
    (∑ t ∈ range n, (ε t : ℝ) / k) * ∑ j, (ν.maxMean - ν.mean j) ≤
      (epsilonGreedy ε).expectedRegret ν n ∧
    (epsilonGreedy ε).expectedRegret ν n ≤ ∑ j, (ν.maxMean - ν.mean j) *
      ∑ t ∈ range n, ((ε t : ℝ) / k + 2 / (1 - exp (-(ν.maxMean - ν.mean j) ^ 2 / 8)) *
        exp (-((1 - exp (-(ν.maxMean - ν.mean j) ^ 2 / 8)) * ∑ u ∈ range t, (ε u : ℝ) / k))) := by
  obtain ⟨hlow, hup⟩ := expectedPullCount_bounds hν ε n
  have hR := expectedRegret_eq (epsilonGreedy ε) ν (hasFiniteMeans_of_hasSubgaussianMGF hν) n
  refine ⟨hlow, hup, ?_, ?_⟩
  · rw [hR, mul_sum]
    refine sum_le_sum fun j _ ↦ ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (hlow j) (sub_nonneg.2 (ν.mean_le_maxMean j))
  · rw [hR]
    refine sum_le_sum fun j _ ↦ ?_
    rcases (ν.mean_le_maxMean j).lt_or_eq with hj | hj
    · exact mul_le_mul_of_nonneg_left (hup j hj) (by linarith)
    · rw [hj, sub_self, zero_mul, zero_mul]

/-! ### Two schedules -/

-- `∑_{u < t} c / (u + 1 + A) ≥ c log ((t + 1 + A) / (1 + A))` for `A > 0` and `c ≥ 0`.
private theorem sum_ge_log {A c : ℝ} (hA : 0 < A) (hc : 0 ≤ c) :
    ∀ t : ℕ, c * log ((t + 1 + A) / (1 + A)) ≤ ∑ u ∈ range t, c / (u + 1 + A) := by
  intro t
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_range_succ]
    have h1 : (0 : ℝ) < t + 1 + A := by positivity
    have h2 : (0 : ℝ) < t + 1 + 1 + A := by positivity
    -- `log (t + 2 + A) - log (t + 1 + A) ≤ 1 / (t + 1 + A)`.
    have hstep : log ((t + 1 + 1 + A) / (t + 1 + A)) ≤ 1 / (t + 1 + A) := by
      have := log_le_sub_one_of_pos (div_pos h2 h1)
      have e : (t + 1 + 1 + A) / (t + 1 + A) - 1 = 1 / (t + 1 + A) := by field_simp; ring
      linarith
    have e : log ((((t + 1 : ℕ) : ℝ) + 1 + A) / (1 + A)) =
        log ((t + 1 + A) / (1 + A)) + log ((t + 1 + 1 + A) / (t + 1 + A)) := by
      rw [← log_mul (by positivity) (by positivity)]
      congr 1
      push_cast
      field_simp
    rw [e, mul_add]
    have := mul_le_mul_of_nonneg_left hstep hc
    have e2 : c * (1 / (t + 1 + A)) = c / ((t : ℕ) + 1 + A) := by ring
    linarith

-- `∑_{t < n} 1 / (t + 1 + A)² ≤ 1 / A` for `A > 0`.
private theorem sum_inv_sq_le {A : ℝ} (hA : 0 < A) (n : ℕ) :
    ∑ t ∈ range n, 1 / ((t : ℝ) + 1 + A) ^ 2 ≤ 1 / A := by
  have key : ∀ n : ℕ, ∑ t ∈ range n, 1 / ((t : ℝ) + 1 + A) ^ 2 ≤ 1 / A - 1 / (n + A) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ]
      have h1 : (0 : ℝ) < n + A := by positivity
      have h2 : 1 / ((n : ℝ) + 1 + A) ^ 2 ≤ 1 / (n + A) - 1 / (((n + 1 : ℕ) : ℝ) + A) := by
        push_cast
        rw [div_sub_div _ _ h1.ne' (by positivity), div_le_div_iff₀ (by positivity)
          (by positivity)]
        nlinarith
      linarith
  have : 0 < 1 / ((n : ℝ) + A) := by positivity
  linarith [key n]

-- The harmonic sum: `∑_{t < n} 1 / (t + 1) ≤ 1 + log n`.
private theorem sum_inv_le (n : ℕ) : ∑ t ∈ range n, 1 / ((t : ℝ) + 1) ≤ 1 + log n := by
  have h := harmonic_le_one_add_log n
  have e : ((harmonic n : ℚ) : ℝ) = ∑ t ∈ range n, 1 / ((t : ℝ) + 1) := by
    simp [harmonic, Rat.cast_sum]
  rwa [e] at h

/-- **ε-greedy with ε_t = min(1, ck/(t + 1)) has regret at most ∑_i Δ_i c(ck + 4 + log n) when δ is
at most every positive gap and c ≥ 2 + 16/δ², and a constant ε gives regret at least (ε/k) n ∑_i
Δ_i.** Let $\nu = (P_1, \dots, P_k)$ be a stochastic bandit with $k \ge 1$ arms whose rewards are
$1$-subgaussian: for every arm $i$, with mean $\mu_i$, a reward $X \sim P_i$ has
$\mathbb{E}\, e^{\lambda(X - \mu_i)} \le e^{\lambda^2/2}$ for every real $\lambda$. Let
$\mu^* = \max_i \mu_i$ and $\Delta_i = \mu^* - \mu_i$. For a schedule
$\varepsilon_0, \varepsilon_1, \dots$ in $[0, 1]$, ε-greedy plays as follows in round
$t = 0, 1, \dots$: with probability $\varepsilon_t$ it plays an arm drawn uniformly at random, and
otherwise the least arm at which the mean of all its rewards so far is largest, an arm not played
yet counting as larger than every played arm; the random choices of the rounds are independent of
each other and of the rewards. Let $T_i(n)$ be the number of plays of the arm $i$ in the first $n$
rounds and $R_n = n\mu^* - \mathbb{E}[X_0 + \dots + X_{n-1}]$ the regret, where $X_t$ is the reward
of round $t$ and the expectations are over the random choices and the rewards. Here $\log$ is the
natural logarithm, with $\log 0 = 0$. Let $n$ be a number of rounds.

1. Let $\delta > 0$ with $\delta \le \Delta_i$ for every arm with $\Delta_i > 0$, and
   $c \ge 2 + 16/\delta^2$. With the schedule $\varepsilon_t = \min(1, ck/(t + 1))$:
   $R_n \le \sum_i \Delta_i\, c\,(ck + 4 + \log n)$.
2. With a constant schedule $\varepsilon_t = \varepsilon$:
   $R_n \ge (\varepsilon / k)\, n \sum_i \Delta_i$.

Source: derived here. Background: P. Auer, N. Cesa-Bianchi and P. Fischer, *Finite-time analysis
of the multiarmed bandit problem*, Machine Learning 47 (2002) 235–256 (not read; unverified). -/
theorem expectedRegret_epsilonGreedy [NeZero k] {ν : StochasticBandit k}
    (hν : ∀ i, HasSubgaussianMGF (fun x ↦ x - ν.mean i) 1 (ν.law i)) (n : ℕ) :
    (∀ δ c : ℝ, 0 < δ → (∀ j, ν.mean j < ν.maxMean → δ ≤ ν.maxMean - ν.mean j) →
      2 + 16 / δ ^ 2 ≤ c →
        (epsilonGreedy fun t ↦ Set.projIcc 0 1 zero_le_one (c * k / (t + 1))).expectedRegret ν n ≤
          ∑ j, (ν.maxMean - ν.mean j) * (c * (c * k + 4 + log n))) ∧
    ∀ ε : I, (ε : ℝ) / k * n * ∑ j, (ν.maxMean - ν.mean j) ≤
      (epsilonGreedy fun _ ↦ ε).expectedRegret ν n := by
  have hk : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne k)
  refine ⟨fun δ c hδ hgap hc ↦ ?_, fun ε ↦ ?_⟩
  · set ε : ℕ → I := fun t ↦ Set.projIcc 0 1 zero_le_one (c * k / (t + 1))
    have h16 : 0 ≤ 16 / δ ^ 2 := by positivity
    have hc2 : 2 ≤ c := by linarith
    have hc0 : 0 ≤ c := by linarith
    set A := c * k
    have hA : 0 < A := by positivity
    have hA1 : 1 ≤ A := by nlinarith
    -- The values of the schedule.
    have hval : ∀ t : ℕ, (ε t : ℝ) / k = min (1 / (k : ℝ)) (c / (t + 1)) := by
      intro t
      simp only [ε, Set.coe_projIcc]
      rw [max_eq_right (le_min zero_le_one (by positivity)), ← min_div_div_right hk.le]
      congr 1
      field_simp
    have hup : ∀ t : ℕ, (ε t : ℝ) / k ≤ c / (t + 1) := fun t ↦ by
      rw [hval]; exact min_le_right _ _
    have hlow : ∀ t : ℕ, c / (t + 1 + A) ≤ (ε t : ℝ) / k := fun t ↦ by
      rw [hval]
      refine le_min ?_ ?_
      · rw [div_le_div_iff₀ (by positivity) hk]
        have : (0 : ℝ) ≤ t + 1 := by positivity
        nlinarith
      · exact div_le_div_of_nonneg_left hc0 (by positivity) (by linarith)
    -- The rate for the lower bound of the gaps.
    set bδ := 1 - exp (-δ ^ 2 / 8)
    have hbδ : 0 < bδ := by
      have : exp (-δ ^ 2 / 8) < 1 := exp_lt_one_iff.2 (by have := pow_pos hδ 2; linarith)
      simp only [bδ]; linarith
    have hcb : 2 / bδ ≤ c := by
      have hy : (0 : ℝ) < δ ^ 2 / 8 := by positivity
      have h1 : exp (-δ ^ 2 / 8) ≤ 1 / (1 + δ ^ 2 / 8) := by
        rw [show -δ ^ 2 / 8 = -(δ ^ 2 / 8) by ring, exp_neg, one_div]
        have := add_one_le_exp (δ ^ 2 / 8)
        exact inv_anti₀ (by positivity) (by linarith)
      have h2 : δ ^ 2 / 8 / (1 + δ ^ 2 / 8) ≤ bδ := by
        have : 1 / (1 + δ ^ 2 / 8) = 1 - δ ^ 2 / 8 / (1 + δ ^ 2 / 8) := by
          field_simp; ring
        simp only [bδ]; linarith
      calc 2 / bδ ≤ 2 / (δ ^ 2 / 8 / (1 + δ ^ 2 / 8)) :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity) h2
        _ = 2 + 16 / δ ^ 2 := by field_simp; ring
        _ ≤ c := hc
    -- The bound for each worse arm.
    have harm : ∀ j, ν.mean j < ν.maxMean → ∑ t ∈ range n, ((ε t : ℝ) / k +
        2 / (1 - exp (-(ν.maxMean - ν.mean j) ^ 2 / 8)) *
          exp (-((1 - exp (-(ν.maxMean - ν.mean j) ^ 2 / 8)) *
            ∑ u ∈ range t, (ε u : ℝ) / k))) ≤ c * (c * k + 4 + log n) := by
      intro j hj
      set b := 1 - exp (-(ν.maxMean - ν.mean j) ^ 2 / 8)
      have hbb : bδ ≤ b := by
        have hΔ := hgap j hj
        have : δ ^ 2 ≤ (ν.maxMean - ν.mean j) ^ 2 := pow_le_pow_left₀ hδ.le hΔ 2
        simp only [b, bδ]
        have := exp_le_exp.2 (show -(ν.maxMean - ν.mean j) ^ 2 / 8 ≤ -δ ^ 2 / 8 by linarith)
        linarith
      have hb : 0 < b := lt_of_lt_of_le hbδ hbb
      have h2b : 2 / b ≤ c := (div_le_div_of_nonneg_left (by norm_num) hbδ hbb).trans hcb
      have hbc : 2 ≤ b * c := by
        have := mul_le_mul hbb (le_refl c) hc0 hb.le
        have : bδ * c ≥ 2 := by
          rw [div_le_iff₀ hbδ] at hcb; linarith
        linarith
      -- The exponential term at round `t`.
      have hterm : ∀ t : ℕ, 2 / b * exp (-(b * ∑ u ∈ range t, (ε u : ℝ) / k)) ≤
          c * ((1 + A) ^ 2 * (1 / ((t : ℝ) + 1 + A) ^ 2)) := by
        intro t
        have hL : c * log ((t + 1 + A) / (1 + A)) ≤ ∑ u ∈ range t, (ε u : ℝ) / k :=
          (sum_ge_log hA hc0 t).trans (sum_le_sum fun u _ ↦ hlow u)
        have ht0 : (0 : ℝ) ≤ t := by positivity
        have hlog0 : 0 ≤ log ((t + 1 + A) / (1 + A)) :=
          log_nonneg (by rw [le_div_iff₀ (by positivity)]; linarith)
        have h1 : exp (-(b * ∑ u ∈ range t, (ε u : ℝ) / k)) ≤
            exp (-(2 * log ((t + 1 + A) / (1 + A)))) := by
          refine exp_le_exp.2 ?_
          have := mul_le_mul_of_nonneg_left hL hb.le
          nlinarith
        have h2 : exp (-(2 * log ((t + 1 + A) / (1 + A)))) =
            (1 + A) ^ 2 * (1 / ((t : ℝ) + 1 + A) ^ 2) := by
          rw [show -(2 * log ((t + 1 + A) / (1 + A))) = 2 * log ((1 + A) / (t + 1 + A)) by
            rw [← inv_div, log_inv]; ring]
          rw [← log_rpow (by positivity), exp_log (by positivity)]
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, rpow_natCast]
          field_simp
        calc 2 / b * exp (-(b * ∑ u ∈ range t, (ε u : ℝ) / k))
            ≤ c * exp (-(2 * log ((t + 1 + A) / (1 + A)))) :=
              mul_le_mul h2b h1 (exp_pos _).le hc0
          _ = _ := by rw [h2]
      rw [sum_add_distrib]
      have hs1 : ∑ t ∈ range n, (ε t : ℝ) / k ≤ c * (1 + log n) := by
        calc ∑ t ∈ range n, (ε t : ℝ) / k ≤ ∑ t ∈ range n, c * (1 / ((t : ℝ) + 1)) :=
              sum_le_sum fun t _ ↦ by rw [mul_one_div]; exact hup t
          _ = c * ∑ t ∈ range n, 1 / ((t : ℝ) + 1) := by rw [mul_sum]
          _ ≤ c * (1 + log n) := mul_le_mul_of_nonneg_left (sum_inv_le n) hc0
      have hs2 : ∑ t ∈ range n, 2 / b * exp (-(b * ∑ u ∈ range t, (ε u : ℝ) / k)) ≤
          c * (A + 3) := by
        calc _ ≤ ∑ t ∈ range n, c * ((1 + A) ^ 2 * (1 / ((t : ℝ) + 1 + A) ^ 2)) :=
              sum_le_sum fun t _ ↦ hterm t
          _ = c * ((1 + A) ^ 2 * ∑ t ∈ range n, 1 / ((t : ℝ) + 1 + A) ^ 2) := by
              rw [← mul_sum, ← mul_sum]
          _ ≤ c * ((1 + A) ^ 2 * (1 / A)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (sum_inv_sq_le hA n)
                (by positivity)) hc0
          _ ≤ c * (A + 3) := by
              refine mul_le_mul_of_nonneg_left ?_ hc0
              rw [mul_one_div, div_le_iff₀ hA]
              nlinarith
      have : c * (1 + log n) + c * (A + 3) = c * (c * k + 4 + log n) := by simp only [A]; ring
      linarith
    refine ((expectedPullCount_epsilonGreedy hν ε n).2.2.2).trans (sum_le_sum fun j _ ↦ ?_)
    rcases (ν.mean_le_maxMean j).lt_or_eq with hj | hj
    · exact mul_le_mul_of_nonneg_left (harm j hj) (by linarith)
    · rw [hj, sub_self, zero_mul, zero_mul]
  · have h := (expectedPullCount_epsilonGreedy hν (fun _ ↦ ε) n).2.2.1
    simp only [sum_const, card_range, nsmul_eq_mul] at h
    calc (ε : ℝ) / k * n * ∑ j, (ν.maxMean - ν.mean j) =
        n * ((ε : ℝ) / k) * ∑ j, (ν.maxMean - ν.mean j) := by ring
      _ ≤ _ := h

end Cslib.MachineLearning.Bandit.EpsilonGreedy
