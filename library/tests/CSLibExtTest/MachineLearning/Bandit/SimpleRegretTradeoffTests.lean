/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.Bandit.SimpleRegretTradeoff

/-!
# Simple regret against cumulative regret: tests

Three Bernoulli arms with means `9/10`, `1/2` and `1/5`, with `i = 0`, `j = 2`, `l = 1` and
`Δ = 2/5` (the gap between the best and the second best arm); the exchanged means are
`(1/5, 1/2, 9/10)` and the means with arms `0` and `2` set to `0` are `(0, 1/2, 0)`.

* The forecaster that always pulls arm `1` and recommends arm `0` has simple regret `0` on the
  first means and `7/10` on the exchanged ones, for every horizon: one ordering alone gives no
  lower bound. Its cumulative regret on `(0, 1/2, 0)` is `0`, and the bound of the theorem for
  Bernoulli arms is `(1/5) (1/10)^0 = 1/5 ≤ 7/10`.
* After one round, the forecaster that pulls arm `0` and recommends arm `0` exactly when it saw the
  reward `1` has simple regrets `1/25` and `23/50`; its cumulative regret on `(0, 1/2, 0)` is
  `1/2`, and the bound is `(1/5) (1/10)^1 = 1/50 ≤ 23/50`.
* The forecaster that recommends arm `n mod 3` after `n` rounds has simple regret `0` on the first
  means after `3m` rounds and on the exchanged means after `3m + 2` rounds: the ordering with the
  larger simple regret depends on the horizon.
* The general theorem with `q = 0`: the bound is `(1/5) · 0^0 = 1/5` for the first forecaster,
  whose cumulative regret is `0`, and `(1/5) · 0^1 = 0` for the second.
* The exponential forms for Bernoulli arms: with `C = ε = 1` for the first forecaster
  (cumulative regret `0 ≤ 1`) the bound is `(1/5) e^{-2 log 10} = 1/500`; with `C = 1/2`, `ε = 1`
  for the second (cumulative regret `1/2`) it is `(1/5) e^{-log 10} = 1/50`; and the bound in the
  number of rounds after one round is `(1/5) (1/10)^2 = 1/500`.
-/

public section

namespace CSLibExtTest.MachineLearning.Bandit.SimpleRegretTradeoff

open Finset MeasureTheory ProbabilityTheory Cslib.MachineLearning.Bandit
  Cslib.MachineLearning.SimpleRegret

/-- The means of the three arms. -/
noncomputable def p : Fin 3 → unitInterval :=
  ![⟨9 / 10, by norm_num, by norm_num⟩, ⟨1 / 2, by norm_num, by norm_num⟩,
    ⟨1 / 5, by norm_num, by norm_num⟩]

/-- The policy that always pulls arm `a`. -/
noncomputable def pullArm (a : Fin 3) : Policy 3 where
  kernel _ := Kernel.const _ (Measure.dirac a)
  isMarkovKernel_kernel _ := inferInstance

/-- The forecaster that always pulls arm `1` and recommends arm `0`. -/
noncomputable def constForecaster : Forecaster 3 where
  allocation := pullArm 1
  recommendation _ := Kernel.deterministic (fun _ ↦ 0) measurable_const
  isMarkovKernel_recommendation _ := inferInstance

-- The largest value of a function on three arms.
theorem sup'_fin_three (f : Fin 3 → ℝ) (v : ℝ) (b : Fin 3) (hb : f b = v)
    (h : ∀ a, f a ≤ v) : univ.sup' univ_nonempty f = v :=
  le_antisymm (sup'_le _ _ fun a _ ↦ h a) (hb ▸ le_sup' f (mem_univ b))

-- The simple regret of the constant recommendation of arm `0` is the gap of arm `0`.
theorem integral_simpleRegret_const (ν : StochasticBandit 3) (n : ℕ) :
    ∫ x, simpleRegret ν x ∂forecastLaw ν constForecaster n = ν.maxMean - ν.mean 0 := by
  rw [integral_simpleRegret_of_deterministic ν constForecaster n measurable_const rfl,
    integral_const, probReal_univ, one_smul]

/-! ### The two orderings -/

-- On the means `(9/10, 1/2, 1/5)` the simple regret is `0`.
example (n : ℕ) :
    ∫ x, simpleRegret (bernoulliEnvironment fun a ↦ (p a : ℝ)) x
      ∂forecastLaw (bernoulliEnvironment fun a ↦ (p a : ℝ)) constForecaster n = 0 := by
  rw [integral_simpleRegret_const, StochasticBandit.maxMean,
    sup'_fin_three _ (9 / 10) 0 (by rw [bernoulliEnvironment_mean]; rfl) fun a ↦ by
      rw [bernoulliEnvironment_mean]; fin_cases a <;> norm_num [p],
    bernoulliEnvironment_mean]
  norm_num [p]

-- On the exchanged means `(1/5, 1/2, 9/10)` the simple regret is `7/10`.
example (n : ℕ) :
    ∫ x, simpleRegret (bernoulliEnvironment fun a ↦ (p (Equiv.swap 0 2 a) : ℝ)) x
      ∂forecastLaw (bernoulliEnvironment fun a ↦ (p (Equiv.swap 0 2 a) : ℝ))
        constForecaster n = 7 / 10 := by
  rw [integral_simpleRegret_const, StochasticBandit.maxMean,
    sup'_fin_three _ (9 / 10) 2 (by
      rw [bernoulliEnvironment_mean (fun a ↦ p (Equiv.swap 0 2 a))]; simp [p]) fun a ↦ by
      rw [bernoulliEnvironment_mean (fun a ↦ p (Equiv.swap 0 2 a))]
      fin_cases a <;> norm_num [p, Equiv.swap_apply_of_ne_of_ne],
    bernoulliEnvironment_mean (fun a ↦ p (Equiv.swap 0 2 a))]
  norm_num [p]

/-! ### The cumulative regret on the means `(0, 1/2, 0)` -/

/-- The means `(0, 1/2, 0)`. -/
noncomputable def p₀ : Fin 3 → unitInterval := fun a ↦ if a = 0 ∨ a = 2 then 0 else p a

-- The expected mean of the arm of each round of the policy that always pulls arm `a`.
theorem integral_mean_action_pullArm (ν : StochasticBandit 3) (a : Fin 3) {n : ℕ} (t : Fin n) :
    ∫ h, ν.mean (h t).1 ∂canonicalLaw ν (pullArm a) n = ν.mean a := by
  have hm : Measurable fun q : History 3 t × Fin 3 ↦ ν.mean q.2 :=
    (measurable_of_countable ν.mean).comp measurable_snd
  rw [← integral_map (History.measurable_take_action t).aemeasurable hm.aestronglyMeasurable,
    map_take_action_canonicalLaw]
  change ∫ q, ν.mean q.2 ∂(canonicalLaw ν (pullArm a) t ⊗ₘ Kernel.const _ (Measure.dirac a)) = _
  rw [Measure.compProd_const, integral_prod _ (Integrable.of_bound hm.aestronglyMeasurable
    (∑ a, |ν.mean a|) (ae_of_all _ fun q ↦ single_le_sum (f := fun a ↦ |ν.mean a|)
      (fun _ _ ↦ abs_nonneg _) (mem_univ q.2)))]
  simp

-- The policy that always pulls arm `1` has cumulative regret `0` on the means `(0, 1/2, 0)`.
theorem regret_pullOne (n : ℕ) :
    regret (bernoulliEnvironment fun a ↦ (p₀ a : ℝ)) (pullArm 1) n = 0 := by
  have hmean := bernoulliEnvironment_mean p₀
  have hfin := bernoulliEnvironment_hasFiniteMeans p₀
  have hmax : (bernoulliEnvironment fun a ↦ (p₀ a : ℝ)).maxMean = 1 / 2 :=
    sup'_fin_three _ (1 / 2) 1 (by rw [hmean]; simp [p₀, p]) fun a ↦ by
      rw [hmean]; fin_cases a <;> norm_num [p₀, p]
  rw [regret, integral_finsetSum _ fun t _ ↦ integrable_reward _ _ hfin t, hmax]
  simp_rw [integral_reward _ _ hfin, integral_mean_action_pullArm, hmean]
  simp [p₀, p]

/-! ### The theorem for Bernoulli arms -/

-- The bound of the theorem is `1/5`, below the larger simple regret `7/10`.
example (n : ℕ) :
    (2 / 5 : ℝ) / 2 * (1 - (p 0 : ℝ)) ^
      (regret (bernoulliEnvironment fun a ↦ (p₀ a : ℝ)) (pullArm 1) n / (p 1 : ℝ)) = 1 / 5 ∧
    (2 / 5 : ℝ) / 2 * (1 - (p 0 : ℝ)) ^
      (regret (bernoulliEnvironment fun a ↦ (p₀ a : ℝ)) (pullArm 1) n / (p 1 : ℝ)) ≤
      max (∫ x, simpleRegret (bernoulliEnvironment fun a ↦ (p a : ℝ)) x
          ∂forecastLaw (bernoulliEnvironment fun a ↦ (p a : ℝ)) constForecaster n)
        (∫ x, simpleRegret (bernoulliEnvironment fun a ↦ (p (Equiv.swap 0 2 a) : ℝ)) x
          ∂forecastLaw (bernoulliEnvironment fun a ↦ (p (Equiv.swap 0 2 a) : ℝ))
            constForecaster n) := by
  refine ⟨by rw [regret_pullOne]; norm_num, ?_⟩
  exact (max_simpleRegret_bernoulli_ge p (i := 0) (j := 2) (l := 1) (by decide) (by decide)
    (by decide) (Δ := 2 / 5) (fun a ha ↦ by
      fin_cases a
      · exact absurd rfl ha
      all_goals norm_num [p])
    (by norm_num [p]) constForecaster n).1

/-! ### An adaptive recommendation after one round -/

/-- Recommend arm `0` if some reward was `1`, and arm `1` otherwise. -/
noncomputable def recommendOnSuccess (n : ℕ) : History 3 n → Fin 3 :=
  fun h ↦ if ∃ t, (h t).2 = 1 then 0 else 1

theorem measurable_recommendOnSuccess (n : ℕ) : Measurable (recommendOnSuccess n) := by
  refine Measurable.ite ?_ measurable_const measurable_const
  rw [Set.ofPred_exists]
  exact MeasurableSet.iUnion fun t ↦
    (measurable_pi_apply t).snd (measurableSet_singleton (1 : ℝ))

/-- The forecaster that always pulls arm `0` and recommends arm `0` exactly when it has seen the
reward `1`. -/
noncomputable def successForecaster : Forecaster 3 where
  allocation := pullArm 0
  recommendation n := Kernel.deterministic (recommendOnSuccess n) (measurable_recommendOnSuccess n)
  isMarkovKernel_recommendation _ := inferInstance

-- After one round of the policy that pulls arm `0`, a function of the reward has the expectation
-- of that function under the law of arm `0`.
theorem integral_reward_one (ν : StochasticBandit 3) {φ : ℝ → ℝ} (hφ : Measurable φ) {B : ℝ}
    (hB : ∀ x, |φ x| ≤ B) :
    ∫ h, φ (h 0).2 ∂canonicalLaw ν (pullArm 0) 1 = ∫ x, φ x ∂ν.law 0 := by
  have hm : Measurable fun q : (History 3 ((0 : Fin 1) : ℕ) × Fin 3) × ℝ ↦ φ q.2 :=
    hφ.comp measurable_snd
  calc ∫ h, φ (h 0).2 ∂canonicalLaw ν (pullArm 0) 1
      = ∫ q, φ q.2 ∂(canonicalLaw ν (pullArm 0) 1).map
          (fun h ↦ ((Fin.take (0 : Fin 1) (0 : Fin 1).isLt.le h, (h 0).1), (h 0).2)) :=
        (integral_map (History.measurable_take_action_reward (0 : Fin 1)).aemeasurable
          hm.aestronglyMeasurable).symm
    _ = ∫ q, φ q.2 ∂(canonicalLaw ν (pullArm 0) ((0 : Fin 1) : ℕ) ⊗ₘ
          (pullArm 0).kernel ((0 : Fin 1) : ℕ)) ⊗ₘ ν.rewardKernel ((0 : Fin 1) : ℕ) := by
        rw [map_take_action_reward_canonicalLaw]
    _ = ∫ q, ∫ x, φ x ∂ν.law q.2 ∂(canonicalLaw ν (pullArm 0) ((0 : Fin 1) : ℕ) ⊗ₘ
          (pullArm 0).kernel ((0 : Fin 1) : ℕ)) :=
        Measure.integral_compProd (Integrable.of_bound hm.aestronglyMeasurable B
          (ae_of_all _ fun q ↦ hB q.2))
    _ = ∫ x, φ x ∂ν.law 0 := by
        change ∫ q, ∫ x, φ x ∂ν.law q.2 ∂(canonicalLaw ν (pullArm 0) 0 ⊗ₘ
          Kernel.const _ (Measure.dirac 0)) = _
        rw [canonicalLaw_zero, Measure.compProd_const, Measure.dirac_prod_dirac, integral_dirac]

-- The law of an arm of a Bernoulli bandit, as a Bernoulli law on the rewards `1` and `0`.
theorem law_bernoulli (q : Fin 3 → unitInterval) (a : Fin 3) :
    (bernoulliEnvironment fun b ↦ (q b : ℝ)).law a = Ber((1 : ℝ), (0 : ℝ), q a) := by
  rw [bernoulliEnvironment_law_eq_map_binomial, binomial_one_eq_bernoulliMeasure,
    map_bernoulliMeasure]
  simp

-- The simple regret of the adaptive forecaster after one round.
theorem integral_simpleRegret_success (q : Fin 3 → unitInterval) :
    ∫ x, simpleRegret (bernoulliEnvironment fun b ↦ (q b : ℝ)) x
      ∂forecastLaw (bernoulliEnvironment fun b ↦ (q b : ℝ)) successForecaster 1 =
    (q 0 : ℝ) * ((bernoulliEnvironment fun b ↦ (q b : ℝ)).maxMean - q 0) +
      (1 - q 0) * ((bernoulliEnvironment fun b ↦ (q b : ℝ)).maxMean - q 1) := by
  set ν := bernoulliEnvironment fun b ↦ (q b : ℝ)
  rw [integral_simpleRegret_of_deterministic ν successForecaster 1
    (measurable_recommendOnSuccess 1) rfl]
  have hφ : Measurable fun x : ℝ ↦ ν.maxMean - ν.mean (if x = 1 then 0 else 1) :=
    measurable_const.sub ((measurable_of_countable ν.mean).comp
      (Measurable.ite (measurableSet_singleton 1) measurable_const measurable_const))
  have hrec : ∀ h : History 3 1, recommendOnSuccess 1 h = if (h 0).2 = 1 then 0 else 1 := by
    intro h
    simp [recommendOnSuccess, Fin.exists_fin_one]
  simp_rw [hrec]
  have hB : ∀ x : ℝ, |ν.maxMean - ν.mean (if x = 1 then 0 else 1)| ≤
      |ν.maxMean| + |ν.mean 0| + |ν.mean 1| := fun x ↦ by
    refine (abs_sub _ _).trans ?_
    split_ifs
    · linarith [abs_nonneg (ν.mean 1)]
    · linarith [abs_nonneg (ν.mean 0)]
  have hI := integral_reward_one ν hφ hB
  change ∫ h, _ ∂canonicalLaw ν (pullArm 0) 1 = _
  rw [hI, law_bernoulli, integral_bernoulliMeasure]
  simp [ν, bernoulliEnvironment_mean]

-- The policy that pulls arm `0` has cumulative regret `1/2` after one round on the means
-- `(0, 1/2, 0)`.
theorem regret_pullZero_one :
    regret (bernoulliEnvironment fun a ↦ (p₀ a : ℝ)) (pullArm 0) 1 = 1 / 2 := by
  have hmean := bernoulliEnvironment_mean p₀
  have hfin := bernoulliEnvironment_hasFiniteMeans p₀
  have hmax₀ : (bernoulliEnvironment fun a ↦ (p₀ a : ℝ)).maxMean = 1 / 2 :=
    sup'_fin_three _ (1 / 2) 1 (by rw [hmean]; simp [p₀, p]) fun a ↦ by
      rw [hmean]; fin_cases a <;> norm_num [p₀, p]
  rw [regret, integral_finsetSum _ fun t _ ↦ integrable_reward _ _ hfin t, hmax₀]
  simp_rw [integral_reward _ _ hfin, integral_mean_action_pullArm, hmean]
  simp [p₀]

-- After one round: simple regrets `1/25` and `23/50`, cumulative regret `1/2` on the means
-- `(0, 1/2, 0)`, and the bound `1/50` of the theorem.
example :
    ∫ x, simpleRegret (bernoulliEnvironment fun a ↦ (p a : ℝ)) x
      ∂forecastLaw (bernoulliEnvironment fun a ↦ (p a : ℝ)) successForecaster 1 = 1 / 25 ∧
    ∫ x, simpleRegret (bernoulliEnvironment fun a ↦ (p (Equiv.swap 0 2 a) : ℝ)) x
      ∂forecastLaw (bernoulliEnvironment fun a ↦ (p (Equiv.swap 0 2 a) : ℝ))
        successForecaster 1 = 23 / 50 ∧
    regret (bernoulliEnvironment fun a ↦ (p₀ a : ℝ)) (pullArm 0) 1 = 1 / 2 ∧
    (2 / 5 : ℝ) / 2 * (1 - (p 0 : ℝ)) ^
      (regret (bernoulliEnvironment fun a ↦ (p₀ a : ℝ)) (pullArm 0) 1 / (p 1 : ℝ)) = 1 / 50 ∧
    (2 / 5 : ℝ) / 2 * (1 - (p 0 : ℝ)) ^
      (regret (bernoulliEnvironment fun a ↦ (p₀ a : ℝ)) (pullArm 0) 1 / (p 1 : ℝ)) ≤
      max (∫ x, simpleRegret (bernoulliEnvironment fun a ↦ (p a : ℝ)) x
          ∂forecastLaw (bernoulliEnvironment fun a ↦ (p a : ℝ)) successForecaster 1)
        (∫ x, simpleRegret (bernoulliEnvironment fun a ↦ (p (Equiv.swap 0 2 a) : ℝ)) x
          ∂forecastLaw (bernoulliEnvironment fun a ↦ (p (Equiv.swap 0 2 a) : ℝ))
            successForecaster 1) := by
  have hmax : (bernoulliEnvironment fun a ↦ (p a : ℝ)).maxMean = 9 / 10 :=
    sup'_fin_three _ (9 / 10) 0 (by rw [bernoulliEnvironment_mean]; rfl) fun a ↦ by
      rw [bernoulliEnvironment_mean]; fin_cases a <;> norm_num [p]
  have hmax' : (bernoulliEnvironment fun a ↦ (p (Equiv.swap 0 2 a) : ℝ)).maxMean = 9 / 10 :=
    sup'_fin_three _ (9 / 10) 2 (by
      rw [bernoulliEnvironment_mean (fun a ↦ p (Equiv.swap 0 2 a))]; simp [p]) fun a ↦ by
      rw [bernoulliEnvironment_mean (fun a ↦ p (Equiv.swap 0 2 a))]
      fin_cases a <;> norm_num [p, Equiv.swap_apply_of_ne_of_ne]
  have hR := regret_pullZero_one
  refine ⟨?_, ?_, hR, by rw [hR]; norm_num [p], ?_⟩
  · rw [integral_simpleRegret_success, hmax]
    norm_num [p]
  · have hs0 : (Equiv.swap (0 : Fin 3) 2) 0 = 2 := by decide
    have hs1 : (Equiv.swap (0 : Fin 3) 2) 1 = 1 := by decide
    rw [integral_simpleRegret_success (fun a ↦ p (Equiv.swap 0 2 a)), hmax', hs0, hs1]
    norm_num [p]
  · exact (max_simpleRegret_bernoulli_ge p (i := 0) (j := 2) (l := 1) (by decide) (by decide)
      (by decide) (Δ := 2 / 5) (fun a ha ↦ by
        fin_cases a
        · exact absurd rfl ha
        all_goals norm_num [p])
      (by norm_num [p]) successForecaster 1).1

/-! ### The ordering may depend on the horizon -/

/-- The forecaster that always pulls arm `1` and recommends arm `n mod 3` after `n` rounds. -/
noncomputable def rotatingForecaster : Forecaster 3 where
  allocation := pullArm 1
  recommendation n :=
    Kernel.deterministic (fun _ ↦ (⟨n % 3, Nat.mod_lt _ (by norm_num)⟩ : Fin 3)) measurable_const
  isMarkovKernel_recommendation _ := inferInstance

-- Each of the two orderings has simple regret `0` for infinitely many horizons: the first after
-- `3m` rounds and the exchanged one after `3m + 2` rounds.
example (m : ℕ) :
    ∫ x, simpleRegret (bernoulliEnvironment fun a ↦ (p a : ℝ)) x
      ∂forecastLaw (bernoulliEnvironment fun a ↦ (p a : ℝ)) rotatingForecaster (3 * m) = 0 ∧
    ∫ x, simpleRegret (bernoulliEnvironment fun a ↦ (p (Equiv.swap 0 2 a) : ℝ)) x
      ∂forecastLaw (bernoulliEnvironment fun a ↦ (p (Equiv.swap 0 2 a) : ℝ))
        rotatingForecaster (3 * m + 2) = 0 := by
  have hc0 : (⟨3 * m % 3, Nat.mod_lt _ (by norm_num)⟩ : Fin 3) = 0 := Fin.ext (by simp)
  have hc2 : (⟨(3 * m + 2) % 3, Nat.mod_lt _ (by norm_num)⟩ : Fin 3) = 2 :=
    Fin.ext (by simp)
  constructor
  · rw [integral_simpleRegret_of_deterministic _ rotatingForecaster _ measurable_const rfl,
      integral_const, probReal_univ, one_smul, hc0, StochasticBandit.maxMean,
      sup'_fin_three _ (9 / 10) 0 (by rw [bernoulliEnvironment_mean]; rfl) fun a ↦ by
        rw [bernoulliEnvironment_mean]; fin_cases a <;> norm_num [p],
      bernoulliEnvironment_mean]
    norm_num [p]
  · rw [integral_simpleRegret_of_deterministic _ rotatingForecaster _ measurable_const rfl,
      integral_const, probReal_univ, one_smul, hc2, StochasticBandit.maxMean,
      sup'_fin_three _ (9 / 10) 2 (by
        rw [bernoulliEnvironment_mean (fun a ↦ p (Equiv.swap 0 2 a))]; simp [p]) fun a ↦ by
        rw [bernoulliEnvironment_mean (fun a ↦ p (Equiv.swap 0 2 a))]
        fin_cases a <;> norm_num [p, Equiv.swap_apply_of_ne_of_ne],
      bernoulliEnvironment_mean (fun a ↦ p (Equiv.swap 0 2 a))]
    simp [p]

/-! ### The bound with `q = 0` -/

-- The arms `0` and `2` of the means `(0, 1/2, 0)` always pay `0`, and arm `1` keeps its law.
theorem law_p₀ (a : Fin 3) :
    (bernoulliEnvironment fun b ↦ (p₀ b : ℝ)).law a =
      if a = 0 ∨ a = 2 then Measure.dirac 0
      else (bernoulliEnvironment fun b ↦ (p b : ℝ)).law a := by
  rw [law_bernoulli, law_bernoulli]
  by_cases ha : a = 0 ∨ a = 2 <;> simp [p₀, ha]

-- Exchanging two parameters of a Bernoulli bandit exchanges the laws of the two arms.
theorem law_swap {k : ℕ} (q : Fin k → unitInterval) (i j a : Fin k) :
    (bernoulliEnvironment fun b ↦ (q (Equiv.swap i j b) : ℝ)).law a =
      (bernoulliEnvironment fun b ↦ (q b : ℝ)).law (Equiv.swap i j a) := rfl

-- Every other arm has a mean at most `9/10 - 2/5`.
theorem mean_le_sub (a : Fin 3) (ha : a ≠ 0) :
    (bernoulliEnvironment fun b ↦ (p b : ℝ)).mean a ≤
      (bernoulliEnvironment fun b ↦ (p b : ℝ)).mean 0 - 2 / 5 := by
  rw [bernoulliEnvironment_mean, bernoulliEnvironment_mean]
  fin_cases a
  · exact absurd rfl ha
  all_goals norm_num [p]

-- With `q = 0` and cumulative regret `0`, the bound is `(1/5) · 0^0 = 1/5`, below `7/10`.
example (n : ℕ) :
    (2 / 5 : ℝ) / 2 * (0 : ℝ) ^ (regret (bernoulliEnvironment fun a ↦ (p₀ a : ℝ)) (pullArm 1) n /
      (bernoulliEnvironment fun a ↦ (p a : ℝ)).mean 1) = 1 / 5 ∧
    (2 / 5 : ℝ) / 2 * (0 : ℝ) ^ (regret (bernoulliEnvironment fun a ↦ (p₀ a : ℝ)) (pullArm 1) n /
      (bernoulliEnvironment fun a ↦ (p a : ℝ)).mean 1) ≤
      max (∫ x, simpleRegret (bernoulliEnvironment fun a ↦ (p a : ℝ)) x
          ∂forecastLaw (bernoulliEnvironment fun a ↦ (p a : ℝ)) constForecaster n)
        (∫ x, simpleRegret (bernoulliEnvironment fun a ↦ (p (Equiv.swap 0 2 a) : ℝ)) x
          ∂forecastLaw (bernoulliEnvironment fun a ↦ (p (Equiv.swap 0 2 a) : ℝ))
            constForecaster n) := by
  refine ⟨by rw [regret_pullOne, zero_div, Real.rpow_zero]; norm_num, ?_⟩
  exact max_simpleRegret_ge (ν := bernoulliEnvironment fun a ↦ (p a : ℝ))
    (ν' := bernoulliEnvironment fun a ↦ (p (Equiv.swap 0 2 a) : ℝ))
    (ν₀ := bernoulliEnvironment fun a ↦ (p₀ a : ℝ)) (bernoulliEnvironment_hasFiniteMeans p)
    (i := 0) (j := 2) (l := 1) (by decide) (by decide) (by decide) (law_swap p 0 2) law_p₀
    (Δ := 2 / 5) (q := 0) mean_le_sub le_rfl measureReal_nonneg measureReal_nonneg
    (by rw [bernoulliEnvironment_mean]; norm_num [p]) constForecaster n

-- With `q = 0` and cumulative regret `1/2 > 0`, the bound is `(1/5) · 0^1 = 0`.
example :
    (2 / 5 : ℝ) / 2 * (0 : ℝ) ^ (regret (bernoulliEnvironment fun a ↦ (p₀ a : ℝ)) (pullArm 0) 1 /
      (bernoulliEnvironment fun a ↦ (p a : ℝ)).mean 1) = 0 ∧
    (2 / 5 : ℝ) / 2 * (0 : ℝ) ^ (regret (bernoulliEnvironment fun a ↦ (p₀ a : ℝ)) (pullArm 0) 1 /
      (bernoulliEnvironment fun a ↦ (p a : ℝ)).mean 1) ≤
      max (∫ x, simpleRegret (bernoulliEnvironment fun a ↦ (p a : ℝ)) x
          ∂forecastLaw (bernoulliEnvironment fun a ↦ (p a : ℝ)) successForecaster 1)
        (∫ x, simpleRegret (bernoulliEnvironment fun a ↦ (p (Equiv.swap 0 2 a) : ℝ)) x
          ∂forecastLaw (bernoulliEnvironment fun a ↦ (p (Equiv.swap 0 2 a) : ℝ))
            successForecaster 1) := by
  refine ⟨?_, ?_⟩
  · rw [regret_pullZero_one, bernoulliEnvironment_mean,
      show ((p 1 : unitInterval) : ℝ) = 1 / 2 by norm_num [p], div_self (by norm_num),
      Real.rpow_one]
    norm_num
  · exact max_simpleRegret_ge (ν := bernoulliEnvironment fun a ↦ (p a : ℝ))
      (ν' := bernoulliEnvironment fun a ↦ (p (Equiv.swap 0 2 a) : ℝ))
      (ν₀ := bernoulliEnvironment fun a ↦ (p₀ a : ℝ)) (bernoulliEnvironment_hasFiniteMeans p)
      (i := 0) (j := 2) (l := 1) (by decide) (by decide) (by decide) (law_swap p 0 2) law_p₀
      (Δ := 2 / 5) (q := 0) mean_le_sub le_rfl measureReal_nonneg measureReal_nonneg
      (by rw [bernoulliEnvironment_mean]; norm_num [p]) successForecaster 1

/-! ### The exponential forms for Bernoulli arms -/

-- The bound `e^{-D ε}` with `D = C log(1/(1 - 9/10)) / (1/2) = 2 C log 10`.
theorem exp_bound (C ε : ℝ) :
    Real.exp (-(C * Real.log (1 / (1 - (p 0 : ℝ))) / (p 1 : ℝ)) * ε) =
      Real.exp (-(2 * C * ε) * Real.log 10) := by
  rw [show (1 : ℝ) / (1 - (p 0 : ℝ)) = 10 by norm_num [p],
    show ((p 1 : unitInterval) : ℝ) = 1 / 2 by norm_num [p]]
  ring_nf

-- `e^{-m log 10} = 10^{-m}` for the natural numbers `m = 1, 2`.
theorem exp_neg_mul_log_ten (m : ℕ) : Real.exp (-(m : ℝ) * Real.log 10) = 1 / 10 ^ m := by
  rw [neg_mul, Real.exp_neg, ← Real.log_pow, Real.exp_log (by positivity), one_div]

-- Item 2 for the constant forecaster, with `C = 1` and `ε = 1` (cumulative regret `0 ≤ 1`):
-- the bound is `(1/5) e^{-2 log 10} = 1/500`.
example (n : ℕ) :
    (2 / 5 : ℝ) / 2 * Real.exp (-(1 * Real.log (1 / (1 - (p 0 : ℝ))) / (p 1 : ℝ)) * 1) =
      1 / 500 ∧
    (2 / 5 : ℝ) / 2 * Real.exp (-(1 * Real.log (1 / (1 - (p 0 : ℝ))) / (p 1 : ℝ)) * 1) ≤
      max (∫ x, simpleRegret (bernoulliEnvironment fun a ↦ (p a : ℝ)) x
          ∂forecastLaw (bernoulliEnvironment fun a ↦ (p a : ℝ)) constForecaster n)
        (∫ x, simpleRegret (bernoulliEnvironment fun a ↦ (p (Equiv.swap 0 2 a) : ℝ)) x
          ∂forecastLaw (bernoulliEnvironment fun a ↦ (p (Equiv.swap 0 2 a) : ℝ))
            constForecaster n) := by
  refine ⟨?_, (max_simpleRegret_bernoulli_ge p (i := 0) (j := 2) (l := 1) (by decide)
    (by decide) (by decide) (Δ := 2 / 5) (fun a ha ↦ by
      fin_cases a
      · exact absurd rfl ha
      all_goals norm_num [p])
    (by norm_num [p]) constForecaster n).2.1 1 1 (by norm_num [p])
    ((regret_pullOne n).trans_le (by norm_num))⟩
  rw [exp_bound, show -(2 * 1 * 1 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, exp_neg_mul_log_ten]
  norm_num

-- Item 2 for the adaptive forecaster after one round, with `C = 1/2` and `ε = 1` (cumulative
-- regret `1/2`): the bound is `(1/5) e^{-log 10} = 1/50`.
example :
    (2 / 5 : ℝ) / 2 * Real.exp (-(1 / 2 * Real.log (1 / (1 - (p 0 : ℝ))) / (p 1 : ℝ)) * 1) =
      1 / 50 ∧
    (2 / 5 : ℝ) / 2 * Real.exp (-(1 / 2 * Real.log (1 / (1 - (p 0 : ℝ))) / (p 1 : ℝ)) * 1) ≤
      max (∫ x, simpleRegret (bernoulliEnvironment fun a ↦ (p a : ℝ)) x
          ∂forecastLaw (bernoulliEnvironment fun a ↦ (p a : ℝ)) successForecaster 1)
        (∫ x, simpleRegret (bernoulliEnvironment fun a ↦ (p (Equiv.swap 0 2 a) : ℝ)) x
          ∂forecastLaw (bernoulliEnvironment fun a ↦ (p (Equiv.swap 0 2 a) : ℝ))
            successForecaster 1) := by
  refine ⟨?_, (max_simpleRegret_bernoulli_ge p (i := 0) (j := 2) (l := 1) (by decide)
    (by decide) (by decide) (Δ := 2 / 5) (fun a ha ↦ by
      fin_cases a
      · exact absurd rfl ha
      all_goals norm_num [p])
    (by norm_num [p]) successForecaster 1).2.1 (1 / 2) 1 (by norm_num [p])
    (regret_pullZero_one.trans_le (by norm_num))⟩
  rw [exp_bound, show -(2 * (1 / 2) * 1 : ℝ) = -((1 : ℕ) : ℝ) by norm_num, exp_neg_mul_log_ten]
  norm_num

-- Item 3 for the adaptive forecaster after one round: the bound is
-- `(1/5) (1/10)^{1/(1/2)} = 1/500`.
example :
    (2 / 5 : ℝ) / 2 * (1 - (p 0 : ℝ)) ^ (((1 : ℕ) : ℝ) / (p 1 : ℝ)) = 1 / 500 ∧
    (2 / 5 : ℝ) / 2 * (1 - (p 0 : ℝ)) ^ (((1 : ℕ) : ℝ) / (p 1 : ℝ)) ≤
      max (∫ x, simpleRegret (bernoulliEnvironment fun a ↦ (p a : ℝ)) x
          ∂forecastLaw (bernoulliEnvironment fun a ↦ (p a : ℝ)) successForecaster 1)
        (∫ x, simpleRegret (bernoulliEnvironment fun a ↦ (p (Equiv.swap 0 2 a) : ℝ)) x
          ∂forecastLaw (bernoulliEnvironment fun a ↦ (p (Equiv.swap 0 2 a) : ℝ))
            successForecaster 1) := by
  refine ⟨?_, (max_simpleRegret_bernoulli_ge p (i := 0) (j := 2) (l := 1) (by decide)
    (by decide) (by decide) (Δ := 2 / 5) (fun a ha ↦ by
      fin_cases a
      · exact absurd rfl ha
      all_goals norm_num [p])
    (by norm_num [p]) successForecaster 1).2.2⟩
  rw [show ((1 : ℕ) : ℝ) / (p 1 : ℝ) = 2 by norm_num [p], Real.rpow_two]
  norm_num [p]

end CSLibExtTest.MachineLearning.Bandit.SimpleRegretTradeoff
