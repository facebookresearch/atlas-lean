/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.Bandit.TryingANewArm
import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Tests for trying a new arm

* A process: the success probability $p$ is drawn from the prior law $\rho$, and the play $t$ of the
  new option succeeds when an independent uniform variable $U_t$ on $[0, 1]$ is below $p$; the plays
  in a finite set of $k$ indices all succeed with probability $E p^k$, which gives every hypothesis
  of the theorems.
* The uniform prior law on this process: at the break-even value $5/9$ of two rounds the trying rule
  brings exactly $10/9$; some two-round rule beats the known option exactly when it pays less than
  $5/9$; with two rounds a known option that pays $1$ is better than the trying rule.
* Zero rounds: the trying rule brings $0$ and the break-even value is $0$, so the condition
  $n \ge 1$ of the break-even theorem cannot be dropped.
* The break-even value is at most $1$ for every prior law.
* A known success probability $p_0$: the break-even value is $p_0$ for every $n \ge 1$.
* A success probability $0$ or $1$ with probability $1/2$ each: the break-even value is $n/(n + 1)$,
  which grows from $1/2$ to $2/3$.
* A success probability $0$ or $1/2$ with probability $1/2$ each: $E[1/(1 - p)] = 3/2$, and the
  break-even value tends to $1/3$.
-/

open MeasureTheory Finset Filter unitInterval
open Cslib.MachineLearning.Bandit.TryingANewArm
open scoped Topology ENNReal

namespace CSLibExtTest.MachineLearning.Bandit.TryingANewArm

/-! ### A process: a success probability drawn from the prior, then independent trials -/

/-- The law of the success probability and of independent uniform variables, one per play. -/
noncomputable abbrev trialsLaw (ρ : Measure I) : Measure (I × (ℕ → I)) :=
  ρ.prod (Measure.infinitePi fun _ : ℕ => (volume : Measure I))

/-- The outcome of the play `t` of the new option: a success when the uniform variable of the
play is below the success probability. -/
noncomputable def outcome (t : ℕ) (ω : I × (ℕ → I)) : Bool := decide (ω.2 t < ω.1)

/-- The outcomes of the plays are measurable. -/
theorem measurable_outcome (t : ℕ) : Measurable (outcome t) := by
  refine measurable_to_bool ?_
  have : outcome t ⁻¹' {true} = {ω : I × (ℕ → I) | ω.2 t < ω.1} := by
    ext ω
    simp [outcome]
  rw [this]
  exact measurableSet_lt ((measurable_pi_apply t).comp measurable_snd) measurable_fst

/-- **For a probability prior, the plays in a finite set of indices all succeed with probability the
moment of order the number of plays.** -/
theorem trials_all_succeed (ρ : Measure I) (s : Finset ℕ) :
    (trialsLaw ρ).real {ω | ∀ t ∈ s, outcome t ω = true} = ∫ q, (q : ℝ) ^ s.card ∂ρ := by
  have hset : {ω : I × (ℕ → I) | ∀ t ∈ s, outcome t ω = true} =
      ⋂ t ∈ s, {ω : I × (ℕ → I) | ω.2 t < ω.1} := by
    ext ω
    simp [outcome]
  have hmeas : MeasurableSet (⋂ t ∈ s, {ω : I × (ℕ → I) | ω.2 t < ω.1}) :=
    MeasurableSet.biInter s.countable_toSet fun t _ =>
      measurableSet_lt ((measurable_pi_apply t).comp measurable_snd) measurable_fst
  have hslice : ∀ q : I, Prod.mk q ⁻¹' (⋂ t ∈ s, {ω : I × (ℕ → I) | ω.2 t < ω.1}) =
      Set.pi (s : Set ℕ) (fun _ => Set.Iio q) := by
    intro q
    ext u
    simp
  rw [hset, measureReal_def, Measure.prod_apply hmeas]
  simp_rw [hslice]
  rw [lintegral_congr fun q => Measure.infinitePi_pi (fun _ : ℕ => (volume : Measure I))
    (s := s) (t := fun _ => Set.Iio q) (fun t _ => measurableSet_Iio)]
  simp only [unitInterval.volume_Iio, prod_const]
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun q => pow_nonneg q.2.1 _)
    (by fun_prop)]
  congr 1
  exact lintegral_congr fun q => (ENNReal.ofReal_pow q.2.1 _).symm

/-- **The first $k$ plays all succeed with probability $E p^k$.** -/
theorem trials_run (ρ : Measure I) [IsProbabilityMeasure ρ] (k : ℕ) :
    (trialsLaw ρ).real {ω | ∀ t < k, outcome t ω = true} = unitIntervalMoment ρ k 0 := by
  have h := trials_all_succeed ρ (range k)
  simp only [mem_range, card_range] at h
  rw [h]
  simp [unitIntervalMoment]

/-- **The second play succeeds with probability $E p$.** -/
theorem trials_second (ρ : Measure I) [IsProbabilityMeasure ρ] :
    (trialsLaw ρ).real {ω | outcome 1 ω = true} = unitIntervalMoment ρ 1 0 := by
  have h := trials_all_succeed ρ {1}
  simp only [mem_singleton, forall_eq, card_singleton, pow_one] at h
  rw [h]
  simp [unitIntervalMoment]

/-! ### The uniform prior on the constructed process -/

/-- **At the break-even value $5/9$ of two rounds, the trying rule under the uniform prior brings
exactly $10/9$, twice $5/9$.** -/
theorem uniform_two_rounds_break_even :
    ∫ ω, triedReward (5 / 9) 2 (fun t => outcome t ω) ∂(trialsLaw volume) = 10 / 9 := by
  rw [trying_reward measurable_outcome (fun k _ => trials_run volume k)]
  have hm := (break_even_uniform).1
  simp only [sum_range_succ, range_zero, sum_empty, hm]
  norm_num

/-- **Under the uniform prior some two-round rule beats playing the known option twice exactly when
the known option pays less than $5/9$.** -/
theorem uniform_two_rounds_threshold (v : ℝ) :
    (∃ (first : Bool) (second : Option Bool → Bool),
      2 * v < ∫ ω, twoRoundReward v first second (fun t => outcome t ω) ∂(trialsLaw volume)) ↔
      v < 5 / 9 := by
  rw [two_rounds measurable_outcome (fun k _ => trials_run volume k) (trials_second volume),
    (break_even_uniform).2.2.2.1]

/-- **Under the uniform prior and with two rounds, the trying rule brings on average less than $2$,
what a known option that pays $1$ brings.** -/
theorem uniform_known_one :
    ∫ ω, triedReward 1 2 (fun t => outcome t ω) ∂(trialsLaw volume) < 2 * 1 := by
  have h := (trying_break_even measurable_outcome (le_refl 1 |>.trans (by norm_num : 1 ≤ 2))
    (fun k _ => trials_run volume k) 1).1
  rw [(break_even_uniform).2.2.2.1] at h
  have : ¬ ((2 : ℕ) : ℝ) * 1 ≤ ∫ ω, triedReward 1 2 (fun t => outcome t ω) ∂(trialsLaw volume) :=
    fun hle => absurd (h.1 hle) (by norm_num)
  push_cast at this
  linarith [not_le.1 this]

/-- **With zero rounds the trying rule brings $0$, as much as the known option, for every payment
$\lambda$, while the break-even value is $0$: the condition $n \ge 1$ cannot be dropped from the
break-even theorem.** -/
theorem zero_rounds (ρ : Measure I) [IsFiniteMeasure ρ] (v : ℝ) :
    ∫ ω, triedReward v 0 (fun t => outcome t ω) ∂(trialsLaw volume) = 0 * v ∧
      breakEven ρ 0 = 0 := by
  simp [triedReward, breakEven]

/-- **The break-even value is at most $1$ for every prior and every number of rounds.** -/
theorem break_even_le_one (ρ : Measure I) [IsProbabilityMeasure ρ] (n : ℕ) :
    breakEven ρ n ≤ 1 := by
  rw [breakEven]
  refine div_le_one_of_le₀ (sum_le_sum fun j _ => ?_)
    (sum_nonneg fun j _ => unitIntervalMoment_nonneg ρ j 0)
  have h := unitIntervalMoment_rec ρ j 0
  linarith [unitIntervalMoment_nonneg ρ j 1]

/-! ### A known success probability -/

/-- **When the success probability is known to be $p_0$, the break-even value is $p_0$ for every
number $n \ge 1$ of rounds.** -/
theorem known_probability (p₀ : I) (n : ℕ) (hn : 1 ≤ n) :
    breakEven (Measure.dirac p₀) n = p₀ :=
  (break_even_grows _).2.2.2 p₀ (by rw [ae_dirac_eq]; exact eventually_pure.2 rfl) n hn

/-! ### A success probability $0$ or $1$ with probability $1/2$ each -/

/-- The prior with the weight $1/2$ on $0$ and on $1$. -/
noncomputable def coinPrior : Measure I := (2 : ℝ≥0∞)⁻¹ • (Measure.dirac 0 + Measure.dirac 1)

instance coinPrior_isProbabilityMeasure : IsProbabilityMeasure coinPrior :=
  ⟨by
    simp only [coinPrior, smul_apply, add_apply, measure_univ, smul_eq_mul]
    rw [one_add_one_eq_two, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]⟩

/-- The moments of the prior with the weight $1/2$ on $0$ and on $1$. -/
theorem coin_moment (j : ℕ) : unitIntervalMoment coinPrior j 0 = ((0 : ℝ) ^ j + 1) / 2 := by
  rw [unitIntervalMoment, coinPrior, integral_smul_measure,
    integral_add_measure (integrable_unitInterval_mixedPow _ j 0)
      (integrable_unitInterval_mixedPow _ j 0), integral_dirac, integral_dirac]
  simp
  ring

/-- **For a success probability $0$ or $1$ with probability $1/2$ each, the break-even value of $n$
rounds is $n/(n + 1)$, for every $n \ge 1$.** -/
theorem coin_break_even (n : ℕ) (hn : 1 ≤ n) : breakEven coinPrior n = n / (n + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hs1 : ∑ j ∈ range (m + 1), unitIntervalMoment coinPrior (j + 1) 0 = (m + 1) / 2 := by
    simp [coin_moment]
    ring
  have hs0 : ∑ j ∈ range (m + 1), unitIntervalMoment coinPrior j 0 = m / 2 + 1 := by
    rw [sum_range_succ']
    simp [coin_moment]
    ring
  rw [breakEven, hs1, hs0]
  push_cast
  field_simp
  ring

/-- **For a success probability $0$ or $1$ with probability $1/2$ each, the break-even value grows
from $1/2$ for one round to $2/3$ for two rounds.** -/
theorem coin_grows : breakEven coinPrior 1 = 1 / 2 ∧ breakEven coinPrior 2 = 2 / 3 := by
  refine ⟨?_, ?_⟩
  · rw [coin_break_even 1 le_rfl]; norm_num
  · rw [coin_break_even 2 (by norm_num)]; norm_num

/-! ### A success probability $0$ or $1/2$ with probability $1/2$ each -/

/-- The point $1/2$ of the unit interval. -/
noncomputable def half : I := ⟨1 / 2, by norm_num, by norm_num⟩

/-- The prior with the weight $1/2$ on $0$ and on $1/2$. -/
noncomputable def halfPrior : Measure I := (2 : ℝ≥0∞)⁻¹ • (Measure.dirac 0 + Measure.dirac half)

instance halfPrior_isProbabilityMeasure : IsProbabilityMeasure halfPrior :=
  ⟨by
    simp only [halfPrior, smul_apply, add_apply, measure_univ, smul_eq_mul]
    rw [one_add_one_eq_two, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]⟩

/-- **For a success probability $0$ or $1/2$ with probability $1/2$ each, the mean of
$1/(1 - p)$ is $3/2$ and the break-even value tends to $1 - 2/3 = 1/3$.** -/
theorem half_prior_limit :
    ∫⁻ q, (ENNReal.ofReal (1 - (q : ℝ)))⁻¹ ∂halfPrior = 3 / 2 ∧
      Tendsto (breakEven halfPrior) atTop (𝓝 (1 / 3)) := by
  have hM : ∫⁻ q, (ENNReal.ofReal (1 - (q : ℝ)))⁻¹ ∂halfPrior = 3 / 2 := by
    rw [halfPrior, lintegral_smul_measure, lintegral_add_measure, lintegral_dirac, lintegral_dirac]
    have hh : (1 : ℝ) - (half : ℝ) = 1 / 2 := by norm_num [half]
    simp only [Set.Icc.coe_zero, sub_zero, ENNReal.ofReal_one, inv_one, hh]
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat,
      one_div, inv_inv]
    rw [ENNReal.div_eq_inv_mul]
    ring_nf
  refine ⟨hM, ?_⟩
  have hfin : ∫⁻ q, (ENNReal.ofReal (1 - (q : ℝ)))⁻¹ ∂halfPrior ≠ ∞ := by
    rw [hM]
    exact ENNReal.div_ne_top ENNReal.ofNat_ne_top two_ne_zero
  have h := ((break_even_limit halfPrior).1 hfin).2
  rw [hM] at h
  convert h using 2
  rw [ENNReal.toReal_div]
  norm_num

end CSLibExtTest.MachineLearning.Bandit.TryingANewArm
