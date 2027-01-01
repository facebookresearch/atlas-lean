/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.Bandit.DuelsBetweenTwoLearners
import Mathlib.Probability.ProbabilityMassFunction.Integrals

open Finset MeasureTheory ProbabilityTheory
open Cslib.MachineLearning.PreferenceGame.Unregularized
open Cslib.MachineLearning.DuelsBetweenTwoLearners

namespace CSLibExtTest.MachineLearning.Bandit.DuelsBetweenTwoLearners

/-- Two answers: `true` beats `false` with probability `3/4`. -/
@[nolint docBlame]
noncomputable def coinP (a b : Bool) : ℝ := if a = b then 1 / 2 else if a then 3 / 4 else 1 / 4

/-- The preference of two answers satisfies `P(a, b) + P(b, a) = 1`. -/
@[nolint docBlame]
theorem coinP_add (a b : Bool) : coinP a b + coinP b a = 1 := by
  cases a <;> cases b <;> norm_num [coinP]

/-- With two answers, `true` beating `false` with probability $3/4$, and one round in which the
first learner plays `true` and the second `false`: against `true` the regrets are $0$ and $1/4$,
their sum is $(P(z, x_0) - 1/2) + (P(z, y_0) - 1/2) = 1/4$, and the clear-winner bound
$1 \le (1/4)/(1/4)$ is reached with $\Delta = 1/4$. -/
theorem two_answers :
    firstRegret coinP (fun _ => true) (fun _ => false) 1 true = 0 ∧
    secondRegret coinP (fun _ => true) (fun _ => false) 1 true = 1 / 4 ∧
    firstRegret coinP (fun _ => true) (fun _ => false) 1 true +
        secondRegret coinP (fun _ => true) (fun _ => false) 1 true =
      ∑ _t ∈ range 1, ((coinP true true - 1 / 2) + (coinP true false - 1 / 2)) ∧
    (((#{t ∈ range 1 | (fun _ => true) t ≠ true} +
        #{t ∈ range 1 | (fun _ => false) t ≠ true} : ℕ) : ℝ) ≤
      (firstRegret coinP (fun _ => true) (fun _ => false) 1 true +
        secondRegret coinP (fun _ => true) (fun _ => false) 1 true) / (1 / 4)) := by
  refine ⟨by norm_num [firstRegret, coinP], by norm_num [secondRegret, coinP],
    regrets_add coinP_add _ _ 1 true, ?_⟩
  exact clear_winner coinP_add (by norm_num) (fun a ha => by
    cases a
    · norm_num [coinP]
    · exact absurd rfl ha) _ _ 1

/-- Rock–paper–scissors on `Fin 3`: the answer `a + 1` beats `a`. -/
@[nolint docBlame]
noncomputable def rps (a b : Fin 3) : ℝ := if a = b then 1 / 2 else if a = b + 1 then 1 else 0

/-- Rock–paper–scissors satisfies `P(a, b) + P(b, a) = 1`. -/
@[nolint docBlame]
theorem rps_add (a b : Fin 3) : rps a b + rps b a = 1 := by
  fin_cases a <;> fin_cases b <;> norm_num [rps]

/-- The first learner plays rock, paper, scissors, rock, … -/
@[nolint docBlame]
def cycle (t : ℕ) : Fin 3 := ⟨t % 3, Nat.mod_lt _ (by norm_num)⟩

/-- The second learner plays the answer that beats the one of the first learner. -/
@[nolint docBlame]
def beater (t : ℕ) : Fin 3 := cycle t + 1

/-- In rock–paper–scissors with the first learner cycling and the second playing the answer that
beats it, after $3$ rounds the first learner has the regret $3/2$ and the second the regret
$-3/2$ against every answer; every answer has the share $1/3$, and the uniform law is a von
Neumann winner. -/
theorem rps_cycling :
    (∀ z, firstRegret rps cycle beater 3 z = 3 / 2) ∧
    (∀ z, secondRegret rps cycle beater 3 z = -(3 / 2)) ∧
    (∀ a, playShare cycle beater 3 a = 1 / 3) ∧
    ∀ π : PMF (Fin 3), (∀ a, (π a).toReal = playShare cycle beater 3 a) →
      IsVonNeumannWinner rps π := by
  have h1 : ∀ z, firstRegret rps cycle beater 3 z = 3 / 2 := by
    intro z
    fin_cases z <;> norm_num [firstRegret, sum_range_succ, rps, cycle, beater]
  have h2 : ∀ z, secondRegret rps cycle beater 3 z = -(3 / 2) := by
    intro z
    fin_cases z <;> norm_num [secondRegret, sum_range_succ, rps, cycle, beater]
  refine ⟨h1, h2, fun a => ?_, ?_⟩
  · have hc : ∀ a : Fin 3, #{t ∈ range 3 | cycle t = a} + #{t ∈ range 3 | beater t = a} = 2 := by
      decide
    rw [playShare, hc a]
    norm_num
  · exact (average_play rps_add cycle beater (by norm_num) (R := 0)
      fun z => by rw [h1 z, h2 z]; norm_num).2.2.2 le_rfl

/-- After no round both regrets are $0$, as is every share. -/
theorem zero_rounds (x y : ℕ → Fin 3) (z a : Fin 3) :
    firstRegret rps x y 0 z = 0 ∧ secondRegret rps x y 0 z = 0 ∧ playShare x y 0 a = 0 := by
  simp [firstRegret, secondRegret, playShare]

/-- When both learners play $z$ in every round, both sides of the identity are $0$. -/
theorem always_z (z : Fin 3) (T : ℕ) :
    firstRegret rps (fun _ => z) (fun _ => z) T z +
        secondRegret rps (fun _ => z) (fun _ => z) T z = 0 ∧
    ∑ t ∈ range T, ((rps z ((fun _ => z) t) - 1 / 2) + (rps z ((fun _ => z) t) - 1 / 2)) = 0 := by
  refine ⟨by simp [firstRegret, secondRegret], by simp [rps]⟩

/-- The law of a coin that shows `true` with probability `3/4`. -/
@[nolint docBlame]
noncomputable def coinLaw : Measure Bool :=
  (PMF.ofFintype (fun b => if b then 3 / 4 else 1 / 4) (by
    rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true]
    rw [ENNReal.div_add_div_same, show (3 : ENNReal) + 1 = 4 by norm_num,
      ENNReal.div_self (by norm_num) (by norm_num)])).toMeasure

/-- The coin law is a probability law. -/
@[nolint docBlame]
instance isProbabilityMeasure_coinLaw : IsProbabilityMeasure coinLaw := by
  unfold coinLaw
  infer_instance

/-- With the first learner always playing `true` and the second `false`, and the outcome the
coin that shows `true` with probability $3/4 = P(\mathrm{true}, \mathrm{false})$, the theorem on
random plays applies: in one round the mean win of the first learner is $3/4$, and the means of
the regrets computed from the outcomes add up to $1/4$ against `true`. -/
theorem coin_outcomes :
    ∫ ω, ∑ _t ∈ range 1, (if ω then (1 : ℝ) else 0) ∂coinLaw = 3 / 4 ∧
    ∫ ω, ∑ t ∈ range 1, (coinP true ((fun _ _ => false) t ω) - (if ω then (1 : ℝ) else 0))
        ∂coinLaw +
      ∫ ω, ∑ t ∈ range 1,
        (coinP true ((fun _ _ => true) t ω) - (1 - (if ω then (1 : ℝ) else 0))) ∂coinLaw =
      1 / 4 := by
  have hint : ∀ f : Bool → ℝ, ∫ ω, f ω ∂coinLaw = 3 / 4 * f true + 1 / 4 * f false := by
    intro f
    rw [coinLaw, PMF.integral_eq_sum, Fintype.sum_bool]
    simp only [PMF.ofFintype_apply, ↓reduceIte, Bool.false_eq_true, smul_eq_mul]
    rw [ENNReal.toReal_div, ENNReal.toReal_div]
    norm_num
  have hu : coinLaw.real {false, true} = 1 := by
    have h : ({false, true} : Set Bool) = Set.univ := by
      ext b
      cases b <;> simp
    rw [h]
    exact probReal_univ
  have hW : ∀ t : ℕ, Integrable (fun ω : Bool => if ω then (1 : ℝ) else 0) coinLaw :=
    fun _ => Integrable.of_finite
  have hmean : ∀ (t : ℕ) (a b : Bool),
      ∫ ω, {ω | (fun _ _ => true : ℕ → Bool → Bool) t ω = a ∧
        (fun _ _ => false : ℕ → Bool → Bool) t ω = b}.indicator
          (fun ω : Bool => if ω then (1 : ℝ) else 0) ω ∂coinLaw =
        coinP a b * coinLaw.real {ω | (fun _ _ => true : ℕ → Bool → Bool) t ω = a ∧
          (fun _ _ => false : ℕ → Bool → Bool) t ω = b} := by
    intro t a b
    cases a <;> cases b <;>
      simp [coinP, hint, hu]
  obtain ⟨h1, -, -, h4⟩ := only_wins_seen (P := coinP) coinP_add
    (x := fun _ _ => true) (y := fun _ _ => false) (fun _ => measurable_const)
    (fun _ => measurable_const) hW hmean 1 true
  refine ⟨?_, ?_⟩
  · rw [h1, hint]
    norm_num [coinP]
  · rw [h4, hint]
    norm_num [coinP]

end CSLibExtTest.MachineLearning.Bandit.DuelsBetweenTwoLearners
