/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.ZipfLearningCurve
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# Tests for the learning curve of a learner that is right on the features it has seen

* Two independent draws, each $0$ or $1$ with probability $1/2$: the second differs from the first
  with probability $1/2$, the sum $\sum_k p_k (1 - p_k)$.
* The same law with $2$ training draws: the error is $1/4$; the upper bound with the $2$ features
  gives $1/e$, and the lower bound with the threshold $1/2$ gives $1/4$, so it is attained.
* The Zipf law with exponent $2$ and $100$ training draws: the error lies between $1/240$ and
  $1/5$.

Every hypothesis of the theorems is proved for these examples.
-/

namespace CSLibExtTest.MachineLearning.ZipfLearningCurve

open MeasureTheory ProbabilityTheory Finset Cslib.MachineLearning.ZipfLearningCurve

-- The law with probability $1/2$ on each of the features $0$ and $1$.
private noncomputable def coin : ℕ → ℝ := fun k => if k < 2 then 1 / 2 else 0

-- Outside the features $0$ and $1$, the coin law vanishes.
private theorem coin_eq_zero {k : ℕ} (hk : k ∉ range 2) : coin k = 0 := by
  simp only [mem_range, not_lt] at hk
  simp [coin, show ¬ k < 2 by omega]

-- The coin law has sum $1$.
private theorem hasSum_coin : HasSum coin 1 := by
  have h : HasSum coin (∑ k ∈ range 2, coin k) :=
    hasSum_sum_of_ne_finset_zero fun k hk => coin_eq_zero hk
  convert h using 1
  simp [coin, sum_range_succ]; norm_num

-- The error of the coin law with $n$ draws is $(1/2)^n$.
private theorem unseenMass_coin (n : ℕ) : unseenMass coin n = (1 / 2) ^ n := by
  rw [unseenMass, tsum_eq_sum (s := range 2) fun k hk => by simp [coin_eq_zero hk]]
  simp only [sum_range_succ, range_zero, sum_empty, coin]
  norm_num
  ring

-- The coin law as a probability mass function.
private noncomputable def coinPMF : PMF ℕ :=
  PMF.ofFinset (fun k => ENNReal.ofReal (coin k)) (range 2)
    (by simp [coin, sum_range_succ, ENNReal.inv_two_add_inv_two])
    (fun k hk => by simp [coin_eq_zero hk])

-- Its weight of each feature is the coin law.
private theorem coinPMF_real (k : ℕ) : coinPMF.toMeasure.real {k} = coin k := by
  rw [measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton k)]
  simp only [coinPMF, PMF.ofFinset_apply]
  exact ENNReal.toReal_ofReal (by unfold coin; split_ifs <;> norm_num)

/-- Two independent draws, each $0$ or $1$ with probability $1/2$: the second differs from the
first with probability $1/2$. -/
example :
    (Measure.pi fun _ : Fin 2 => coinPMF.toMeasure).real
      {ω | ∀ i : Fin 1, ω i.castSucc ≠ ω (Fin.last 1)} = 1 / 2 := by
  have h := unseen_probability (μ := Measure.pi fun _ : Fin 2 => coinPMF.toMeasure) (p := coin)
    (fun i ω => ω i) (fun i => measurable_pi_apply i)
    (iIndepFun_pi (X := fun _ x => x) fun _ => aemeasurable_id)
    (fun i k => by
      rw [measureReal_def, ← Measure.map_apply (measurable_pi_apply i) (measurableSet_singleton k),
        (measurePreserving_eval _ i).map_eq, ← measureReal_def, coinPMF_real])
  rw [h, unseenMass_coin]
  norm_num

/-- The coin law with $2$ training draws: the error $1/4$, at most $1/e$ by the upper bound with
the $2$ features, and at least $1/4$, attained, by the lower bound with the threshold $1/2$. -/
example : unseenMass coin 2 = 1 / 4 ∧ unseenMass coin 2 ≤ 1 / Real.exp 1 ∧
    (1 - 1 / 2 : ℝ) ^ 2 * 1 ≤ unseenMass coin 2 := by
  have hc0 : ∀ k, 0 ≤ coin k := fun k => by unfold coin; split_ifs <;> norm_num
  obtain ⟨hup, hlow⟩ := unseenMass_bounds hc0 hasSum_coin (n := 2) (by norm_num)
  refine ⟨by rw [unseenMass_coin]; norm_num, ?_, ?_⟩
  · have hu := hup (range 2)
    have hrest : ∑' k, (↑(range 2) : Set ℕ)ᶜ.indicator coin k = 0 := by
      have : (fun k => (↑(range 2) : Set ℕ)ᶜ.indicator coin k) = fun _ => 0 := by
        funext k
        by_cases hk : k ∈ range 2
        · exact Set.indicator_of_notMem (by simpa using hk) coin
        · simp [coin_eq_zero hk]
      rw [this, tsum_zero]
    rw [hrest, card_range] at hu
    calc unseenMass coin 2 ≤ (2 : ℕ) / (Real.exp 1 * (2 : ℕ)) + 0 := hu
      _ = 1 / Real.exp 1 := by rw [add_zero]; push_cast; field_simp
  · have hl := hlow (1 / 2) (by norm_num) (by norm_num)
    have hall : ∑' k, {k | coin k ≤ 1 / 2}.indicator coin k = 1 := by
      have : (fun k => {k | coin k ≤ 1 / 2}.indicator coin k) = coin := by
        funext k
        exact Set.indicator_of_mem (show coin k ≤ 1 / 2 by unfold coin; split_ifs <;> norm_num) _
      rw [this]
      exact hasSum_coin.tsum_eq
    rw [hall] at hl
    exact hl

/-- The Zipf law with exponent $2$ and $100$ training draws: the error lies between $1/240$ and
$1/5$. -/
example : 1 / 240 ≤ unseenMass (zipfLaw 1) 100 ∧ unseenMass (zipfLaw 1) 100 ≤ 1 / 5 := by
  obtain ⟨-, -, hlow, hup⟩ := zipf_learning_curve (α := 1) one_pos (n := 100) (by norm_num)
  have hr : ((100 : ℕ) : ℝ) ^ (-((1 : ℝ) / (1 + 1))) = 1 / 10 := by
    rw [Real.rpow_neg (by norm_num), show (1 : ℝ) / (1 + 1) = 1 / 2 by norm_num,
      ← Real.sqrt_eq_rpow, show ((100 : ℕ) : ℝ) = 10 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    norm_num
  rw [hr, Real.rpow_neg_one] at hlow
  rw [hr] at hup
  constructor
  · calc (1 : ℝ) / 240 = 4⁻¹ / (3 * (1 + 1)) * (1 / 10) := by norm_num
      _ ≤ _ := hlow
  · calc unseenMass (zipfLaw 1) 100 ≤ (1 + 1 / 1) * (1 / 10) := hup
      _ = 1 / 5 := by norm_num

end CSLibExtTest.MachineLearning.ZipfLearningCurve
