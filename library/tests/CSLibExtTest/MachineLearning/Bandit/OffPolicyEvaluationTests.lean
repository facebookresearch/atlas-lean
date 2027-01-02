/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.Bandit.OffPolicyEvaluation
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Tests for off-policy evaluation in a bandit

Two actions, `true` and `false`. The behavior policy plays `true` with probability `1/4`, and the
target policy always plays `true`.

* Without noise and with the rewards `r(true) = 1`, `r(false) = 0`, the value is `1`. From one
  sample the regression estimator has mean squared error `3/4` and importance weighting `3`; from
  two samples, `9/16` and `3/2`. From `n` samples, every estimator has error at least
  `(3/4)^n / 4` for some rewards in `{0, 1}`, and the regression estimator at most `2 (3/4)^n`.
* For every `n ≥ 1`, with independent actions of the behavior policy and the constant reward `1`
  without noise, importance weighting has the error `3 / n`, while the error of the regression
  estimator is at most `2 (3/4)^n`.
-/

namespace CSLibExtTest.MachineLearning.Bandit.OffPolicyEvaluation

open Cslib.MachineLearning.Bandit.OffPolicyEvaluation Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- The behavior policy: `true` with probability `1/4`. -/
noncomputable def behavior (a : Bool) : ℝ := if a then 1 / 4 else 3 / 4

/-- The target policy: always `true`. -/
noncomputable def target (a : Bool) : ℝ := if a then 1 else 0

/-- The reward of `true` is `1`, that of `false` is `0`. -/
noncomputable def reward (a : Bool) : ℝ := if a then 1 else 0

theorem behavior_nonneg (a : Bool) : 0 ≤ behavior a := by
  cases a <;> norm_num [behavior]

theorem sum_behavior : ∑ a, behavior a = 1 := by
  simp [behavior]
  norm_num

theorem value_eq : ∑ a, target a * reward a = 1 := by
  simp [target, reward]

/-! ### One and two samples, without noise -/

-- A sum over the samples of size one.
theorem sum_fin_one (f : (Fin 1 → Bool) → ℝ) :
    ∑ x : Fin 1 → Bool, f x = f (fun _ => true) + f (fun _ => false) := by
  rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp]
  simp
  rfl

-- A sum over the samples of size two.
theorem sum_fin_two (f : (Fin 2 → Bool) → ℝ) :
    ∑ x : Fin 2 → Bool, f x =
      f ![true, true] + f ![true, false] + f ![false, true] + f ![false, false] := by
  rw [← (piFinTwoEquiv fun _ => Bool).symm.sum_comp, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  have h : ∀ a b : Bool, (piFinTwoEquiv fun _ => Bool).symm (a, b) = ![a, b] := fun a b => by
    funext i
    fin_cases i <;> rfl
  simp only [h]
  ring

-- From one sample, the regression estimator has error `3/4`.
example : ∑ x : Fin 1 → Bool, (∏ i, behavior (x i)) *
    (regression target x (fun i => reward (x i)) - ∑ a, target a * reward a) ^ 2 = 3 / 4 := by
  rw [sum_fin_one, value_eq]
  simp [regression, count, behavior, target, reward]

-- From one sample, importance weighting has error `3`.
example : ∑ x : Fin 1 → Bool, (∏ i, behavior (x i)) *
    (importanceWeighting behavior target x (fun i => reward (x i)) -
      ∑ a, target a * reward a) ^ 2 = 3 := by
  rw [sum_fin_one, value_eq]
  simp [importanceWeighting, behavior, target, reward]
  norm_num

-- From two samples, the regression estimator has error `9/16`.
example : ∑ x : Fin 2 → Bool, (∏ i, behavior (x i)) *
    (regression target x (fun i => reward (x i)) - ∑ a, target a * reward a) ^ 2 = 9 / 16 := by
  rw [sum_fin_two, value_eq]
  have h1 : count ![true, true] true = 2 := by decide
  have h2 : count ![true, false] true = 1 := by decide
  have h3 : count ![false, true] true = 1 := by decide
  have h4 : count ![false, false] true = 0 := by decide
  simp [regression, Fin.sum_univ_two, Fin.prod_univ_two, h1, h2, h3, behavior, target,
    reward]
  norm_num

-- From two samples, importance weighting has error `3/2`.
example : ∑ x : Fin 2 → Bool, (∏ i, behavior (x i)) *
    (importanceWeighting behavior target x (fun i => reward (x i)) -
      ∑ a, target a * reward a) ^ 2 = 3 / 2 := by
  rw [sum_fin_two, value_eq]
  simp [importanceWeighting, Fin.sum_univ_two, Fin.prod_univ_two, behavior, target, reward]
  norm_num

-- Every estimator has error at least `(3/4)^n / 4` for some rewards in `{0, 1}`, and the
-- regression estimator has error at most `2 (3/4)^n` for the rewards above.
example (n : ℕ) (f : (Fin n → Bool) → (Fin n → ℝ) → ℝ) :
    (∃ r : Bool → ℝ, (∀ a, r a = 0 ∨ r a = 1) ∧ (3 / 4 : ℝ) ^ n / 4 ≤
      ∑ x : Fin n → Bool, (∏ i, behavior (x i)) *
        (f x (fun i => r (x i)) - ∑ a, target a * r a) ^ 2) ∧
    ∑ x : Fin n → Bool, (∏ i, behavior (x i)) *
        (regression target x (fun i => reward (x i)) - ∑ a, target a * reward a) ^ 2 ≤
      2 * (3 / 4) ^ n := by
  have h := regression_minimax_noiseless (n := n) behavior_nonneg sum_behavior target
  have hε : ∑ a, target a ^ 2 * (1 - behavior a) ^ n = (3 / 4) ^ n := by
    simp [target, behavior]
    norm_num
  rw [hε] at h
  refine ⟨h.1 f, ?_⟩
  have := h.2 reward fun a => by cases a <;> simp [reward]
  simpa using this

/-! ### Any number of samples, on the product space -/

section Product

variable (n : ℕ)

/-- The law of one action: `true` with probability `1/4`. -/
noncomputable def lawB : PMF Bool :=
  PMF.ofFintype (fun b => if b then 1 / 4 else 3 / 4) (by
    rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true]
    rw [ENNReal.div_add_div_same, show (1 : ℝ≥0∞) + 3 = 4 by norm_num]
    exact ENNReal.div_self (by norm_num) (by norm_num))

/-- The law of `n` independent actions. -/
noncomputable def lawN : Measure (Fin n → Bool) := Measure.pi fun _ => (lawB).toMeasure

instance : IsProbabilityMeasure (lawN n) := by
  unfold lawN
  infer_instance

theorem lawB_real (a : Bool) : (lawB.toMeasure).real {a} = behavior a := by
  rw [measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a)]
  cases a <;> simp [lawB, behavior, ENNReal.toReal_div]

theorem lawN_real (i : Fin n) (a : Bool) :
    (lawN n).real {x | x i = a} = behavior a := by
  have h := (measurePreserving_eval (μ := fun _ : Fin n => (lawB).toMeasure) i).measure_preimage
    (s := {a}) (measurableSet_singleton a).nullMeasurableSet
  rw [← lawB_real, measureReal_def, measureReal_def]
  exact congrArg ENNReal.toReal h

theorem integral_lawN (i : Fin n) (g : Bool → ℝ) :
    ∫ x, g (x i) ∂(lawN n) = ∑ b, behavior b * g b := by
  have hmp := measurePreserving_eval (μ := fun _ : Fin n => (lawB).toMeasure) i
  have h := integral_map (μ := lawN n) (measurable_pi_apply i).aemeasurable
    (f := g) (measurable_of_countable g).aestronglyMeasurable
  rw [show Measure.map (Function.eval i) (lawN n) = lawB.toMeasure from hmp.map_eq] at h
  rw [show (fun x : Fin n → Bool => g (x i)) = fun x => g (Function.eval i x) from rfl, ← h,
    PMF.integral_eq_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [smul_eq_mul, ← lawB_real, measureReal_def, PMF.toMeasure_apply_singleton _ _
    (measurableSet_singleton b)]

-- Importance weighting has the error `3 / n`, and the regression estimator at most `2 (3/4)^n`.
example (hn : 0 < n) :
    ∫ x, (importanceWeighting behavior target x (fun _ => 1) - ∑ a, target a * 1) ^ 2
      ∂(lawN n) = 3 / n ∧
    ∫ x, (regression target x (fun _ => 1) - ∑ a, target a * 1) ^ 2 ∂(lawN n) ≤
      2 * (3 / 4) ^ n := by
  have hind : iIndepFun (fun i (x : Fin n → Bool) => (x i, (1 : ℝ))) (lawN n) :=
    iIndepFun_pi (X := fun _ (b : Bool) => (b, (1 : ℝ))) fun _ =>
      (measurable_id.prodMk measurable_const).aemeasurable
  have h := error_importanceWeighting_regression (μ := lawN n) (πD := behavior) (π := target)
    (r := fun _ => 1) (σ2 := fun _ => 0) (A := fun i x => x i) (R := fun _ _ => 1)
    (fun a => by cases a <;> norm_num [behavior]) (fun i => measurable_pi_apply i)
    (fun _ => measurable_const) hind (lawN_real n)
    (fun _ => memLp_const 1)
    (fun i a => by
      have := integral_lawN n i (fun b => 1 * (if b = a then 1 else 0))
      rw [this]
      cases a <;> simp [behavior])
    (fun i a => by simp)
  obtain ⟨h1, -, h3⟩ := h
  refine ⟨?_, ?_⟩
  · rw [(h1 hn).2]
    simp [target, behavior]
    norm_num
  · have := h3 hn 1 (fun _ => by simp)
    simp only [mul_zero, zero_div, sum_const_zero, mul_zero, zero_add] at this
    refine this.trans (le_of_eq ?_)
    simp [target, behavior]
    norm_num

end Product

end CSLibExtTest.MachineLearning.Bandit.OffPolicyEvaluation
