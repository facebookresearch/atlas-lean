/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.MulticalibratedPredictors
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Def

/-! # Tests for multicalibrated predictors

A one-point law fixes the orientation of the definition, and a two-point law with two levels
pins what the one-point law cannot: that the label reaches the residual, and that the levels
are aggregated by adding their absolute residuals, not by taking the largest or by adding them
with their signs.
-/

open MeasureTheory Cslib.MachineLearning

namespace CSLibExtTest.MachineLearning.MulticalibratedPredictorsTests

/-! ### One individual -/

/-- The law of one individual `()` whose label is `true`. -/
private noncomputable def D₁ : Measure (Unit × Bool) := Measure.dirac ((), true)

private instance : IsProbabilityMeasure D₁ := by
  unfold D₁; infer_instance

private theorem levelResidual_D₁ (p c : Unit → ℝ) (v : ℝ) :
    levelResidual D₁ p c v = c () * (1 - v) * (if p () = v then 1 else 0) := by
  simp [levelResidual, D₁, integral_dirac]

/-- The auditor reaches the residual: scaling the auditor scales it. -/
private example (p : Unit → ℝ) (v : ℝ) :
    levelResidual D₁ p (fun _ => 2) v = 2 * levelResidual D₁ p (fun _ => 1) v := by
  simp only [levelResidual_D₁]
  ring

/-- The level reaches the residual: for the constant auditor `1` at the predicted level, the
residual is the label minus that level. -/
private example : levelResidual D₁ (fun _ => (1 / 4 : ℝ)) (fun _ => 1) (1 / 4) = 3 / 4 := by
  norm_num [levelResidual_D₁]

/-- A value the predictor does not take contributes nothing. -/
private example : levelResidual D₁ (fun _ => (1 / 4 : ℝ)) (fun _ => 1) (1 / 2) = 0 := by
  norm_num [levelResidual_D₁]

/-- The same, through the general lemma. -/
private example (c : Unit → ℝ) :
    levelResidual D₁ (fun _ => (1 / 4 : ℝ)) c (1 / 2) = 0 := by
  refine levelResidual_eq_zero ?_
  rintro ⟨x, hx⟩
  norm_num at hx

/-- The predictor that gives the individual its true label is `0`-multicalibrated for every
collection of auditors. -/
private theorem multicalibrated_true :
    Multicalibrated D₁ (fun _ => (1 : ℝ)) {0, 1} Set.univ 0 := by
  refine ⟨fun _ => by simp, fun c _ => ?_⟩
  simp [levelResidual_D₁]

/-- The predictor that gives it the wrong label is not `0`-multicalibrated: the constant
auditor `1` sees residual `1` on the level `0`. -/
private theorem not_multicalibrated_false :
    ¬ Multicalibrated D₁ (fun _ => (0 : ℝ)) {0, 1} {fun _ => 1} 0 := by
  intro h
  have hc : (fun _ : Unit => (1 : ℝ)) ∈ ({fun _ : Unit => (1 : ℝ)} : Set (Unit → ℝ)) := rfl
  have := h.2 _ hc
  norm_num [levelResidual_D₁] at this

/-- The level set must hold every value of the predictor, so a set that misses one fails the
predicate however small the residuals are. -/
private example : ¬ Multicalibrated D₁ (fun _ => (0 : ℝ)) {1} {fun _ => 1} 0 := by
  intro h
  simpa using h.1 ()

/-- The predicate does not depend on the set of levels: padding it with values the predictor
does not take changes nothing. -/
private example (C : Set (Unit → ℝ)) (α : ℝ) :
    Multicalibrated D₁ (fun _ => (1 : ℝ)) {0, 1} C α ↔
      Multicalibrated D₁ (fun _ => (1 : ℝ)) {0, 1, 1 / 2} C α := by
  refine multicalibrated_congr (fun x => ?_) (fun x => ?_) <;> simp

/-! ### Two individuals at two levels

The levels are added in absolute value: the constant auditor `1` has residuals `1/4` and
`-1/8`, so the sum is `3/8`, the largest is `1/4` and the signed sum is `1/8`, and the tests
below separate the three. -/

/-- A fair law on two individuals, the first labelled `true` and the second `false`. -/
private noncomputable def D₂ : Measure (Bool × Bool) :=
  (2⁻¹ : ENNReal) • Measure.dirac (true, true) + (2⁻¹ : ENNReal) • Measure.dirac (false, false)

/-- The predictor that says `1/2` on the first and `1/4` on the second. -/
private noncomputable def p₂ : Bool → ℝ := fun b => if b then 1 / 2 else 1 / 4

private theorem levelResidual_D₂ (c : Bool → ℝ) (v : ℝ) :
    levelResidual D₂ p₂ c v =
      2⁻¹ * (c true * (1 - v) * (if p₂ true = v then 1 else 0)) +
        2⁻¹ * (c false * (0 - v) * (if p₂ false = v then 1 else 0)) := by
  unfold levelResidual D₂
  rw [integral_add_measure ((Integrable.of_finite).smul_measure (by simp))
    ((Integrable.of_finite).smul_measure (by simp))]
  simp [integral_smul_measure, integral_dirac]

/-- For the constant auditor `1`, the two absolute level residuals, `1/4` and `1/8`, add up to
`3/8`. -/
private example : Multicalibrated D₂ p₂ {1 / 4, 1 / 2} {fun _ => 1} (3 / 8) := by
  refine ⟨fun b => by cases b <;> simp [p₂], fun c hc => ?_⟩
  rw [Set.mem_singleton_iff] at hc
  subst hc
  rw [Finset.sum_pair (by norm_num), levelResidual_D₂, levelResidual_D₂]
  norm_num [p₂, abs_of_neg, abs_of_pos]

/-- And no less: a bound of `1/3` fails, although the largest residual is `1/4` and the signed
sum is `1/8`. -/
private example : ¬ Multicalibrated D₂ p₂ {1 / 4, 1 / 2} {fun _ => 1} (1 / 3) := by
  intro h
  have := h.2 (fun _ => 1) rfl
  rw [Finset.sum_pair (by norm_num), levelResidual_D₂, levelResidual_D₂] at this
  norm_num [p₂] at this

/-! ### The comparisons -/

/-- A relative per-level bound gives the summed bound. -/
private example (α : ℝ) (hα : 0 ≤ α) :
    Multicalibrated D₁ (fun _ => (1 : ℝ)) {1} Set.univ α := by
  have hmass : levelMass D₁ (fun _ : Unit => (1 : ℝ)) 1 = 1 := by
    simp [levelMass, D₁]
  refine multicalibrated_of_relative (fun _ => by simp) (by simp [hmass]) fun c _ v hv => ?_
  have hv1 : v = 1 := by simpa using hv
  subst hv1
  rw [hmass, mul_one]
  simp [levelResidual_D₁, hα]

/-- The summed bound bounds each level residual. -/
private example (α : ℝ) (h : Multicalibrated D₁ (fun _ => (1 : ℝ)) {0, 1} Set.univ α) :
    |levelResidual D₁ (fun _ => (1 : ℝ)) (fun _ => 1) 0| ≤ α :=
  abs_levelResidual_le_of_multicalibrated h (Set.mem_univ _) (by simp)

end CSLibExtTest.MachineLearning.MulticalibratedPredictorsTests
