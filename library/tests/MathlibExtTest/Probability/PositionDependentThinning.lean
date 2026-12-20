/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.PositionDependentThinning
import Mathlib.Tactic.NormNum

/-!
# Tests for position-dependent Poisson thinning

The examples check the retained-process law and joint singleton counts with distinct interior
retention probabilities, both endpoint probabilities, and zero intensity.
-/

@[expose] public section

open Function MeasureTheory ProbabilityTheory Set MathlibExt.Probability.PoissonPointProcess
open scoped ENNReal NNReal

namespace MathlibExtTest.Probability.PositionDependentThinning

private noncomputable def intensity : Measure Bool :=
  Measure.dirac true + ((2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac false

private instance : IsFiniteMeasure intensity := by
  constructor
  simp [intensity, add_apply, smul_apply]

private noncomputable def retention : Bool → unitInterval
  | true => ⟨((1 / 2 : ℝ≥0) : ℝ), by constructor <;> norm_num⟩
  | false => ⟨((3 / 4 : ℝ≥0) : ℝ), by constructor <;> norm_num⟩

private noncomputable def retainedIntensity : Measure Bool :=
  ((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac true + ((3 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac false

private instance : IsFiniteMeasure retainedIntensity := by
  constructor
  simp only [retainedIntensity, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one,
    ← ENNReal.coe_add]
  exact ENNReal.coe_lt_top

private theorem density_eq :
    intensity.withDensity (fun x => ENNReal.ofReal (retention x : ℝ)) = retainedIntensity := by
  simp only [intensity, retainedIntensity, withDensity_add_measure, withDensity_smul_measure,
    dirac_withDensity, retention, ENNReal.ofReal_coe_nnreal, smul_smul, ← ENNReal.coe_mul]
  norm_num

example : thinnedPoissonPointProcess intensity retention = poissonPointProcess retainedIntensity := by
  have h := (poissonPointProcess_thinning.{0, 0} intensity retention (by fun_prop)).1
  simpa only [density_eq] using h

example : (thinnedPoissonPointProcess intensity retention).map (fun η b => η {b}) =
    Measure.pi fun b : Bool =>
      (poissonMeasure (if b then (1 / 2 : ℝ≥0) else 3 / 2)).map (Nat.cast : ℕ → ℝ≥0∞) := by
  have h := (poissonPointProcess_thinning.{0, 0} intensity retention (by fun_prop)).2
    Bool (fun b => {b}) (fun _ => measurableSet_singleton _)
      (fun _ _ h => Set.disjoint_singleton.2 h)
  rw [density_eq] at h
  have hcounts (b : Bool) : retainedIntensity {b} =
      ((if b then 1 / 2 else 3 / 2 : ℝ≥0) : ℝ≥0∞) := by
    cases b <;> simp [retainedIntensity, -ENNReal.coe_div, -ENNReal.coe_inv]
  have hmeans (b : Bool) : (retainedIntensity {b}).toNNReal =
      if b then (1 / 2 : ℝ≥0) else 3 / 2 := by
    rw [hcounts]
    cases b <;> exact ENNReal.toNNReal_coe _
  simpa only [hmeans] using h

example : thinnedPoissonPointProcess intensity (fun _ => (0 : unitInterval)) =
    poissonPointProcess (0 : Measure Bool) := by
  simpa using (poissonPointProcess_thinning.{0, 0} intensity (fun _ => 0) measurable_const).1

example : thinnedPoissonPointProcess intensity (fun _ => (1 : unitInterval)) =
    poissonPointProcess intensity := by
  simpa using (poissonPointProcess_thinning.{0, 0} intensity (fun _ => 1) measurable_const).1

example : thinnedPoissonPointProcess (0 : Measure Bool) retention =
    poissonPointProcess (0 : Measure Bool) := by
  simpa using (poissonPointProcess_thinning.{0, 0} (0 : Measure Bool) retention (by fun_prop)).1

end MathlibExtTest.Probability.PositionDependentThinning
