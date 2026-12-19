/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Ecology.FitnessThresholdGlivenkoCantelli
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-!
# Tests for the fitness-threshold Glivenko–Cantelli theorem

Concrete increment laws with positive and zero critical fitness, and the infinite-mean branch,
specializing `tendsto_empiricalFitness_uniform`.
-/

namespace DomainsTest.Biology.Ecology.FitnessThresholdGlivenkoCantelli

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
open WantedExt.Biology.FitnessThresholdGlivenkoCantelliWanted

/-- Increment law: one death or two births, each with probability `1/2`. -/
noncomputable def lawHalf : Measure ℤ :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac (-1) + (2⁻¹ : ℝ≥0∞) • Measure.dirac 2

instance : IsProbabilityMeasure lawHalf :=
  ⟨by simp [lawHalf, ENNReal.inv_two_add_inv_two]⟩

lemma posMean_lawHalf : posMean lawHalf = 1 := by
  simp only [posMean, lawHalf, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac]
  norm_num [ENNReal.inv_mul_cancel]

lemma negMean_lawHalf : negMean lawHalf = 2⁻¹ := by
  simp only [negMean, lawHalf, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac]
  norm_num

lemma moment_lawHalf : negMean lawHalf < posMean lawHalf := by
  rw [posMean_lawHalf, negMean_lawHalf]
  exact ENNReal.inv_lt_one.2 (by norm_num)

lemma criticalFitness_lawHalf : criticalFitness lawHalf = 1 / 2 := by
  rw [criticalFitness, posMean_lawHalf, negMean_lawHalf, div_one, ENNReal.toReal_inv]
  norm_num

lemma limitCDF_lawHalf (f : unitInterval) :
    limitCDF lawHalf f = 2 * max ((f : ℝ) - 1 / 2) 0 := by
  rw [limitCDF, criticalFitness_lawHalf, min_eq_left f.2.2]
  ring

/-- With one death or two births per step, the surviving fitnesses become uniform on
`[1/2, 1]`: the empirical distribution converges uniformly to `2 (f - 1/2)₊`. -/
theorem glivenkoCantelli_lawHalf {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (I : ℕ → Ω → ℤ) (U : ℕ → ℕ → Ω → unitInterval)
    (hI : ∀ n, HasLaw (I n) lawHalf P) (hU : ∀ j i, HasLaw (U j i) volume P)
    (hind : iIndepFun (β := fun _ : ℕ ⊕ (ℕ × ℕ) => ℤ ⊕ unitInterval)
      (fun k => match k with
      | .inl n => fun ω => Sum.inl (I n ω)
      | .inr (j, i) => fun ω => Sum.inr (U j i ω)) P) :
    ∀ᵐ ω ∂P, Tendsto
      (fun n => ⨆ f : unitInterval, |empiricalCDF I U n f ω - 2 * max ((f : ℝ) - 1 / 2) 0|)
      atTop (𝓝 0) := by
  simpa only [limitCDF_lawHalf] using
    tendsto_empiricalFitness_uniform P lawHalf I U hI hU hind moment_lawHalf

/-- Pure-birth law: exactly one newborn per step. -/
noncomputable def lawBirth : Measure ℤ := Measure.dirac 1

instance : IsProbabilityMeasure lawBirth := by
  unfold lawBirth
  infer_instance

lemma posMean_lawBirth : posMean lawBirth = 1 := by
  simp [posMean, lawBirth]

lemma negMean_lawBirth : negMean lawBirth = 0 := by
  simp [negMean, lawBirth]

lemma limitCDF_lawBirth (f : unitInterval) : limitCDF lawBirth f = f := by
  have hc : criticalFitness lawBirth = 0 := by
    simp [criticalFitness, posMean_lawBirth, negMean_lawBirth]
  rw [limitCDF, hc, min_eq_left f.2.2, sub_zero, sub_zero, div_one, max_eq_left f.2.1]

/-- Without deaths the threshold is `f_c = 0`: the empirical fitness distribution converges
uniformly to the uniform distribution function on `[0, 1]`. -/
theorem glivenkoCantelli_lawBirth {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (I : ℕ → Ω → ℤ) (U : ℕ → ℕ → Ω → unitInterval)
    (hI : ∀ n, HasLaw (I n) lawBirth P) (hU : ∀ j i, HasLaw (U j i) volume P)
    (hind : iIndepFun (β := fun _ : ℕ ⊕ (ℕ × ℕ) => ℤ ⊕ unitInterval)
      (fun k => match k with
      | .inl n => fun ω => Sum.inl (I n ω)
      | .inr (j, i) => fun ω => Sum.inr (U j i ω)) P) :
    ∀ᵐ ω ∂P, Tendsto (fun n => ⨆ f : unitInterval, |empiricalCDF I U n f ω - f|)
      atTop (𝓝 0) := by
  have hmoment : negMean lawBirth < posMean lawBirth := by
    rw [posMean_lawBirth, negMean_lawBirth]
    exact zero_lt_one
  simpa only [limitCDF_lawBirth] using
    tendsto_empiricalFitness_uniform P lawBirth I U hI hU hind hmoment

/-- Infinite-mean branch: when `E I₊ = ∞` and `E I₋ < ∞`, the hypothesis holds, the threshold
is `0`, and the empirical fitness distribution converges uniformly to the identity. -/
theorem glivenkoCantelli_infinite_mean {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (μ : Measure ℤ) [IsProbabilityMeasure μ]
    (I : ℕ → Ω → ℤ) (U : ℕ → ℕ → Ω → unitInterval)
    (hI : ∀ n, HasLaw (I n) μ P) (hU : ∀ j i, HasLaw (U j i) volume P)
    (hind : iIndepFun (β := fun _ : ℕ ⊕ (ℕ × ℕ) => ℤ ⊕ unitInterval)
      (fun k => match k with
      | .inl n => fun ω => Sum.inl (I n ω)
      | .inr (j, i) => fun ω => Sum.inr (U j i ω)) P)
    (hpos : posMean μ = ⊤) (hneg : negMean μ ≠ ⊤) :
    ∀ᵐ ω ∂P, Tendsto (fun n => ⨆ f : unitInterval, |empiricalCDF I U n f ω - f|)
      atTop (𝓝 0) := by
  have hmoment : negMean μ < posMean μ := by
    rw [hpos]
    exact hneg.lt_top
  have hlim : ∀ f : unitInterval, limitCDF μ f = f := by
    intro f
    have hc : criticalFitness μ = 0 := by
      rw [criticalFitness, hpos, ENNReal.div_top, ENNReal.toReal_zero]
    rw [limitCDF, hc, min_eq_left f.2.2, sub_zero, sub_zero, div_one, max_eq_left f.2.1]
  simpa only [hlim] using tendsto_empiricalFitness_uniform P μ I U hI hU hind hmoment

end DomainsTest.Biology.Ecology.FitnessThresholdGlivenkoCantelli
