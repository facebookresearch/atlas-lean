/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Statistics.GearyCharacterization
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Tactic

/-! # Gaussian and two-point samples in the mean–variance characterization -/

noncomputable section
open MeasureTheory ProbabilityTheory ProbabilityTheory.Geary Finset Set
open scoped NNReal ENNReal
namespace MathlibExtTest.Probability.GearyCharacterization

private abbrev fair := bernoulliMeasure (1 : ℝ) (-1) ⟨1 / 2, by constructor <;> norm_num⟩
private lemma fair_sq : MemLp id 2 fair := by
  unfold fair; rw [bernoulliMeasure_def]
  apply MemLp.add_measure <;> apply MemLp.smul_measure (c := (↑(_ : ℝ≥0) : ℝ≥0∞))
    (memLp_dirac (by finiteness)) (by finiteness)

private lemma notGaussian (a : ℝ) (v : ℝ≥0) : fair ≠ gaussianReal a v := by
  intro he
  have hmass : fair.real {1} = 1 / 2 := by norm_num [fair, bernoulliMeasure_real_apply]
  rw [he] at hmass
  by_cases hv : v = 0
  · subst v; rw [gaussianReal_zero_var] at hmass
    by_cases h : a = 1 <;> simp [measureReal_def, h] at hmass
  · have := nullSingletonClass_gaussianReal (μ := a) hv
    simp [measureReal_def] at hmass

-- For every fixed sample size at least two, squared spread and mean of fair signs are dependent.
example {n : ℕ} (hn : 2 ≤ n) :
    ¬ IndepFun (fun x : Fin n → ℝ ↦ (∑ i, x i) / n)
      (fun x ↦ ∑ i, (x i - (∑ j, x j) / n) ^ 2) (Measure.pi fun _ : Fin n ↦ fair) := by
  rw [indepFun_mean_sumSqDev_iff_gaussianReal hn fair fair_sq]
  exact notGaussian _ _

-- No positive-variance restriction: the theorem also works at the point mass of any real a.
example {n : ℕ} (hn : 2 ≤ n) (a : ℝ) :
    IndepFun (fun x : Fin n → ℝ ↦ (∑ i, x i) / n)
      (fun x ↦ ∑ i, (x i - (∑ j, x j) / n) ^ 2) (Measure.pi fun _ : Fin n ↦ Measure.dirac a) := by
  apply (indepFun_mean_sumSqDev_iff_gaussianReal hn _ (memLp_dirac (by finiteness))).2
  simp [variance_eq_sub (memLp_dirac (by finiteness) : MemLp id 2 (Measure.dirac a))]

-- With just one observation the dispersion vanishes, so even the non-Gaussian signs pass.
example : IndepFun (fun x : Fin 1 → ℝ ↦ (∑ i, x i) / 1)
    (fun x ↦ ∑ i, (x i - (∑ j, x j) / 1) ^ 2) (Measure.pi fun _ : Fin 1 ↦ fair) := by
  simp only [Fin.sum_univ_one, div_one, sub_self, zero_pow (by decide : 2 ≠ 0)]
  exact indepFun_const_right _ _

-- Even the weaker constant-regression test fails for a fair sign law with three observations.
example (v : ℝ≥0) :
    let P := Measure.pi (fun _ : Fin 3 ↦ fair)
    let T := fun x : Fin 3 → ℝ ↦ ∑ i, x i
    let Q := fun x : Fin 3 → ℝ ↦ ∑ i, (x i - T x / 3) ^ 2
    ¬ P[Q | MeasurableSpace.comap T inferInstance] =ᵐ[P] fun _ ↦ 2 * (v : ℝ) := by
  dsimp only
  intro h
  apply notGaussian _ v
  exact gaussianReal_of_condExp_sumSqDev (n := 3) (by decide) fair fair_sq v (by simpa using h)

end MathlibExtTest.Probability.GearyCharacterization
