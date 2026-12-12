/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.PointProcess.Likelihood
import Mathlib.Tactic

/-!
# Poisson likelihoods with repeated and forbidden points

Equal total intensities do not make the likelihood constant: the point locations still matter.
Completely disjoint intensity supports do not give disjoint process laws either.
-/

noncomputable section

namespace MathlibExtTest.PoissonPointLikelihood

open MeasureTheory MathlibExt.Probability.PoissonPointProcess Set Real
open scoped ENNReal NNReal

private abbrev blue : Measure Bool := Measure.dirac false
private abbrev red : Measure Bool := Measure.dirac true
private abbrev base := blue + red
private abbrev target := (2 : ℝ≥0) • blue
private def f (x : Bool) : ℝ≥0 := if x then 0 else 2

private lemma tilt : base.withDensity (fun x ↦ (f x : ℝ≥0∞)) = target := by
  rw [withDensity_add_measure, dirac_withDensity' (measurable_of_countable _) _,
    dirac_withDensity' (measurable_of_countable _) _]; simp [f]; rfl
private lemma equal_mass : base.real univ = target.real univ := by
  rw [measureReal_def, measureReal_def]; norm_num [add_apply, smul_apply, smul_eq_mul]

-- Three observations: the empty pattern, two blue points, and one point of each color.
example : likelihood base target f (countingMeasure (fun i : Fin 0 ↦ Fin.elim0 i)) = 1 ∧
    likelihood base target f (countingMeasure ![false, false]) = 4 ∧
    likelihood base target f (countingMeasure ![false, true]) = 0 := by
  simp only [likelihood_counting base target (measurable_of_countable f), equal_mass, sub_self,
    exp_zero, ENNReal.ofReal_one, one_mul]; norm_num [Fin.prod_univ_succ, f]

example : (poissonPointProcess base).withDensity (likelihood base target f) =
      poissonPointProcess target ∧
    ¬ poissonPointProcess base ≪ poissonPointProcess target := by
  refine ⟨withDensity_likelihood _ _ (measurable_of_countable f) tilt, ?_⟩
  rw [absolutelyContinuous_process_iff]; intro h
  have z : target {true} = 0 := by simp
  have e := h z; norm_num [add_apply] at e

-- A target with two units on the reference site and three on a new site has singular
-- probability 1-exp(-3). Even on this discrete space its regular part is nonzero.
example :
    let σ : Measure Bool := (3 : ℝ≥0) • red
    let P := poissonPointProcess (target + σ)
    let Q := poissonPointProcess blue
    Q.withDensity (P.rnDeriv Q) = ENNReal.ofReal (exp (-3)) • poissonPointProcess target ∧
      (P.singularPart Q).real univ = 1 - exp (-3) := by
  let σ : Measure Bool := (3 : ℝ≥0) • red
  have ac : target ≪ blue := by intro s hs; simp [hs]
  have sing : σ ⟂ₘ blue := ⟨{false}, measurableSet_singleton _, by simp [σ], by simp⟩
  have m : σ.real univ = 3 := by norm_num [σ, measureReal_def, smul_apply, smul_eq_mul]
  simpa only [m] using process_decomposition blue target σ ac sing

example : ¬ poissonPointProcess red ≪ poissonPointProcess blue ∧
    ¬ poissonPointProcess red ⟂ₘ poissonPointProcess blue := by
  refine ⟨?_, (singular_probability blue red).2⟩
  rw [absolutelyContinuous_process_iff]; intro ac
  have z : blue {true} = 0 := by simp
  simpa using ac z

-- A red point has zero target density. The real-log integral alone would miss it,
-- since Lean defines log 0 = 0. The separate zero-set test gives the correct likelihood.
example : (∫ x, log (f x) ∂red) = 0 ∧ likelihood base target f red = 0 := by
  constructor
  · rw [integral_dirac]; simp [f]
  · have sample : countingMeasure (![true] : Fin 1 → Bool) = red := by
      simp [countingMeasure, red]
    rw [← sample, likelihood_counting base target (measurable_of_countable f)]
    simp [f]

end MathlibExtTest.PoissonPointLikelihood
