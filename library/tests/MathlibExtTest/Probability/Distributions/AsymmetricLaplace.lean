/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.Distributions.AsymmetricLaplace
import MathlibExt.Probability.Distributions.Laplace
import Mathlib.Tactic

/-! # Unequal strict tails, symmetry, and the support of the geometric waiting law -/

open MeasureTheory ProbabilityTheory Real Set Filter
open MathlibExt.Economics.AsymmetricLaplaceWanted

namespace MathlibExtTest.Probability.Distributions.AsymmetricLaplace

private noncomputable abbrev model :=
  asymmetricLaplace_doublePareto_distributions.{0} (log 2) 2 (1 / 2) (by norm_num) (by norm_num)
private noncomputable abbrev dp : ProbabilityMeasure ℝ := model.1.val.2

-- The upper exponent is two, the lower exponent is one half, and the junction is two.
example : (dp : Measure ℝ).real (Ioi 2) = 1 / 5 ∧
    (dp : Measure ℝ).real (Iio 2) = 4 / 5 ∧
    (dp : Measure ℝ).real (Ioi 4) = 1 / 20 ∧
    (dp : Measure ℝ).real (Iio (1 / 2)) = 2 / 5 := by
  obtain ⟨_, _, spec⟩ := model.1.property
  obtain ⟨upper, lower⟩ := (spec ℝ dp id).2 HasLaw.id
  have j : exp (log 2) = 2 := exp_log (by norm_num)
  have u := upper 2 (by rw [j])
  have v := lower 2 (by norm_num) (by rw [j])
  have w := upper 4 (by rw [j]; norm_num)
  have z := lower (1 / 2) (by norm_num) (by rw [j]; norm_num)
  rw [j] at u v w z
  norm_num [id_eq, ← sqrt_eq_rpow] at u v w z
  exact ⟨u, v, w, z⟩

-- A negative exponential still has the prescribed logarithm in Lean. It must not be
-- mistaken for a double Pareto variable: positivity is a separate part of the biconditional.
example : let μ : Measure ℝ := model.1.val.1
    HasLaw (fun x : ℝ => log (-exp x)) μ μ ∧ ¬HasLaw (fun x : ℝ => -exp x) dp μ := by
  let μ : ProbabilityMeasure ℝ := model.1.val.1
  have L : HasLaw (fun x : ℝ => log (-exp x)) (μ : Measure ℝ) μ := by
    simpa only [log_neg_eq_log, log_exp] using (show HasLaw (fun x : ℝ => x) (μ : Measure ℝ) μ from HasLaw.id)
  refine ⟨L, fun h => ?_⟩
  have pos := ((model.1.property.2.2 ℝ μ (fun x : ℝ => -exp x)).1.mp h).1
  have imp : ∀ᵐ _ : ℝ ∂(μ : Measure ℝ), False :=
    pos.mono fun x hx => (not_lt.mpr (neg_nonpos.mpr (exp_pos x).le)) hx
  exact imp.exists.elim (fun _ h => h)

-- At equal unit rates the first law is the existing symmetric Laplace law, not just a
-- density normalized with the same constant.
example (m : ℝ) :
    let model := asymmetricLaplace_doublePareto_distributions.{0} m 1 1 zero_lt_one zero_lt_one
    (model.1.val.1 : Measure ℝ) = laplaceMeasure m 1 := by
  dsimp only
  rw [(asymmetricLaplace_doublePareto_distributions.{0} m 1 1 zero_lt_one zero_lt_one).1.property.1]
  unfold laplaceMeasure
  congr 1; funext x; congr 1
  by_cases hx : m ≤ x
  · simp [laplaceDensity, laplacePDFReal, hx, abs_of_nonneg (sub_nonneg.mpr hx)]; ring
  · simp [laplaceDensity, laplacePDFReal, hx, abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge hx))]
    ring

-- Zero success probability has no finite waiting time. The total library definition
-- instead shifts Mathlib's `dirac 0` convention to `dirac 1`.
example : positiveGeometricMeasure 0 = Measure.dirac 1 := by
  simp [positiveGeometricMeasure, geometricMeasure, Measure.map_dirac' Measurable.of_discrete]

private noncomputable def quarter : unitInterval := ⟨1 / 4, by constructor <;> norm_num⟩

example : let law := (model.2 quarter (by norm_num [quarter]) (by norm_num [quarter])).val
    (law : Measure ℕ).real {0} = 0 ∧ (law : Measure ℕ).real {1} = 1 / 4 ∧
    (law : Measure ℕ).real {3} = 9 / 64 ∧ (∫ n : ℕ, (n : ℝ) ∂(law : Measure ℕ)) = 4 := by
  obtain ⟨_, zero, mass, _, mean⟩ :=
    (model.2 quarter (by norm_num [quarter]) (by norm_num [quarter])).property
  have one := mass 1 (by decide)
  have three := mass 3 (by decide)
  norm_num [quarter] at zero one three mean ⊢
  exact ⟨zero, one, three, mean⟩

end MathlibExtTest.Probability.Distributions.AsymmetricLaplace
