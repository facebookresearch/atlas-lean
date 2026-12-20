/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Process.BrownianAreaLaw
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic

/-! # Checks for the position–velocity law of integrated Brownian motion -/

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal ProbabilityTheory

namespace MathlibExtTest.Probability.BrownianAreaLaw

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

-- At time zero the area is zero on every path, and the Brownian velocity is zero almost surely.
example (h : IsBrownianReal B P) : (∀ ω, brownianArea B 0 ω = 0) ∧
    HasLaw (fun ω ↦ brownianArea B 0 ω - (0 : ℝ) * B 0 ω) (Measure.dirac 0) P := by
  refine ⟨fun ω ↦ by simp [brownianArea], ?_⟩
  simpa using (h.integrated_area_law 0).2.1

-- The raw area is correlated with the endpoint. Only after subtracting the endpoint term
-- is the covariance zero. Both variances differ from the endpoint variance.
example (h : IsBrownianReal B P) :
    variance (brownianArea B 2) P = 8 / 3 ∧
      variance (fun ω ↦ brownianArea B 2 ω - B 2 ω) P = 2 / 3 ∧
      cov[brownianArea B 2, B 2; P] = 2 := by
  have : IsProbabilityMeasure P := (h.hasLaw_eval 2).isProbabilityMeasure
  obtain ⟨hA, hD, hi⟩ := h.integrated_area_law 2
  have hvA := hA.variance_eq; have hvD := hD.variance_eq
  rw [variance_id_gaussianReal] at hvA hvD
  norm_num at hvA hvD hi
  refine ⟨hvA, hvD, ?_⟩
  have hEnd := h.hasLaw_eval 2
  have hm : MemLp (fun ω ↦ brownianArea B 2 ω - B 2 ω) 2 P := by
    simpa using hD.hasGaussianLaw.memLp_two
  have hz := hi.covariance_eq_zero hm hEnd.hasGaussianLaw.memLp_two
  rw [covariance_fun_sub_left hA.hasGaussianLaw.memLp_two hEnd.hasGaussianLaw.memLp_two
    hEnd.hasGaussianLaw.memLp_two, covariance_self hEnd.aemeasurable, hEnd.variance_eq,
    variance_id_gaussianReal] at hz
  norm_num at hz; linarith

-- At the mean state (7,3) after two units from (1,3), the two exponent terms vanish.
example (h : IsBrownianReal B P) :
    let d := fun z : ℝ × ℝ ↦ ENNReal.ofReal (√3 / (4 * π) *
      exp (-(3 / 4) * (z.1 - z.2 - 4) ^ 2 - (z.2 - 3) ^ 2 / 4))
    HasLaw (fun ω ↦ (7 + brownianArea B 2 ω, 3 + B 2 ω)) (volume.withDensity d) P ∧
      d (7, 3) = ENNReal.ofReal (√3 / (4 * π)) := by
  intro d
  have hl := h.kolmogorov_transition (T := 2) (by norm_num) 1 3
  constructor
  · convert hl using 1
    · funext ω; norm_num
    · congr 1; funext z; dsimp [d]; ring_nf
  · norm_num [d]

-- Over [1,3] the *adjusted* displacement is independent even of the whole past, not
-- just of the velocity at time one; the unadjusted area contains the predictable drift.
example (h : IsBrownianReal B P) :
    IndepFun (fun ω ↦ brownianArea B 3 ω - brownianArea B 1 ω - 2 * B 1 ω)
      (fun ω (r : Set.Iic (1 : ℝ≥0)) ↦ B r ω) P := by
  have hi := (h.area_innovation 1 2).1.comp measurable_fst measurable_id
  convert hi using 1 <;> norm_num [Function.comp_def]

end MathlibExtTest.Probability.BrownianAreaLaw
