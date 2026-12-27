/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Distributions.HerschelMaxwell
import Mathlib.Tactic

/-! # Spherical and nonspherical product laws -/

noncomputable section
open MeasureTheory ProbabilityTheory ProbabilityTheory.HerschelMaxwell Set
open scoped NNReal ENNReal RealInnerProductSpace
namespace MathlibExtTest.Probability.HerschelMaxwell

private abbrev Space := EuclideanSpace ℝ (Fin 3)
private abbrev half : ℝ≥0 := 1 / 2
private abbrev mixture : Measure Space := half • Measure.dirac 0 + half • stdGaussian Space

private instance : IsProbabilityMeasure mixture where
  measure_univ := by
    change (half • Measure.dirac (0 : Space) + half • stdGaussian Space) univ = 1
    simp only [add_apply, smul_apply, measure_univ]
    change (half : ℝ≥0∞) * 1 + half * 1 = 1
    simp only [mul_one]; exact_mod_cast (show half + half = 1 by apply NNReal.eq; norm_num [half])

private lemma spherical (g : Space ≃ₗᵢ[ℝ] Space) : mixture.map g = mixture := by
  unfold mixture; rw [Measure.map_add _ _ g.continuous.measurable,
    Measure.map_smul _ g.continuous.measurable.aemeasurable,
    Measure.map_smul _ g.continuous.measurable.aemeasurable, Measure.map_dirac,
    g.map_zero, stdGaussian_map]

private lemma noMass : stdGaussian Space {0} = 0 := by
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  rw [← map_pi_eq_stdGaussian, Measure.map_apply (f := WithLp.toLp 2) (by fun_prop)
    (measurableSet_singleton _)]
  have hz : (WithLp.toLp 2) ⁻¹' ({0} : Set Space) = {(0 : Fin 3 → ℝ)} := by ext; simp
  rw [hz, Measure.pi_singleton]; simp

-- A shared random scale (zero or one with equal probability) preserves spherical symmetry,
-- but the atom at zero has mass 1/2, impossible for a single scaled standard Gaussian.
example : ¬ IndepFun (fun x : Space ↦ ⟪x, EuclideanSpace.single 0 (1 : ℝ)⟫)
    (fun x : Space ↦ ⟪x, EuclideanSpace.single 1 (1 : ℝ)⟫) mixture := by
  rw [indepFun_projections_iff_scaled_stdGaussian mixture spherical _ _
    (by unfold EuclideanSpace.single; rw [PiLp.norm_single]; norm_num)
    (by unfold EuclideanSpace.single; rw [PiLp.norm_single]; norm_num)
    (by rw [EuclideanSpace.inner_single_right]; norm_num [EuclideanSpace.single, PiLp.single_apply])]
  rintro ⟨v, hv⟩
  have h := congrArg (fun μ : Measure Space ↦ μ.real {0}) hv
  have hm : mixture.real {0} = 1 / 2 := by
    simp [mixture, measureReal_def, add_apply, smul_apply, noMass, half]
  change mixture.real {0} = _ at h; rw [hm, measureReal_def,
    Measure.map_apply (by fun_prop) (measurableSet_singleton _)] at h
  by_cases hzero : v = 0
  · subst v; norm_num at h
  · have hne : Real.sqrt (v : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast (pos_iff_ne_zero.2 hzero))).ne'
    have eq : (fun x : Space ↦ Real.sqrt (v : ℝ) • x) ⁻¹' {0} = {0} := by ext; simp [hne]
    rw [eq, noMass] at h; norm_num at h

-- A common zero variance is allowed in any dimension at least two.
example : let M := (Measure.pi (fun _ : Fin 3 ↦ Measure.dirac (0 : ℝ))).map (WithLp.toLp 2)
    ∀ g : Space ≃ₗᵢ[ℝ] Space, M.map g = M :=
  (invariant_product_iff_common_gaussian _).2 ⟨0, fun _ ↦ (gaussianReal_zero_var _).symm⟩

-- Independent centred Gaussian coordinates do not suffice when their variances differ.
example : let ν := fun i : Fin 2 ↦ gaussianReal 0 (if i = 0 then 1 else 4)
    let M := (Measure.pi ν).map (WithLp.toLp 2)
    ¬ ∀ g : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2), M.map g = M := by
  intro ν M h
  obtain ⟨v,hv⟩ := (invariant_product_iff_common_gaussian ν).1 h
  have he := (hv 0).trans (hv 1).symm
  have H := congrArg (fun μ : Measure ℝ ↦ Var[id; μ]) he
  norm_num [ν, variance_id_gaussianReal] at H

end MathlibExtTest.Probability.HerschelMaxwell
