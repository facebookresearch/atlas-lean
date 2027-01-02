/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.MeasureTheory.NoIntegrableConvolutionIdentity

/-!
# Tests for `MathlibExt.MeasureTheory.NoIntegrableConvolutionIdentity`

The theorem on the line and in the plane, and the reason for the hypothesis `1 ≤ n`: on `ℝ⁰`, a
single point of measure `1`, the class of the constant `1` is a unit for convolution.
-/

public section

open MeasureTheory MathlibExt.MeasureTheory
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)

namespace MathlibExtTest.MeasureTheory.NoIntegrableConvolutionIdentity

-- On the line `ℝ¹`, no integrable class is a unit for convolution.
example : ¬ ∃ φ : Lp ℝ 1 (volume : Measure (E 1)),
    ∀ f : Lp ℝ 1 (volume : Measure (E 1)), (fun x => ∫ y, φ (x - y) * f y) =ᵐ[volume] f :=
  not_exists_integrable_convolution_identity 1 le_rfl

-- In the plane `ℝ²`, every integrable class fails the identity for some integrable class `f`.
example (φ : Lp ℝ 1 (volume : Measure (E 2))) :
    ∃ f : Lp ℝ 1 (volume : Measure (E 2)), ¬ (fun x => ∫ y, φ (x - y) * f y) =ᵐ[volume] f := by
  by_contra h
  push Not at h
  exact not_exists_integrable_convolution_identity 2 (by norm_num) ⟨φ, h⟩

-- The zero-dimensional space `ℝ⁰` is a single point of volume `1`.
private theorem volume_univ_zero : (volume : Measure (E 0)) Set.univ = 1 := by
  have he := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 0)
  rw [← Set.preimage_univ (f := (MeasurableEquiv.toLp 2 (Fin 0 → ℝ)).symm),
    he.measure_preimage MeasurableSet.univ.nullMeasurableSet, volume_pi, Measure.pi_univ]
  simp

-- On `ℝ⁰` the class of the constant `1` is a unit for convolution, so the theorem needs `1 ≤ n`.
example : ∃ φ : Lp ℝ 1 (volume : Measure (E 0)),
    ∀ f : Lp ℝ 1 (volume : Measure (E 0)), (fun x => ∫ y, φ (x - y) * f y) =ᵐ[volume] f := by
  have : IsProbabilityMeasure (volume : Measure (E 0)) := ⟨volume_univ_zero⟩
  refine ⟨Lp.const 1 volume (1 : ℝ), fun f => ?_⟩
  have h1 : (Lp.const 1 volume (1 : ℝ) : E 0 → ℝ) =ᵐ[volume] fun _ => 1 :=
    Lp.coeFn_const 1 volume 1
  -- On `ℝ⁰`, equality almost everywhere is equality at the only point.
  have hpt : ∀ g h : E 0 → ℝ, g =ᵐ[volume] h → g 0 = h 0 := by
    intro g h hgh
    have hnull : volume {x : E 0 | g x ≠ h x} = 0 := hgh
    by_contra hne
    have hsub : ({0} : Set (E 0)) ⊆ {x | g x ≠ h x} := by
      intro x hx
      rw [Set.mem_singleton_iff.mp hx]
      exact hne
    have := measure_mono_null hsub hnull
    rw [show ({0} : Set (E 0)) = Set.univ from Set.eq_univ_of_forall fun x => Subsingleton.elim x 0,
      volume_univ_zero] at this
    exact one_ne_zero this
  refine Filter.Eventually.of_forall fun x => ?_
  show ∫ y, _ = _
  rw [integral_unique, Subsingleton.elim x default]
  have key : ∀ a : E 0, (Lp.const 1 volume (1 : ℝ) : E 0 → ℝ) a = 1 := fun a => by
    rw [Subsingleton.elim a 0]
    exact hpt _ _ h1
  have key2 : ∀ a b : E 0, (f : E 0 → ℝ) a = f b := fun a b => by rw [Subsingleton.elim a b]
  simp only [measureReal_def, volume_univ_zero, ENNReal.toReal_one, one_smul, key, one_mul]
  exact key2 _ _

end MathlibExtTest.MeasureTheory.NoIntegrableConvolutionIdentity
