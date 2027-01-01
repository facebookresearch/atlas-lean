/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Neuroscience.HomogenizedField.FourierModes
import DomainsTest.Biology.Neuroscience.HomogenizedField.TwoScale

/-! # Tests of the Fourier-mode stability matrices of the homogenized field -/

open Domains.Biology.Neuroscience.HomogenizedField MeasureTheory Set
open scoped BoundedContinuousFunction Matrix

noncomputable section

namespace HomogenizedFieldModesTest

open HomogenizedFieldTest

-- Copy of the private `boxDensity` of
-- `library/tests/DomainsTest/Biology/Neuroscience/HomogenizedField/TwoScale.lean`.
/-- Uniform density on `[-1/2, 1/2]` dilated by a positive footprint. -/
private def box (scale : C(UnitAddCircle, ℝ)) (h : ∀ y, 0 < scale y) : Projection where
  shape := (Icc (-(1 / 2)) (1 / 2)).indicator (fun _ => 1)
  measurable := measurable_const.indicator measurableSet_Icc
  nonneg _ := indicator_nonneg (fun _ _ => zero_le_one) _
  integrable := (integrable_indicator_iff measurableSet_Icc).2 (by simp)
  mass := by rw [integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc]; norm_num
  scale := scale
  pos := h

private theorem box_shape_neg (scale : C(UnitAddCircle, ℝ)) (h : ∀ y, 0 < scale y) (x : ℝ) :
    (box scale h).shape (-x) = (box scale h).shape x := by
  simp only [box, indicator, mem_Icc]
  congr 1
  apply propext
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

-- Same projection as `flat` of
-- `library/tests/DomainsTest/Biology/Neuroscience/HomogenizedField/TwoScale.lean`.
/-- Unit-width box with the constant footprint `σ ≡ 1`. -/
private def flatBox : Projection := box (ContinuousMap.const _ 1) fun _ => zero_lt_one

-- Same projection as `varying` of
-- `library/tests/DomainsTest/Biology/Neuroscience/HomogenizedField/TwoScale.lean`.
/-- Box with the even footprint `σ(y) = 2 + cos 2πy`. -/
private def wavyBox : Projection := box
  ⟨fun y => 2 + (AddCircle.toCircle y : ℂ).re, continuous_const.add
    (Complex.continuous_re.comp (continuous_subtype_val.comp AddCircle.continuous_toCircle))⟩
  fun y => by
    have h := (abs_le.mp (Complex.abs_re_le_norm (AddCircle.toCircle y))).1
    simp only [Circle.norm_coe] at h
    change 0 < 2 + (AddCircle.toCircle y : ℂ).re
    linarith

private theorem flatBox_symmetric : flatBox.IsSymmetric :=
  ⟨box_shape_neg _ _, fun _ => rfl⟩

private theorem wavyBox_symmetric : wavyBox.IsSymmetric := by
  refine ⟨box_shape_neg _ _, fun y => ?_⟩
  change 2 + (AddCircle.toCircle (-y) : ℂ).re = 2 + (AddCircle.toCircle y : ℂ).re
  rw [AddCircle.toCircle_neg, Circle.coe_inv_eq_conj, Complex.conj_re]

/-- The constant footprint has microscopic coefficient `0` for every mode `n ≠ 0`. -/
example {n : ℤ} (hn : n ≠ 0) (κ : ℝ) : flatBox.mode n κ = 0 :=
  flatBox.mode_eq_zero_of_scale_eq (s := 1) (fun _ => rfl) hn κ

/-- The even footprint gives real coefficients, even in the mode and in the wave number. -/
example (n : ℤ) (κ : ℝ) : (wavyBox.mode n κ).im = 0 ∧ wavyBox.mode (-n) κ = wavyBox.mode n κ ∧
    wavyBox.mode n (-κ) = wavyBox.mode n κ :=
  ⟨wavyBox.im_mode wavyBox_symmetric n κ, wavyBox.mode_neg wavyBox_symmetric n κ,
    wavyBox.mode_neg_wave wavyBox_symmetric.shape_neg n κ⟩

/-- At zero wave number the coefficients are `1` for `n = 0` and `0` for `n = 3`. -/
example : wavyBox.mode 0 0 = 1 ∧ wavyBox.mode 3 0 = 0 := by
  simp [wavyBox.mode_wave_zero]

/-- Circuit with the flat box on the diagonal, the wavy box off it, constant rates, `τ = 2`. -/
private def net : Circuit where
  kernel q p := if q = p then flatBox else wavyBox
  firing _ := constantLaw (1 / 2) (by constructor <;> norm_num)
  tau := 2
  tau_pos := by norm_num

private theorem net_symmetric (q p : Bool) : (net.kernel q p).IsSymmetric := by
  by_cases h : q = p
  · simpa [net, h] using flatBox_symmetric
  · simpa [net, h] using wavyBox_symmetric

/-- At zero wave number every mode matrix `Aₙ(0)` of `net` with `n ≠ 0` is `diag(-1, -1/2)`. -/
example (P' : Bool → ℝ) {n : ℤ} (hn : n ≠ 0) :
    net.modeMatrix P' n 0 = !![-1, 0; 0, -(1 / 2 : ℂ)] := by
  rw [net.modeMatrix_wave_zero P' hn]
  norm_num [net]

/-- The linearization of `net` with the supplied trial slopes `P'ₑ = 3`, `P'ᵢ = 0`, which are not
the derivatives of its constant firing laws (those vanish), is not linearly stable. -/
example : ¬ net.IsLinearlyStable fun q => if q then 0 else 3 := by
  refine net.not_isLinearlyStable_of_not_mem_quadrant net_symmetric _ (n := 0) (κ := 0) ?_
  rw [net.modeMatrixRe_eq]
  norm_num [Projection.mode_wave_zero, Matrix.trace_fin_two, net]

/-- The real mode matrices of `net` enter the stable quadrant beyond some wave number. -/
example (P' : Bool → ℝ) : ∃ K, ∀ n κ, K ≤ |κ| →
    (net.modeMatrixRe P' n κ).trace < 0 ∧ 0 < (net.modeMatrixRe P' n κ).det :=
  net.exists_forall_mem_quadrant P'

/-- With constant firing rates the field of `net` has derivative `V ↦ -(rₚ Vₚ)` at every constant
state: the linearization with zero slopes. -/
example (a : Bool) (v₀ : ℝ) :
    HasFDerivAt (net.field a) (net.linearization a fun _ => 0)
      fun _ => BoundedContinuousFunction.const Site v₀ :=
  net.hasFDerivAt_field a fun _ => hasDerivAt_const _ _

/-- With constant firing rates the space-clamped field of `net` has as Jacobian the real matrix
`A₀(0)` for zero slopes. -/
example (v₀ : ℝ) :
    HasFDerivAt net.clampedField
      (Matrix.toLin' ((net.modeMatrix (fun _ => 0) 0 0).map Complex.re)).toContinuousLinearMap
      fun _ => v₀ :=
  net.hasFDerivAt_clampedField fun _ => hasDerivAt_const _ _

/-- The linearization of `net` maps the plane wave with amplitude `v` to the plane wave with
amplitude `Aₙ(κ) v`. -/
example (P' : Bool → ℝ) (κ : ℝ) (n : ℤ) (v : Fin 2 → ℂ) :
    net.linearization false P' (fun p => v (finTwoEquiv.symm p) • planeWave κ n) =
      fun p => (net.modeMatrix P' n κ *ᵥ v) (finTwoEquiv.symm p) • planeWave κ n :=
  net.linearization_planeWave_modeMatrix P' κ n v

/-- The zeroth mode matrix of `net` is the stability matrix of its averaged kernels. -/
example (P' : Bool → ℝ) (κ : ℝ) : net.modeMatrix P' 0 κ = net.averagedMatrix P' κ :=
  net.modeMatrix_zero P' κ

/-- Footprints uniformly close to the constant `σ ≡ 1` give coefficients uniformly close to those
of the flat box. -/
example : ∃ δ > 0, ∀ k : Projection, k.shape = flatBox.shape →
    (∀ y, |k.scale y - flatBox.scale y| ≤ δ) → ∀ n κ, ‖k.mode n κ - flatBox.mode n κ‖ ≤ 1 / 10 :=
  flatBox.exists_forall_norm_mode_sub_le (by norm_num)

end HomogenizedFieldModesTest
