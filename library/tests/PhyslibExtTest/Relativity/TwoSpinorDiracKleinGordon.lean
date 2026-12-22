/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.Relativity.TwoSpinorDiracKleinGordon
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Notation
import Physlib.Relativity.Fermions.Weyl.Metric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for the two-spinor form of the Dirac equation

A rest-frame plane wave satisfying the Dirac equations, on which
`WantedExt.Physics.two_spinor_dirac_klein_gordon` gives the Klein–Gordon equation for each
component and the mass-form corollary.
-/

@[expose] public section

namespace PhyslibExtTest.Relativity.TwoSpinorDiracKleinGordon

open _root_.WantedExt.Physics

/-- The rest-frame frequency factor `-i√2μ` of the test plane wave. -/
noncomputable def freq (μ : ℝ) : ℂ := -Complex.I * (((Real.sqrt 2 * μ : ℝ)) : ℂ)

/-- The rest-frame plane wave `exp (-i√2μ t)`, depending only on the time coordinate. -/
noncomputable def planeWave (μ : ℝ) : (Fin 4 → ℝ) → ℂ :=
  fun x => Complex.exp (freq μ * ((x 0 : ℝ) : ℂ))

/-- The unprimed test spinor: both components are the rest-frame plane wave. -/
noncomputable def alphaWave (μ : ℝ) : Fin 2 → (Fin 4 → ℝ) → ℂ :=
  fun _ => planeWave μ

/-- The primed test spinor: both components are `-i` times the rest-frame plane wave. -/
noncomputable def betaWave (μ : ℝ) : Fin 2 → (Fin 4 → ℝ) → ℂ :=
  fun _ x => -Complex.I * planeWave μ x

/-- The plane wave restricted to the time line is differentiable, with the expected
derivative. -/
theorem hasDerivAt_plane_line (μ : ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => Complex.exp (freq μ * (s : ℂ)))
      (Complex.exp (freq μ * (t : ℂ)) * freq μ) t := by
  have hline : HasDerivAt (fun s : ℝ => freq μ * (s : ℂ)) (freq μ * 1) t := by
    have h := Complex.ofRealCLM.hasDerivAt (x := t)
    simpa [Complex.ofRealCLM_apply] using h.const_mul (freq μ)
  have h := hline.cexp
  simpa using h

/-- The test plane wave is `C^2`. -/
theorem contDiff_planeWave (μ : ℝ) : ContDiff ℝ 2 (planeWave μ) := by
  have hproj : ContDiff ℝ 2 (fun x : Fin 4 → ℝ => (x 0 : ℝ)) :=
    ((ContinuousLinearMap.proj (0 : Fin 4)) : (Fin 4 → ℝ) →L[ℝ] ℝ).contDiff
  have hofR : ContDiff ℝ 2 (fun x : Fin 4 → ℝ => ((x 0 : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hproj
  have hinner : ContDiff ℝ 2 (fun x : Fin 4 → ℝ => freq μ * ((x 0 : ℝ) : ℂ)) :=
    contDiff_const.mul hofR
  have hexp : ContDiff ℝ 2 Complex.exp := Complex.contDiff_exp
  have h := hexp.comp hinner
  exact h

/-- The primed test spinor is `C^2`. -/
theorem contDiff_betaWave (μ : ℝ) (A' : Fin 2) : ContDiff ℝ 2 (betaWave μ A') := by
  have h : ContDiff ℝ 2 (fun x : Fin 4 → ℝ => -Complex.I * planeWave μ x) :=
    contDiff_const.mul (contDiff_planeWave μ)
  exact h

/-- Time derivative of the test plane wave. -/
theorem firstPartial_zero_planeWave (μ : ℝ) (x : Fin 4 → ℝ) :
    firstPartial 0 (planeWave μ) x = freq μ * planeWave μ x := by
  have hfun : (fun s => planeWave μ (Function.update x 0 s))
      = fun s : ℝ => Complex.exp (freq μ * (s : ℂ)) := by
    funext s
    simp only [planeWave]
    rw [Function.update_self]
  have hd := (hasDerivAt_plane_line μ (x 0)).deriv
  unfold firstPartial
  rw [hfun, hd]
  simp only [planeWave]
  ring

/-- Spatial derivatives of the test plane wave vanish. -/
theorem firstPartial_ne_planeWave (μ : ℝ) (a : Fin 4) (ha : a ≠ 0) (x : Fin 4 → ℝ) :
    firstPartial a (planeWave μ) x = 0 := by
  have h0 : (0 : Fin 4) ≠ a := Ne.symm ha
  have hfun : (fun s => planeWave μ (Function.update x a s))
      = fun _ : ℝ => Complex.exp (freq μ * ((x 0 : ℝ) : ℂ)) := by
    funext s
    simp only [planeWave]
    rw [Function.update_of_ne h0]
  unfold firstPartial
  rw [hfun]
  exact deriv_const _ _

/-- Time derivative of the primed test spinor. -/
theorem firstPartial_zero_betaWave (μ : ℝ) (A' : Fin 2) (x : Fin 4 → ℝ) :
    firstPartial 0 (betaWave μ A') x = -Complex.I * (freq μ * planeWave μ x) := by
  have hfun : (fun s => betaWave μ A' (Function.update x 0 s))
      = fun s : ℝ => -Complex.I * Complex.exp (freq μ * (s : ℂ)) := by
    funext s
    simp only [betaWave, planeWave]
    rw [Function.update_self]
  have h := (hasDerivAt_plane_line μ (x 0)).const_mul (-Complex.I)
  have hd := h.deriv
  unfold firstPartial
  rw [hfun, hd]
  simp only [planeWave]
  ring

/-- Spatial derivatives of the primed test spinor vanish. -/
theorem firstPartial_ne_betaWave (μ : ℝ) (A' : Fin 2) (a : Fin 4) (ha : a ≠ 0)
    (x : Fin 4 → ℝ) : firstPartial a (betaWave μ A') x = 0 := by
  have h0 : (0 : Fin 4) ≠ a := Ne.symm ha
  have hfun : (fun s => betaWave μ A' (Function.update x a s))
      = fun _ : ℝ => -Complex.I * Complex.exp (freq μ * ((x 0 : ℝ) : ℂ)) := by
    funext s
    simp only [betaWave, planeWave]
    rw [Function.update_of_ne h0]
  unfold firstPartial
  rw [hfun]
  exact deriv_const _ _

/-- The lowered spinor derivative of the test plane wave. -/
theorem nablaDown_planeWave (μ : ℝ) (B B' : Fin 2) (x : Fin 4 → ℝ) :
    nablaDown B B' (planeWave μ) x
      = sigmaSymbol 0 B B' * (freq μ * planeWave μ x) := by
  have h0 : ∀ a : Fin 4, a ∈ Finset.univ → a ≠ 0 →
      sigmaSymbol a B B' * firstPartial a (planeWave μ) x = 0 := by
    intro a _ ha
    rw [firstPartial_ne_planeWave μ a ha x, mul_zero]
  unfold nablaDown
  rw [Finset.sum_eq_single 0 h0 (by simp)]
  rw [firstPartial_zero_planeWave]

/-- The lowered spinor derivative of the primed test spinor. -/
theorem nablaDown_betaWave (μ : ℝ) (B C' A' : Fin 2) (x : Fin 4 → ℝ) :
    nablaDown B C' (betaWave μ A') x
      = sigmaSymbol 0 B C' * (-Complex.I * (freq μ * planeWave μ x)) := by
  have h0 : ∀ a : Fin 4, a ∈ Finset.univ → a ≠ 0 →
      sigmaSymbol a B C' * firstPartial a (betaWave μ A') x = 0 := by
    intro a _ ha
    rw [firstPartial_ne_betaWave μ A' a ha x, mul_zero]
  unfold nablaDown
  rw [Finset.sum_eq_single 0 h0 (by simp)]
  rw [firstPartial_zero_betaWave]

/-- The test spinors satisfy the first Dirac equation. -/
theorem diracUp_alphaWave (μ : ℝ) :
    diracUp (alphaWave μ) = (μ : ℂ) • betaWave μ := by
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    have hpos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
    exact_mod_cast ne_of_gt hpos
  funext A' x
  simp only [diracUp, nablaUp, nablaDown_planeWave, alphaWave, betaWave,
    Pi.smul_apply, smul_eq_mul]
  simp only [Fin.sum_univ_two]
  fin_cases A' <;>
    simp only [Fermion.metricRaw, sigmaSymbol, Matrix.smul_apply, Matrix.of_apply,
      pauliMatrix4, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val', Matrix.cons_val_fin_one, smul_eq_mul, Matrix.one_apply,
      Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, freq, Complex.ofReal_inv,
      Complex.ofReal_mul, ite_true, ite_false, add_zero, zero_add, mul_zero, zero_mul,
      one_mul, mul_one] <;>
    field_simp

/-- The test spinors satisfy the second Dirac equation. -/
theorem diracDown_betaWave (μ : ℝ) :
    diracDown (betaWave μ) = (-(μ : ℂ)) • alphaWave μ := by
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    have hpos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
    exact_mod_cast ne_of_gt hpos
  funext A x
  simp only [diracDown, nablaDown_betaWave, alphaWave, Pi.smul_apply, smul_eq_mul]
  simp only [Fin.sum_univ_two]
  fin_cases A <;>
    simp only [sigmaSymbol, Matrix.smul_apply, pauliMatrix4, Matrix.cons_val_zero,
      smul_eq_mul, Matrix.one_apply, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, freq,
      Complex.ofReal_inv, Complex.ofReal_mul, ite_true, ite_false, mul_zero, zero_mul,
      mul_one, neg_mul, mul_neg, neg_neg] <;>
    field_simp <;>
    simp only [pow_two, Complex.I_mul_I] <;>
    ring

/-- The rest-frame plane wave satisfies the Klein–Gordon equations and the mass form. -/
theorem test_rest_frame_plane_wave (μ : ℝ) (hμ : 0 < μ) :
    (∀ A, dalambertian (alphaWave μ A) + (2 * (μ : ℂ) ^ 2) • (alphaWave μ A) = 0) ∧
    (∀ A', dalambertian (betaWave μ A') + (2 * (μ : ℂ) ^ 2) • (betaWave μ A') = 0) ∧
    ∀ m : ℝ, m = Real.sqrt 2 * μ →
      (∀ A, dalambertian (alphaWave μ A) + (m : ℂ) ^ 2 • (alphaWave μ A) = 0) ∧
      (∀ A', dalambertian (betaWave μ A') + (m : ℂ) ^ 2 • (betaWave μ A') = 0) := by
  apply two_spinor_dirac_klein_gordon μ hμ
  · intro A
    exact contDiff_planeWave μ
  · intro A'
    exact contDiff_betaWave μ A'
  · exact diracUp_alphaWave μ
  · exact diracDown_betaWave μ

/-- First unprimed component Klein–Gordon equation. -/
theorem test_alpha_zero (μ : ℝ) (hμ : 0 < μ) :
    dalambertian (planeWave μ) + (2 * (μ : ℂ) ^ 2) • planeWave μ = 0 :=
  (test_rest_frame_plane_wave μ hμ).1 0

/-- First primed component Klein–Gordon equation. -/
theorem test_beta_zero (μ : ℝ) (hμ : 0 < μ) :
    dalambertian (betaWave μ 0) + (2 * (μ : ℂ) ^ 2) • betaWave μ 0 = 0 :=
  (test_rest_frame_plane_wave μ hμ).2.1 0

/-- Mass form for the plane wave at `m = √2 μ`. -/
theorem test_mass_form (μ : ℝ) (hμ : 0 < μ) :
    dalambertian (planeWave μ)
      + (((Real.sqrt 2 * μ : ℝ)) : ℂ) ^ 2 • planeWave μ = 0 :=
  ((test_rest_frame_plane_wave μ hμ).2.2 (Real.sqrt 2 * μ) rfl).1 0

/-- The test plane wave is nowhere zero. -/
theorem test_planeWave_ne_zero (μ : ℝ) (x : Fin 4 → ℝ) : planeWave μ x ≠ 0 := by
  exact Complex.exp_ne_zero _

/-- The first Dirac equation is nontrivial on the test spinors. -/
theorem test_dirac_nontrivial (μ : ℝ) (hμ : 0 < μ) (x : Fin 4 → ℝ) :
    diracUp (alphaWave μ) 0 x ≠ 0 := by
  have h := congrFun (congrFun (diracUp_alphaWave μ) 0) x
  rw [h]
  simp only [Pi.smul_apply, smul_eq_mul, betaWave]
  exact mul_ne_zero (by exact_mod_cast hμ.ne')
    (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (test_planeWave_ne_zero μ x))

end PhyslibExtTest.Relativity.TwoSpinorDiracKleinGordon
