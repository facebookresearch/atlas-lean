/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Physiology.SpiralWaveDriftForce
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-! Tests for the response-function drift forces of spiral waves: the drift-force record is
inhabited, and the hypotheses of `spiralWaveDriftForces` hold together. A two-component system
with no diffusion, whose reaction term rotates every state at unit angular velocity, carries a
rigidly rotating Gaussian vortex; explicit Gaussian response functions solve the adjoint equations
and are normalized against its Goldstone modes, and the perturbation is zero. -/

namespace DomainsTest.Biology.Physiology.SpiralWaveDriftForce

open MeasureTheory Real WantedExt.Biology.SpiralWaveDriftForceWanted
open scoped Matrix

/-! ### The model

The reaction term `f(u) = Ju`, with `J` the rotation by a right angle, rotates every state at unit
angular velocity, and with no diffusion every profile rotates rigidly. The profile is the
Gaussian vortex `U(r⃗) = e^{-|r⃗|²} r⃗` about the origin, the response functions are the
Gaussians `W⁽⁰⁾ = c e^{-|r⃗|²} (-y, x)` and `W⁽±¹⁾ = c e^{-|r⃗|²} (1, ∓i)` with `c = -4/π`, and the
perturbation is zero. -/

/-- The Gaussian `e^{-|r⃗|²}`. -/
noncomputable def E (r : Plane) : ℝ := Real.exp (-(r 0 ^ 2 + r 1 ^ 2))

/-- The Gaussian vortex `U(r⃗) = e^{-|r⃗|²} r⃗`. -/
noncomputable def U0 : Plane → SVec 2 := fun r j => E r * r j

/-- The reaction term `f(u) = (-u₁, u₀)`. -/
def f0 : SVec 2 → SVec 2 := fun u => ![-(u 1), u 0]

lemma differentiable_E : Differentiable ℝ E := by
  unfold E; fun_prop

lemma fderiv_eq_of_line {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : Plane → F}
    {r v : Plane} (hg : DifferentiableAt ℝ g r) {g' : F}
    (h : HasDerivAt (fun t : ℝ => g (r + t • v)) g' 0) : fderiv ℝ g r v = g' := by
  rw [← hg.lineDeriv_eq_fderiv]
  exact h.deriv

lemma line_apply (r v : Plane) (t : ℝ) (j : Fin 2) : (r + t • v) j = r j + t * v j := by
  simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]

lemma hasDerivAt_coord_line (r v : Plane) (j : Fin 2) :
    HasDerivAt (fun t : ℝ => r j + t * v j) (v j) 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v j)).const_add (r j)

lemma E_line (r v : Plane) (t : ℝ) :
    E (r + t • v) = Real.exp (-((r 0 + t * v 0) ^ 2 + (r 1 + t * v 1) ^ 2)) := by
  simp only [E, line_apply]

lemma hasDerivAt_E_line (r v : Plane) :
    HasDerivAt (fun t : ℝ => E (r + t • v)) (E r * (-2 * (r 0 * v 0 + r 1 * v 1))) 0 := by
  have h0 := hasDerivAt_coord_line r v 0
  have h1 := hasDerivAt_coord_line r v 1
  have hin : HasDerivAt (fun t : ℝ => -((r 0 + t * v 0) ^ 2 + (r 1 + t * v 1) ^ 2))
      (-(2 * r 0 * v 0 + 2 * r 1 * v 1)) 0 := by
    have := ((h0.pow 2).add (h1.pow 2)).neg
    convert this using 1
    simp
  have hexp := hin.exp
  rw [show (fun t : ℝ => E (r + t • v)) =
      fun t => Real.exp (-((r 0 + t * v 0) ^ 2 + (r 1 + t * v 1) ^ 2)) from
    funext fun t => E_line r v t]
  convert hexp using 1
  simp only [E, zero_mul, add_zero]
  ring

lemma fderiv_U0 (r v : Plane) (j : Fin 2) :
    fderiv ℝ (fun y => U0 y j) r v = E r * (-2 * (r 0 * v 0 + r 1 * v 1)) * r j + E r * v j := by
  have hd : DifferentiableAt ℝ (fun y => U0 y j) r := by
    unfold U0
    exact (differentiable_E r).mul (differentiableAt_apply j r)
  refine fderiv_eq_of_line hd ?_
  have h := (hasDerivAt_E_line r v).mul (hasDerivAt_coord_line r v j)
  rw [show (fun t : ℝ => U0 (r + t • v) j) = fun t => E (r + t • v) * (r j + t * v j) from
    funext fun t => by simp only [U0, line_apply]]
  convert h using 1
  simp

/-! ### The rotating wave -/

lemma angularVec_zero (r : Plane) : angularVec 0 r = ![-(r 1), r 0] := by
  ext j; fin_cases j <;> simp [angularVec]

lemma angDerivReal_U0_zero (r : Plane) : angDerivReal U0 0 r 0 = -(E r * r 1) := by
  simp only [angDerivReal, fderiv_U0, angularVec_zero, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

lemma angDerivReal_U0_one (r : Plane) : angDerivReal U0 0 r 1 = E r * r 0 := by
  simp only [angDerivReal, fderiv_U0, angularVec_zero, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

lemma contDiff_E : ContDiff ℝ ⊤ E := by
  unfold E; fun_prop

lemma hUsmooth : ContDiff ℝ 2 U0 := by
  refine contDiff_pi.2 fun j => ?_
  have hE : ContDiff ℝ 2 E := contDiff_E.of_le le_top
  unfold U0
  fun_prop

lemma hfSmooth : ContDiff ℝ (⊤ : ℕ∞) f0 := by
  refine contDiff_pi.2 fun j => ?_
  fin_cases j
  · simp only [f0, Fin.zero_eta, Matrix.cons_val_zero]; fun_prop
  · simp only [f0, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]; fun_prop

lemma hUeq (r : Plane) :
    f0 (U0 r) - (1 : ℝ) • angDerivReal U0 0 r + (0 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ lapVecReal U0 r
      = 0 := by
  ext j
  fin_cases j
  · simp only [Pi.add_apply, Pi.sub_apply, Matrix.zero_mulVec, Pi.zero_apply,
      one_smul, f0, Fin.zero_eta, Matrix.cons_val_zero, angDerivReal_U0_zero, U0]
    ring
  · simp only [Pi.add_apply, Pi.sub_apply, Matrix.zero_mulVec, Pi.zero_apply,
      one_smul, f0, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, angDerivReal_U0_one, U0]
    ring

lemma E_rotVec (t : ℝ) (r : Plane) : E (rotVec t r) = E r := by
  simp only [E, rotVec, Matrix.cons_val_zero, Matrix.cons_val_one]
  congr 1
  linear_combination (-(r 0 ^ 2 + r 1 ^ 2)) * (sin_sq_add_cos_sq t)

/-- The rotating wave `u(r⃗, t) = U(rotation of r⃗ by t)`. -/
noncomputable def u0 : Plane → ℝ → SVec 2 := fun r t => U0 (0 + rotVec (1 * t - 0) (r - 0))

lemma u0_apply (r : Plane) (t : ℝ) (j : Fin 2) : u0 r t j = E r * rotVec t r j := by
  simp [u0, U0, E_rotVec]

lemma hPDE (r : Plane) (t : ℝ) (j : Fin 2) :
    HasDerivAt (fun s => u0 r s j)
      ((f0 (u0 r t) + (0 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ lapVecReal (fun y => u0 y t) r) j) t := by
  simp only [u0_apply, Matrix.zero_mulVec, add_zero, f0]
  fin_cases j
  · simp only [rotVec, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.zero_eta]
    have h := (((hasDerivAt_cos t).mul_const (r 0)).sub
      ((hasDerivAt_sin t).mul_const (r 1))).const_mul (E r)
    convert h using 1
    ring
  · simp only [rotVec, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.mk_one]
    have h := (((hasDerivAt_sin t).mul_const (r 0)).add
      ((hasDerivAt_cos t).mul_const (r 1))).const_mul (E r)
    convert h using 1
    ring

/-! ### The response functions -/

lemma fderiv_f0_zero (u v : SVec 2) : fderiv ℝ (fun w => f0 w 0) u v = -(v 1) := by
  have hf : (fun w : SVec 2 => f0 w 0) = fun w => -(w 1) := funext fun w => by simp [f0]
  rw [hf]
  refine fderiv_eq_of_line (by fun_prop) ?_
  show HasDerivAt (fun t : ℝ => -((u + t • v) 1)) (-(v 1)) 0
  simp only [line_apply]
  exact (hasDerivAt_coord_line u v 1).neg

lemma fderiv_f0_one (u v : SVec 2) : fderiv ℝ (fun w => f0 w 1) u v = v 0 := by
  have hf : (fun w : SVec 2 => f0 w 1) = fun w => w 0 := funext fun w => by simp [f0]
  rw [hf]
  refine fderiv_eq_of_line (by fun_prop) ?_
  show HasDerivAt (fun t : ℝ => (u + t • v) 0) (v 0) 0
  simp only [line_apply]
  exact hasDerivAt_coord_line u v 0

lemma jacobian_f0 (u : SVec 2) : jacobian f0 u = !![0, -1; 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [jacobian, fderiv_f0_zero, fderiv_f0_one]

/-- The normalization constant `c = -4/π` of the response functions. -/
noncomputable def cN : ℝ := -4 / Real.pi

/-- The response functions `W⁽⁰⁾`, `W⁽¹⁾`, `W⁽⁻¹⁾`. -/
noncomputable def Wv : Fin 3 → Plane → CVec 2 := ![
  fun r => ![((cN * E r * -(r 1) : ℝ) : ℂ), ((cN * E r * r 0 : ℝ) : ℂ)],
  fun r => ![((cN * E r : ℝ) : ℂ), ((cN * E r : ℝ) : ℂ) * -Complex.I],
  fun r => ![((cN * E r : ℝ) : ℂ), ((cN * E r : ℝ) : ℂ) * Complex.I]]

lemma fderiv_ofReal_line {ψ : Plane → ℝ} (hψ : Differentiable ℝ ψ) {r v : Plane} {ψ' : ℝ}
    (h : HasDerivAt (fun t : ℝ => ψ (r + t • v)) ψ' 0) (κ : ℂ) :
    fderiv ℝ (fun y => ((ψ y : ℝ) : ℂ) * κ) r v = (ψ' : ℂ) * κ := by
  refine fderiv_eq_of_line ?_ ((h.ofReal_comp).mul_const κ)
  exact ((Complex.ofRealCLM.differentiable.comp hψ) r).mul_const κ

lemma hasDerivAt_cNE_line (r v : Plane) :
    HasDerivAt (fun t : ℝ => cN * E (r + t • v)) (cN * (E r * (-2 * (r 0 * v 0 + r 1 * v 1)))) 0 :=
  (hasDerivAt_E_line r v).const_mul cN

lemma hasDerivAt_cNE_coord_line (r v : Plane) (j : Fin 2) :
    HasDerivAt (fun t : ℝ => cN * E (r + t • v) * (r + t • v) j)
      (cN * (E r * (-2 * (r 0 * v 0 + r 1 * v 1))) * r j + cN * E r * v j) 0 := by
  have h := (hasDerivAt_cNE_line r v).mul (hasDerivAt_coord_line r v j)
  rw [show (fun t : ℝ => cN * E (r + t • v) * (r + t • v) j) =
      fun t => cN * E (r + t • v) * (r j + t * v j) from funext fun t => by rw [line_apply]]
  convert h using 1
  simp

lemma differentiable_cNE : Differentiable ℝ fun y : Plane => cN * E y :=
  differentiable_E.const_mul cN

lemma differentiable_cNE_coord (j : Fin 2) : Differentiable ℝ fun y : Plane => cN * E y * y j :=
  differentiable_cNE.mul (differentiable_apply j)

lemma hWsmooth (i : Fin 3) : ContDiff ℝ 2 (Wv i) := by
  have hE : ContDiff ℝ 2 E := contDiff_E.of_le le_top
  have hc : ContDiff ℝ 2 (fun y : Plane => ((cN * E y : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.mul hE)
  refine contDiff_pi.2 fun j => ?_
  fin_cases i <;> fin_cases j
  · simp only [Wv, Fin.zero_eta, Matrix.cons_val_zero]
    exact Complex.ofRealCLM.contDiff.comp ((contDiff_const.mul hE).mul (by fun_prop))
  · simp only [Wv, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact Complex.ofRealCLM.contDiff.comp ((contDiff_const.mul hE).mul (by fun_prop))
  · simp only [Wv, Fin.mk_one, Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact hc
  · simp only [Wv, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact hc.mul contDiff_const
  · simp only [Wv, Fin.reduceFinMk, Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val]
    exact hc
  · simp only [Wv, Fin.reduceFinMk, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    exact hc.mul contDiff_const

lemma fderiv_ofReal_line' {ψ : Plane → ℝ} (hψ : Differentiable ℝ ψ) {r v : Plane} {ψ' : ℝ}
    (h : HasDerivAt (fun t : ℝ => ψ (r + t • v)) ψ' 0) :
    fderiv ℝ (fun y => ((ψ y : ℝ) : ℂ)) r v = (ψ' : ℂ) := by
  refine fderiv_eq_of_line ?_ h.ofReal_comp
  exact (Complex.ofRealCLM.differentiable.comp hψ) r

lemma dot_angularVec (r : Plane) :
    r 0 * (angularVec 0 r) 0 + r 1 * (angularVec 0 r) 1 = 0 := by
  simp only [angularVec_zero, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

lemma angDerivCplx_W0 (r : Plane) :
    angDerivCplx (Wv 0) 0 r = ![((-(cN * E r * r 0) : ℝ) : ℂ), ((-(cN * E r * r 1) : ℝ) : ℂ)] := by
  ext j
  fin_cases j
  · simp only [angDerivCplx, Wv, Fin.zero_eta, Matrix.cons_val_zero]
    have hψ : Differentiable ℝ fun y : Plane => cN * E y * -(y 1) :=
      differentiable_cNE.mul (differentiable_apply 1).neg
    rw [fderiv_ofReal_line' hψ (ψ' := -(cN * (E r * (-2 * (r 0 * (angularVec 0 r) 0 +
      r 1 * (angularVec 0 r) 1))) * r 1 + cN * E r * (angularVec 0 r) 1))]
    · rw [dot_angularVec]
      simp only [angularVec_zero, Matrix.cons_val_one]
      push_cast; ring
    · have h := (hasDerivAt_cNE_coord_line r (angularVec 0 r) 1).neg
      convert h using 1
      funext t; simp only [Pi.neg_apply]; ring
  · simp only [angDerivCplx, Wv, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [fderiv_ofReal_line' (differentiable_cNE_coord 0)
      (hasDerivAt_cNE_coord_line r (angularVec 0 r) 0)]
    rw [dot_angularVec]
    simp only [angularVec_zero, Matrix.cons_val_zero]
    push_cast; ring

lemma angDerivCplx_W_const (r : Plane) (κ : ℂ) :
    fderiv ℝ (fun y => ((cN * E y : ℝ) : ℂ) * κ) r (angularVec 0 r) = 0 := by
  rw [fderiv_ofReal_line differentiable_cNE (hasDerivAt_cNE_line r (angularVec 0 r)) κ,
    dot_angularVec]
  simp

lemma angDerivCplx_W_const' (r : Plane) :
    fderiv ℝ (fun y => ((cN * E y : ℝ) : ℂ)) r (angularVec 0 r) = 0 := by
  rw [fderiv_ofReal_line' differentiable_cNE (hasDerivAt_cNE_line r (angularVec 0 r)),
    dot_angularVec]
  simp

lemma angDerivCplx_W1 (r : Plane) : angDerivCplx (Wv 1) 0 r = 0 := by
  ext j
  fin_cases j
  · simp only [angDerivCplx, Wv, Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact angDerivCplx_W_const' r
  · simp only [angDerivCplx, Wv, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact angDerivCplx_W_const r _

lemma angDerivCplx_W2 (r : Plane) : angDerivCplx (Wv 2) 0 r = 0 := by
  ext j
  fin_cases j
  · simp only [angDerivCplx, Wv, Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val]
    exact angDerivCplx_W_const' r
  · simp only [angDerivCplx, Wv, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    exact angDerivCplx_W_const r _

lemma adjointOp_eq (i : Fin 3) (r : Plane) :
    adjointOp (0 : Matrix (Fin 2) (Fin 2) ℝ) U0 f0 1 0 (Wv i) r =
      angDerivCplx (Wv i) 0 r + ![Wv i r 1, -(Wv i r 0)] := by
  ext j
  fin_cases j <;>
    simp [adjointOp, jacobian_f0, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
      Matrix.transpose_apply]

lemma hWeq (i : Fin 3) (r : Plane) :
    adjointOp (0 : Matrix (Fin 2) (Fin 2) ℝ) U0 f0 1 0 (Wv i) r =
      (-(modeIndex i : ℂ) * Complex.I * ((1 : ℝ) : ℂ)) • (Wv i r) := by
  rw [adjointOp_eq]
  fin_cases i
  · rw [show ((⟨0, by decide⟩ : Fin 3)) = 0 from rfl, angDerivCplx_W0]
    ext j
    fin_cases j <;> simp [Wv, modeIndex]
  · rw [show ((⟨1, by decide⟩ : Fin 3)) = 1 from rfl, angDerivCplx_W1]
    ext j
    fin_cases j
    · simp [Wv, modeIndex]
      ring
    · simp [Wv, modeIndex]
      linear_combination -((cN : ℂ) * (E r : ℂ)) * Complex.I_sq
  · rw [show ((⟨2, by decide⟩ : Fin 3)) = 2 from rfl, angDerivCplx_W2]
    ext j
    fin_cases j
    · simp [Wv, modeIndex]
      ring
    · simp [Wv, modeIndex]
      linear_combination -((cN : ℂ) * (E r : ℂ)) * Complex.I_sq

/-! ### The Goldstone modes away from the centre

Off the origin, `e^{∓iθ} = (x ∓ iy)/ρ`, and `V⁽±¹⁾` are polynomials times `e^{-|r⃗|²}`. -/

lemma polarRadius_zero (r : Plane) : polarRadius 0 r = ‖(⟨r 0, r 1⟩ : ℂ)‖ := by
  simp [polarRadius, Complex.norm_def, Complex.normSq_apply, sq]

lemma polarAngle_zero (r : Plane) : polarAngle 0 r = Complex.arg ⟨r 0, r 1⟩ := by
  simp [polarAngle]

lemma z_ne_zero {r : Plane} (hr : r ≠ 0) : (⟨r 0, r 1⟩ : ℂ) ≠ 0 := by
  intro h
  apply hr
  have h0 : r 0 = 0 := by simpa using congrArg Complex.re h
  have h1 : r 1 = 0 := by simpa using congrArg Complex.im h
  ext j; fin_cases j <;> simp [h0, h1]

lemma z_eq (r : Plane) : (⟨r 0, r 1⟩ : ℂ) = (r 0 : ℂ) + (r 1 : ℂ) * Complex.I :=
  Complex.mk_eq_add_mul_I (r 0) (r 1)

lemma sq_norm_z (r : Plane) :
    ((‖(⟨r 0, r 1⟩ : ℂ)‖ : ℝ) : ℂ) ^ 2 = (r 0 : ℂ) ^ 2 + (r 1 : ℂ) ^ 2 := by
  rw [← Complex.ofReal_pow, Complex.sq_norm, Complex.normSq_apply]
  push_cast; ring

lemma exp_neg_arg (z : ℂ) (hz : z ≠ 0) :
    Complex.exp (-Complex.I * (Complex.arg z : ℂ)) = (‖z‖ : ℂ) / z := by
  have h := Complex.norm_mul_exp_arg_mul_I z
  have hn : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hz
  rw [show -Complex.I * (Complex.arg z : ℂ) = -((Complex.arg z : ℂ) * Complex.I) by ring,
    Complex.exp_neg]
  field_simp
  rw [mul_comm, h]

lemma exp_arg (z : ℂ) (hz : z ≠ 0) :
    Complex.exp (Complex.I * (Complex.arg z : ℂ)) = z / (‖z‖ : ℂ) := by
  have h := Complex.norm_mul_exp_arg_mul_I z
  have hn : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hz
  rw [mul_comm Complex.I]
  field_simp
  rw [mul_comm, h]

lemma radDerivReal_U0 (r : Plane) (j : Fin 2) :
    radDerivReal U0 0 r j = (polarRadius 0 r)⁻¹ * E r * (1 - 2 * (r 0 ^ 2 + r 1 ^ 2)) * r j := by
  simp only [radDerivReal, radialVec, fderiv_U0, sub_zero, Pi.smul_apply, smul_eq_mul]
  ring

lemma goldstoneOne_eq {r : Plane} (hr : r ≠ 0) :
    goldstoneOne U0 0 r = ![-(1 / 2 : ℂ) * (E r : ℂ) * (1 - 2 * (r 0 : ℂ) ^ 2 +
        2 * Complex.I * r 0 * r 1),
      -(1 / 2 : ℂ) * (E r : ℂ) * (-2 * (r 0 : ℂ) * r 1 - Complex.I + 2 * Complex.I * r 1 ^ 2)] := by
  have hz := z_ne_zero hr
  have hn : ((‖(⟨r 0, r 1⟩ : ℂ)‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hz
  have hz' : (r 0 : ℂ) + (r 1 : ℂ) * Complex.I ≠ 0 := by rwa [← z_eq]
  ext j
  fin_cases j
  · simp only [goldstoneOne, polarAngle_zero, exp_neg_arg _ hz, radDerivReal_U0, polarRadius_zero,
      angDerivReal_U0_zero, Fin.zero_eta, Matrix.cons_val_zero]
    push_cast
    rw [z_eq] at hn ⊢
    field_simp
    ring_nf
    simp only [Complex.I_sq]
    ring_nf
  · simp only [goldstoneOne, polarAngle_zero, exp_neg_arg _ hz, radDerivReal_U0, polarRadius_zero,
      angDerivReal_U0_one, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]
    push_cast
    rw [z_eq] at hn ⊢
    field_simp
    ring_nf
    simp only [Complex.I_sq]
    ring_nf

lemma goldstoneNeg_eq {r : Plane} (hr : r ≠ 0) :
    goldstoneNeg U0 0 r = ![-(1 / 2 : ℂ) * (E r : ℂ) * (1 - 2 * (r 0 : ℂ) ^ 2 -
        2 * Complex.I * r 0 * r 1),
      -(1 / 2 : ℂ) * (E r : ℂ) * (-2 * (r 0 : ℂ) * r 1 + Complex.I - 2 * Complex.I * r 1 ^ 2)] := by
  have hz := z_ne_zero hr
  have hn : ((‖(⟨r 0, r 1⟩ : ℂ)‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hz
  have h2 := sq_norm_z r
  have hs : (r 0 : ℂ) ^ 2 + (r 1 : ℂ) ^ 2 ≠ 0 := by rw [← h2]; exact pow_ne_zero 2 hn
  ext j
  fin_cases j
  · simp only [goldstoneNeg, polarAngle_zero, exp_arg _ hz, radDerivReal_U0, polarRadius_zero,
      angDerivReal_U0_zero, Fin.zero_eta, Matrix.cons_val_zero]
    push_cast
    rw [z_eq] at hn h2 ⊢
    field_simp
    rw [h2]
    ring_nf
    simp only [Complex.I_sq]
    ring_nf
  · simp only [goldstoneNeg, polarAngle_zero, exp_arg _ hz, radDerivReal_U0, polarRadius_zero,
      angDerivReal_U0_one, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]
    push_cast
    rw [z_eq] at hn h2 ⊢
    field_simp
    rw [h2]
    ring_nf
    simp only [Complex.I_sq]
    ring_nf

/-! ### Gaussian moments

The moments of `e^{-2x²}` up to order two, and the integral of a quadratic polynomial against
`e^{-2|r⃗|²}` over the plane. -/

/-- `∫ exp (-2 x²) = √(π/2)`. -/
lemma m0 : ∫ x : ℝ, exp (-2 * x ^ 2) = √(π / 2) := integral_gaussian 2

lemma m0_sq : (∫ x : ℝ, exp (-2 * x ^ 2)) ^ 2 = π / 2 := by
  rw [m0, sq_sqrt (by positivity)]

lemma m1 : ∫ x : ℝ, x * exp (-2 * x ^ 2) = 0 := by
  have h : ∫ x : ℝ, (-x) * exp (-2 * (-x) ^ 2) = ∫ x : ℝ, x * exp (-2 * x ^ 2) :=
    integral_neg_eq_self (fun x : ℝ => x * exp (-2 * x ^ 2)) volume
  have h' : (fun x : ℝ => (-x) * exp (-2 * (-x) ^ 2)) = fun x => -(x * exp (-2 * x ^ 2)) := by
    funext x; rw [neg_sq]; ring
  rw [h', integral_neg] at h
  linarith

lemma m2 : ∫ x : ℝ, x ^ 2 * exp (-2 * x ^ 2) = (∫ x : ℝ, exp (-2 * x ^ 2)) / 4 := by
  have habs : ∫ x : ℝ, x ^ 2 * exp (-2 * x ^ 2) =
      2 * ∫ x in Set.Ioi (0 : ℝ), x ^ 2 * exp (-2 * x ^ 2) := by
    rw [← integral_comp_abs (f := fun x : ℝ => x ^ 2 * exp (-2 * x ^ 2))]
    simp only [sq_abs]
  have hG := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 2) (b := 2) (by norm_num)
    (by norm_num) (by norm_num)
  have hconv : ∫ x in Set.Ioi (0 : ℝ), x ^ (2 : ℝ) * exp (-2 * x ^ (2 : ℝ)) =
      ∫ x in Set.Ioi (0 : ℝ), x ^ 2 * exp (-2 * x ^ 2) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    simp only [rpow_two]
  rw [hconv] at hG
  rw [habs, hG, m0]
  have hgam : Gamma ((2 + 1) / 2) = √π / 2 := by
    rw [show ((2 : ℝ) + 1) / 2 = 1 / 2 + 1 by norm_num, Gamma_add_one (by norm_num),
      Gamma_one_half_eq]
    ring
  rw [hgam]
  have h2 : (2 : ℝ) ^ (-(2 + 1) / (2 : ℝ)) = 1 / (2 * √2) := by
    rw [show (-(2 + 1) / (2 : ℝ)) = -(1 + 1 / 2) by norm_num, rpow_neg (by norm_num),
      rpow_add (by norm_num), rpow_one, ← sqrt_eq_rpow]
    ring
  rw [h2, sqrt_div' π (by norm_num : (0 : ℝ) ≤ 2)]
  have hs : (0 : ℝ) < √2 := by positivity
  field_simp
  norm_num

lemma i0 : Integrable (fun x : ℝ => exp (-2 * x ^ 2)) := integrable_exp_neg_mul_sq (by norm_num)

lemma i1 : Integrable (fun x : ℝ => x * exp (-2 * x ^ 2)) :=
  integrable_mul_exp_neg_mul_sq (by norm_num)

lemma i2 : Integrable (fun x : ℝ => x ^ 2 * exp (-2 * x ^ 2)) := by
  have h := integrable_rpow_mul_exp_neg_mul_sq (b := 2) (by norm_num) (s := 2) (by norm_num)
  refine h.congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [rpow_two]

/-- Products of functions of the two coordinates, on `ℝ × ℝ`. -/
lemma prodMul {f g : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g) :
    Integrable (fun p : ℝ × ℝ => f p.1 * g p.2) ∧
      ∫ p : ℝ × ℝ, f p.1 * g p.2 = (∫ x, f x) * ∫ y, g y :=
  ⟨hf.mul_prod hg, integral_prod_mul f g⟩

/-- A quadratic polynomial against the Gaussian `exp (-2 (x² + y²))` on `ℝ × ℝ`. -/
lemma gaussQuadProd (α β0 β1 γ00 γ11 γ01 : ℝ) :
    Integrable (fun p : ℝ × ℝ => exp (-2 * p.1 ^ 2) * exp (-2 * p.2 ^ 2) *
      (α + β0 * p.1 + β1 * p.2 + γ00 * p.1 ^ 2 + γ11 * p.2 ^ 2 + γ01 * (p.1 * p.2))) ∧
    ∫ p : ℝ × ℝ, exp (-2 * p.1 ^ 2) * exp (-2 * p.2 ^ 2) *
      (α + β0 * p.1 + β1 * p.2 + γ00 * p.1 ^ 2 + γ11 * p.2 ^ 2 + γ01 * (p.1 * p.2)) =
      π / 2 * (α + (γ00 + γ11) / 4) := by
  obtain ⟨a0, b0⟩ := prodMul i0 i0
  obtain ⟨a1, b1⟩ := prodMul i1 i0
  obtain ⟨a2, b2⟩ := prodMul i0 i1
  obtain ⟨a3, b3⟩ := prodMul i2 i0
  obtain ⟨a4, b4⟩ := prodMul i0 i2
  obtain ⟨a5, b5⟩ := prodMul i1 i1
  have I0 := a0.const_mul α
  have I1 := a1.const_mul β0
  have I2 := a2.const_mul β1
  have I3 := a3.const_mul γ00
  have I4 := a4.const_mul γ11
  have I5 := a5.const_mul γ01
  have hfun : (fun p : ℝ × ℝ => exp (-2 * p.1 ^ 2) * exp (-2 * p.2 ^ 2) *
      (α + β0 * p.1 + β1 * p.2 + γ00 * p.1 ^ 2 + γ11 * p.2 ^ 2 + γ01 * (p.1 * p.2))) =
      (fun p : ℝ × ℝ => α * (exp (-2 * p.1 ^ 2) * exp (-2 * p.2 ^ 2))) +
        (fun p : ℝ × ℝ => β0 * (p.1 * exp (-2 * p.1 ^ 2) * exp (-2 * p.2 ^ 2))) +
        (fun p : ℝ × ℝ => β1 * (exp (-2 * p.1 ^ 2) * (p.2 * exp (-2 * p.2 ^ 2)))) +
        (fun p : ℝ × ℝ => γ00 * (p.1 ^ 2 * exp (-2 * p.1 ^ 2) * exp (-2 * p.2 ^ 2))) +
        (fun p : ℝ × ℝ => γ11 * (exp (-2 * p.1 ^ 2) * (p.2 ^ 2 * exp (-2 * p.2 ^ 2)))) +
        (fun p : ℝ × ℝ => γ01 * (p.1 * exp (-2 * p.1 ^ 2) * (p.2 * exp (-2 * p.2 ^ 2)))) := by
    funext p; simp only [Pi.add_apply]; ring
  rw [hfun]
  refine ⟨((((I0.add I1).add I2).add I3).add I4).add I5, ?_⟩
  rw [integral_add' ((((I0.add I1).add I2).add I3).add I4) I5,
    integral_add' (((I0.add I1).add I2).add I3) I4, integral_add' ((I0.add I1).add I2) I3,
    integral_add' (I0.add I1) I2, integral_add' I0 I1]
  simp only [integral_const_mul]
  rw [b0, b1, b2, b3, b4, b5, m1, m2, ← m0_sq]
  ring

/-- A quadratic polynomial in the two coordinates. -/
def quad (α β0 β1 γ00 γ11 γ01 : ℝ) (r : Plane) : ℝ :=
  α + β0 * r 0 + β1 * r 1 + γ00 * r 0 ^ 2 + γ11 * r 1 ^ 2 + γ01 * (r 0 * r 1)

lemma E_mul_E (r : Plane) : E r * E r = exp (-2 * r 0 ^ 2) * exp (-2 * r 1 ^ 2) := by
  simp only [E, ← Real.exp_add]
  congr 1; ring

lemma integral_plane (g : ℝ × ℝ → ℝ) : ∫ r : Plane, g (r 0, r 1) = ∫ p : ℝ × ℝ, g p :=
  (volume_preserving_finTwoArrow ℝ).integral_comp MeasurableEquiv.finTwoArrow.measurableEmbedding g

lemma integrable_plane {g : ℝ × ℝ → ℝ} (hg : Integrable g) :
    Integrable (fun r : Plane => g (r 0, r 1)) :=
  ((volume_preserving_finTwoArrow ℝ).integrable_comp_emb
    MeasurableEquiv.finTwoArrow.measurableEmbedding).2 hg

/-- The integrand of `gaussQuadProd`. -/
noncomputable def Gq (α β0 β1 γ00 γ11 γ01 : ℝ) (p : ℝ × ℝ) : ℝ :=
  exp (-2 * p.1 ^ 2) * exp (-2 * p.2 ^ 2) *
    (α + β0 * p.1 + β1 * p.2 + γ00 * p.1 ^ 2 + γ11 * p.2 ^ 2 + γ01 * (p.1 * p.2))

lemma gaussQuad (α β0 β1 γ00 γ11 γ01 : ℝ) :
    Integrable (fun r : Plane => E r * E r * quad α β0 β1 γ00 γ11 γ01 r) ∧
      ∫ r : Plane, E r * E r * quad α β0 β1 γ00 γ11 γ01 r = π / 2 * (α + (γ00 + γ11) / 4) := by
  have hpr := gaussQuadProd α β0 β1 γ00 γ11 γ01
  have hi : Integrable (Gq α β0 β1 γ00 γ11 γ01) := hpr.1
  have hv : ∫ p, Gq α β0 β1 γ00 γ11 γ01 p = π / 2 * (α + (γ00 + γ11) / 4) := hpr.2
  have hfun : (fun r : Plane => E r * E r * quad α β0 β1 γ00 γ11 γ01 r) =
      fun r : Plane => Gq α β0 β1 γ00 γ11 γ01 (r 0, r 1) := by
    funext r
    rw [E_mul_E]
    rfl
  rw [hfun]
  exact ⟨integrable_plane hi, (integral_plane (Gq α β0 β1 γ00 γ11 γ01)).trans hv⟩

lemma gaussQuadC (c a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 : ℝ) :
    Integrable (fun r : Plane => ((c * (E r * E r * quad a0 a1 a2 a3 a4 a5 r) : ℝ) : ℂ) +
      Complex.I * ((c * (E r * E r * quad b0 b1 b2 b3 b4 b5 r) : ℝ) : ℂ)) ∧
    ∫ r : Plane, (((c * (E r * E r * quad a0 a1 a2 a3 a4 a5 r) : ℝ) : ℂ) +
      Complex.I * ((c * (E r * E r * quad b0 b1 b2 b3 b4 b5 r) : ℝ) : ℂ)) =
      ((c * (π / 2 * (a0 + (a3 + a4) / 4)) : ℝ) : ℂ) +
        Complex.I * ((c * (π / 2 * (b0 + (b3 + b4) / 4)) : ℝ) : ℂ) := by
  obtain ⟨Ia, va⟩ := gaussQuad a0 a1 a2 a3 a4 a5
  obtain ⟨Ib, vb⟩ := gaussQuad b0 b1 b2 b3 b4 b5
  have Ja : Integrable (fun r : Plane => ((c * (E r * E r * quad a0 a1 a2 a3 a4 a5 r) : ℝ) : ℂ)) :=
    (Ia.const_mul c).ofReal
  have Jb : Integrable (fun r : Plane =>
      Complex.I * ((c * (E r * E r * quad b0 b1 b2 b3 b4 b5 r) : ℝ) : ℂ)) :=
    (Ib.const_mul c).ofReal.const_mul Complex.I
  refine ⟨Ja.add Jb, ?_⟩
  rw [integral_add Ja Jb, integral_const_mul, integral_complex_ofReal, integral_complex_ofReal,
    integral_const_mul, integral_const_mul, va, vb]

lemma ae_ne_zero : ∀ᵐ r : Plane ∂volume, r ≠ 0 :=
  (Set.countable_singleton (0 : Plane)).ae_notMem volume

lemma pair00 {r : Plane} (_hr : r ≠ 0) :
    pairIntegrand (Wv 0) (goldstone U0 0 0) r =
      ((cN * (E r * E r * quad 0 0 0 (-1) (-1) 0 r) : ℝ) : ℂ) +
        Complex.I * ((cN * (E r * E r * quad 0 0 0 0 0 0 r) : ℝ) : ℂ) := by
  simp only [pairIntegrand, Fin.sum_univ_two, goldstone, Matrix.cons_val_zero, Matrix.cons_val_one,
    goldstoneZero, angDerivReal_U0_zero, angDerivReal_U0_one, Wv, Complex.star_def,
    Complex.conj_ofReal, quad]
  push_cast
  ring_nf

lemma pair01 {r : Plane} (hr : r ≠ 0) :
    pairIntegrand (Wv 0) (goldstone U0 0 1) r =
      ((cN * (E r * E r * quad 0 0 (1 / 2) 0 0 0 r) : ℝ) : ℂ) +
        Complex.I * ((cN * (E r * E r * quad 0 (1 / 2) 0 0 0 0 r) : ℝ) : ℂ) := by
  simp only [pairIntegrand, Fin.sum_univ_two, goldstone, Matrix.cons_val_zero, Matrix.cons_val_one,
    goldstoneOne_eq hr, Wv, Complex.star_def, Complex.conj_ofReal, quad]
  push_cast
  ring_nf

lemma pair02 {r : Plane} (hr : r ≠ 0) :
    pairIntegrand (Wv 0) (goldstone U0 0 2) r =
      ((cN * (E r * E r * quad 0 0 (1 / 2) 0 0 0 r) : ℝ) : ℂ) +
        Complex.I * ((cN * (E r * E r * quad 0 (-(1 / 2)) 0 0 0 0 r) : ℝ) : ℂ) := by
  simp only [pairIntegrand, Fin.sum_univ_two, goldstone, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, goldstoneNeg_eq hr, Wv, Complex.star_def, Complex.conj_ofReal, quad]
  push_cast
  ring_nf

lemma pair10 {r : Plane} (_hr : r ≠ 0) :
    pairIntegrand (Wv 1) (goldstone U0 0 0) r =
      ((cN * (E r * E r * quad 0 0 1 0 0 0 r) : ℝ) : ℂ) +
        Complex.I * ((cN * (E r * E r * quad 0 (-1) 0 0 0 0 r) : ℝ) : ℂ) := by
  simp only [pairIntegrand, Fin.sum_univ_two, goldstone, Matrix.cons_val_zero, Matrix.cons_val_one,
    goldstoneZero, angDerivReal_U0_zero, angDerivReal_U0_one, Wv, Complex.star_def, map_mul,
    map_neg, Complex.conj_ofReal, Complex.conj_I, quad]
  push_cast
  ring_nf

lemma pair11 {r : Plane} (hr : r ≠ 0) :
    pairIntegrand (Wv 1) (goldstone U0 0 1) r =
      ((cN * (E r * E r * quad (-1) 0 0 1 1 0 r) : ℝ) : ℂ) +
        Complex.I * ((cN * (E r * E r * quad 0 0 0 0 0 0 r) : ℝ) : ℂ) := by
  simp only [pairIntegrand, Fin.sum_univ_two, goldstone, Matrix.cons_val_zero, Matrix.cons_val_one,
    goldstoneOne_eq hr, Wv, Complex.star_def, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I,
    quad]
  push_cast
  ring_nf
  simp only [Complex.I_sq]
  ring_nf

lemma pair12 {r : Plane} (hr : r ≠ 0) :
    pairIntegrand (Wv 1) (goldstone U0 0 2) r =
      ((cN * (E r * E r * quad 0 0 0 1 (-1) 0 r) : ℝ) : ℂ) +
        Complex.I * ((cN * (E r * E r * quad 0 0 0 0 0 2 r) : ℝ) : ℂ) := by
  simp only [pairIntegrand, Fin.sum_univ_two, goldstone, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, goldstoneNeg_eq hr, Wv, Complex.star_def, map_mul, map_neg,
    Complex.conj_ofReal, Complex.conj_I, quad]
  push_cast
  ring_nf
  simp only [Complex.I_sq]
  ring_nf

lemma pair20 {r : Plane} (_hr : r ≠ 0) :
    pairIntegrand (Wv 2) (goldstone U0 0 0) r =
      ((cN * (E r * E r * quad 0 0 1 0 0 0 r) : ℝ) : ℂ) +
        Complex.I * ((cN * (E r * E r * quad 0 1 0 0 0 0 r) : ℝ) : ℂ) := by
  simp only [pairIntegrand, Fin.sum_univ_two, goldstone, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, goldstoneZero, angDerivReal_U0_zero, angDerivReal_U0_one, Wv, Complex.star_def,
    map_mul, Complex.conj_ofReal, Complex.conj_I, quad]
  push_cast
  ring_nf

lemma pair21 {r : Plane} (hr : r ≠ 0) :
    pairIntegrand (Wv 2) (goldstone U0 0 1) r =
      ((cN * (E r * E r * quad 0 0 0 1 (-1) 0 r) : ℝ) : ℂ) +
        Complex.I * ((cN * (E r * E r * quad 0 0 0 0 0 (-2) r) : ℝ) : ℂ) := by
  simp only [pairIntegrand, Fin.sum_univ_two, goldstone, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, goldstoneOne_eq hr, Wv, Complex.star_def, map_mul, Complex.conj_ofReal,
    Complex.conj_I, quad]
  push_cast
  ring_nf
  simp only [Complex.I_sq]
  ring_nf

lemma pair22 {r : Plane} (hr : r ≠ 0) :
    pairIntegrand (Wv 2) (goldstone U0 0 2) r =
      ((cN * (E r * E r * quad (-1) 0 0 1 1 0 r) : ℝ) : ℂ) +
        Complex.I * ((cN * (E r * E r * quad 0 0 0 0 0 0 r) : ℝ) : ℂ) := by
  simp only [pairIntegrand, Fin.sum_univ_two, goldstone, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, goldstoneNeg_eq hr, Wv, Complex.star_def, map_mul, Complex.conj_ofReal,
    Complex.conj_I, quad]
  push_cast
  ring_nf
  simp only [Complex.I_sq]
  ring_nf

/-! ### Normalization

Off the origin each pairing `W⁽ʲ⁾⁺V⁽ᵏ⁾` is `c e^{-2|r⃗|²}` times a quadratic polynomial, whose
integral is `δ_{j,k}`. -/

lemma conv00 : Integrable (pairIntegrand (Wv 0) (goldstone U0 0 0)) volume :=
  (gaussQuadC cN 0 0 0 (-1) (-1) 0 0 0 0 0 0 0).1.congr
    (ae_ne_zero.mono fun _ hr => (pair00 hr).symm)

lemma norm00 : innerProd (Wv 0) (goldstone U0 0 0) = 1 := by
  rw [innerProd, integral_congr_ae (ae_ne_zero.mono fun _ hr => pair00 hr),
    (gaussQuadC cN 0 0 0 (-1) (-1) 0 0 0 0 0 0 0).2]
  have h1 : cN * (π / 2 * (0 + ((-1) + (-1)) / 4)) = 1 := by unfold cN; field_simp; ring
  have h2 : cN * (π / 2 * (0 + (0 + 0) / 4)) = 0 := by ring
  rw [h1, h2]
  simp

lemma conv01 : Integrable (pairIntegrand (Wv 0) (goldstone U0 0 1)) volume :=
  (gaussQuadC cN 0 0 (1 / 2) 0 0 0 0 (1 / 2) 0 0 0 0).1.congr
    (ae_ne_zero.mono fun _ hr => (pair01 hr).symm)

lemma norm01 : innerProd (Wv 0) (goldstone U0 0 1) = 0 := by
  rw [innerProd, integral_congr_ae (ae_ne_zero.mono fun _ hr => pair01 hr),
    (gaussQuadC cN 0 0 (1 / 2) 0 0 0 0 (1 / 2) 0 0 0 0).2]
  have h1 : cN * (π / 2 * (0 + (0 + 0) / 4)) = 0 := by ring
  rw [h1]
  simp

lemma conv02 : Integrable (pairIntegrand (Wv 0) (goldstone U0 0 2)) volume :=
  (gaussQuadC cN 0 0 (1 / 2) 0 0 0 0 (-(1 / 2)) 0 0 0 0).1.congr
    (ae_ne_zero.mono fun _ hr => (pair02 hr).symm)

lemma norm02 : innerProd (Wv 0) (goldstone U0 0 2) = 0 := by
  rw [innerProd, integral_congr_ae (ae_ne_zero.mono fun _ hr => pair02 hr),
    (gaussQuadC cN 0 0 (1 / 2) 0 0 0 0 (-(1 / 2)) 0 0 0 0).2]
  have h1 : cN * (π / 2 * (0 + (0 + 0) / 4)) = 0 := by ring
  rw [h1]
  simp

lemma conv10 : Integrable (pairIntegrand (Wv 1) (goldstone U0 0 0)) volume :=
  (gaussQuadC cN 0 0 1 0 0 0 0 (-1) 0 0 0 0).1.congr
    (ae_ne_zero.mono fun _ hr => (pair10 hr).symm)

lemma norm10 : innerProd (Wv 1) (goldstone U0 0 0) = 0 := by
  rw [innerProd, integral_congr_ae (ae_ne_zero.mono fun _ hr => pair10 hr),
    (gaussQuadC cN 0 0 1 0 0 0 0 (-1) 0 0 0 0).2]
  have h1 : cN * (π / 2 * (0 + (0 + 0) / 4)) = 0 := by ring
  rw [h1]
  simp

lemma conv11 : Integrable (pairIntegrand (Wv 1) (goldstone U0 0 1)) volume :=
  (gaussQuadC cN (-1) 0 0 1 1 0 0 0 0 0 0 0).1.congr
    (ae_ne_zero.mono fun _ hr => (pair11 hr).symm)

lemma norm11 : innerProd (Wv 1) (goldstone U0 0 1) = 1 := by
  rw [innerProd, integral_congr_ae (ae_ne_zero.mono fun _ hr => pair11 hr),
    (gaussQuadC cN (-1) 0 0 1 1 0 0 0 0 0 0 0).2]
  have h1 : cN * (π / 2 * ((-1) + (1 + 1) / 4)) = 1 := by unfold cN; field_simp; ring
  have h2 : cN * (π / 2 * (0 + (0 + 0) / 4)) = 0 := by ring
  rw [h1, h2]
  simp

lemma conv12 : Integrable (pairIntegrand (Wv 1) (goldstone U0 0 2)) volume :=
  (gaussQuadC cN 0 0 0 1 (-1) 0 0 0 0 0 0 2).1.congr
    (ae_ne_zero.mono fun _ hr => (pair12 hr).symm)

lemma norm12 : innerProd (Wv 1) (goldstone U0 0 2) = 0 := by
  rw [innerProd, integral_congr_ae (ae_ne_zero.mono fun _ hr => pair12 hr),
    (gaussQuadC cN 0 0 0 1 (-1) 0 0 0 0 0 0 2).2]
  have h1 : cN * (π / 2 * (0 + (1 + (-1)) / 4)) = 0 := by ring
  have h2 : cN * (π / 2 * (0 + (0 + 0) / 4)) = 0 := by ring
  rw [h1, h2]
  simp

lemma conv20 : Integrable (pairIntegrand (Wv 2) (goldstone U0 0 0)) volume :=
  (gaussQuadC cN 0 0 1 0 0 0 0 1 0 0 0 0).1.congr
    (ae_ne_zero.mono fun _ hr => (pair20 hr).symm)

lemma norm20 : innerProd (Wv 2) (goldstone U0 0 0) = 0 := by
  rw [innerProd, integral_congr_ae (ae_ne_zero.mono fun _ hr => pair20 hr),
    (gaussQuadC cN 0 0 1 0 0 0 0 1 0 0 0 0).2]
  have h1 : cN * (π / 2 * (0 + (0 + 0) / 4)) = 0 := by ring
  rw [h1]
  simp

lemma conv21 : Integrable (pairIntegrand (Wv 2) (goldstone U0 0 1)) volume :=
  (gaussQuadC cN 0 0 0 1 (-1) 0 0 0 0 0 0 (-2)).1.congr
    (ae_ne_zero.mono fun _ hr => (pair21 hr).symm)

lemma norm21 : innerProd (Wv 2) (goldstone U0 0 1) = 0 := by
  rw [innerProd, integral_congr_ae (ae_ne_zero.mono fun _ hr => pair21 hr),
    (gaussQuadC cN 0 0 0 1 (-1) 0 0 0 0 0 0 (-2)).2]
  have h1 : cN * (π / 2 * (0 + (1 + (-1)) / 4)) = 0 := by ring
  have h2 : cN * (π / 2 * (0 + (0 + 0) / 4)) = 0 := by ring
  rw [h1, h2]
  simp

lemma conv22 : Integrable (pairIntegrand (Wv 2) (goldstone U0 0 2)) volume :=
  (gaussQuadC cN (-1) 0 0 1 1 0 0 0 0 0 0 0).1.congr
    (ae_ne_zero.mono fun _ hr => (pair22 hr).symm)

lemma norm22 : innerProd (Wv 2) (goldstone U0 0 2) = 1 := by
  rw [innerProd, integral_congr_ae (ae_ne_zero.mono fun _ hr => pair22 hr),
    (gaussQuadC cN (-1) 0 0 1 1 0 0 0 0 0 0 0).2]
  have h1 : cN * (π / 2 * ((-1) + (1 + 1) / 4)) = 1 := by unfold cN; field_simp; ring
  have h2 : cN * (π / 2 * (0 + (0 + 0) / 4)) = 0 := by ring
  rw [h1, h2]
  simp

lemma hWnorm (j k : Fin 3) :
    innerProd (Wv j) (goldstone U0 0 k) = if j = k then 1 else 0 := by
  fin_cases j <;> fin_cases k <;>
    simp [norm00, norm01, norm02, norm10, norm11, norm12, norm20, norm21, norm22]

lemma hWconv (j k : Fin 3) : Integrable (pairIntegrand (Wv j) (goldstone U0 0 k)) volume := by
  fin_cases j <;> fin_cases k <;>
    simp [conv00, conv01, conv02, conv10, conv11, conv12, conv20, conv21, conv22]

/-! ### The zero perturbation -/

/-- The zero perturbation. -/
def h0 : SVec 2 → Plane → ℝ → SVec 2 := fun _ _ _ => 0

lemma phaseIntegrand_h0 (n : ℤ) (r : Plane) (j : Fin 2) :
    phaseIntegrand (coRotForm h0 0 0 1) U0 0 n r j = 0 := by
  funext φ
  simp [phaseIntegrand, coRotForm, h0]

lemma hPhase (n : ℤ) (r : Plane) (j : Fin 2) :
    Integrable (phaseIntegrand (coRotForm h0 0 0 1) U0 0 n r j)
      (volume.restrict (Set.Icc 0 (2 * Real.pi))) := by
  rw [phaseIntegrand_h0]
  exact integrable_zero _ _ _

lemma hAlphaConv (i : Fin 3) (n : ℤ) :
    Integrable (pairIntegrand (Wv i) (fourierCoeff (coRotForm h0 0 0 1) U0 0 n)) volume := by
  have hα : fourierCoeff (coRotForm h0 0 0 1) U0 0 n = 0 := by
    funext r j
    simp [fourierCoeff, phaseIntegrand_h0]
  have hp : pairIntegrand (Wv i) (fourierCoeff (coRotForm h0 0 0 1) U0 0 n) = 0 := by
    funext r
    simp [pairIntegrand, hα]
  rw [hp]
  exact integrable_zero _ _ _

-- The drift-force record carries no constraint of its own.
example : DriftForceData 2 := ⟨0, 0, 0, 0, 0⟩

-- The hypotheses of the construction hold together: the rotating Gaussian vortex, its response
-- functions and the zero perturbation satisfy all of them.
noncomputable example : DriftForceData 2 :=
  (spiralWaveDriftForces 2 le_rfl f0 hfSmooth 0 Matrix.transpose_zero 0 0 1 one_pos U0 hUsmooth
    u0 hPDE (fun _ _ => rfl) hUeq Wv hWsmooth hWeq hWnorm hWconv h0 (fun _ _ _ => rfl)
    (hPhase 0) (hPhase 1) (hAlphaConv 0 0) (hAlphaConv 1 1)).1

end DomainsTest.Biology.Physiology.SpiralWaveDriftForce
