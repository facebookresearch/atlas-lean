/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
import MathlibExt.Analysis.InnerProductSpace.NormDerivative
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Stokes flow past a sphere

The explicit velocity and pressure of steady Stokes flow around a sphere are smooth off the
origin. For positive radius and viscosity they satisfy the exterior Stokes equations, the
no-slip and far-field conditions, and the boundary traction and total drag formulas.

Source: D. Tong, *Fluid Mechanics*, University of Cambridge lecture notes, Sections 3.4–3.4.1,
Eqs. (3.26)–(3.27), stress tensor (3.5), pp. 77–83,
https://www.damtp.cam.ac.uk/user/tong/fluids/fluids.pdf.
-/

public section

open Filter MeasureTheory
open scoped ContDiff Topology

namespace MathlibExt.Physics

private noncomputable def velocity (R : ℝ) (U : EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  U - (3 * R / (4 * ‖x‖)) • (U + (inner ℝ U x / ‖x‖ ^ 2) • x) -
    (R ^ 3 / (4 * ‖x‖ ^ 3)) • (U - (3 * inner ℝ U x / ‖x‖ ^ 2) • x)

private noncomputable def pressure (R μ P : ℝ) (U : EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  P - (3 * μ * R / 2) * (inner ℝ U x / ‖x‖ ^ 3)

private lemma velocity_smooth (R : ℝ) (U : EuclideanSpace ℝ (Fin 3)) :
    ContDiffOn ℝ ∞ (velocity R U) ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) := by
  have hn : ContDiffOn ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 3) => ‖x‖) {0}ᶜ :=
    contDiffOn_id.norm ℝ (by simp)
  have hi : ContDiffOn ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 3) => inner ℝ U x) {0}ᶜ :=
    (innerSL ℝ U).contDiff.contDiffOn
  have hz : ∀ x ∈ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))), ‖x‖ ≠ 0 := by simp
  exact contDiffOn_const.sub
    ((contDiffOn_const.div (contDiffOn_const.mul hn) (by simp)).smul
      (contDiffOn_const.add ((hi.div (hn.pow 2) (fun x hx => pow_ne_zero _ (hz x hx))).smul
        contDiffOn_id))) |>.sub
    ((contDiffOn_const.div (contDiffOn_const.mul (hn.pow 3)) (by simp)).smul
      (contDiffOn_const.sub (((contDiffOn_const.mul hi).div (hn.pow 2)
        (fun x hx => pow_ne_zero _ (hz x hx))).smul contDiffOn_id)))

private lemma pressure_smooth (R μ P : ℝ) (U : EuclideanSpace ℝ (Fin 3)) :
    ContDiffOn ℝ ∞ (pressure R μ P U) ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) := by
  have hn : ContDiffOn ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 3) => ‖x‖) {0}ᶜ :=
    contDiffOn_id.norm ℝ (by simp)
  exact contDiffOn_const.sub (contDiffOn_const.mul
    ((innerSL ℝ U).contDiff.contDiffOn.div (hn.pow 3) (by simp)))

private lemma velocity_boundary {R : ℝ} (hR : 0 < R)
    (U x : EuclideanSpace ℝ (Fin 3)) (hx : ‖x‖ = R) : velocity R U x = 0 := by
  have hR0 := hR.ne'
  unfold velocity
  rw [hx]
  ext i
  simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, PiLp.zero_apply, smul_eq_mul]
  field_simp
  ring

private lemma velocity_expanded (R : ℝ) (U x : EuclideanSpace ℝ (Fin 3)) :
    velocity R U x =
      (1 - 3 * R / (4 * ‖x‖) - R ^ 3 / (4 * ‖x‖ ^ 3)) • U +
      (-3 * R / (4 * ‖x‖ ^ 3) + 3 * R ^ 3 / (4 * ‖x‖ ^ 5)) •
        (inner ℝ U x) • x := by
  by_cases hx : x = 0
  · simp [hx, velocity]
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  ext i
  simp [velocity, smul_eq_mul]
  field_simp
  ring

private lemma inv_norm_pow_derivative (k : ℕ) (x : EuclideanSpace ℝ (Fin 3)) (hx : x ≠ 0) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) => (‖y‖ ^ (k + 1))⁻¹)
      ((-((k + 1 : ℕ) : ℝ) / ‖x‖ ^ (k + 3)) • innerSL ℝ x) x := by
  have h0 : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hn := MathlibExt.Analysis.InnerProductSpace.NormDerivative.hasFDerivAt_norm
    (K := ℝ) hx
  convert! (hasDerivAt_inv (pow_ne_zero (k + 1) h0)).comp_hasFDerivAt x (hn.pow (k + 1)) using 1
  ext y
  simp [MathlibExt.Analysis.InnerProductSpace.NormDerivative.reInnerSL_apply,
    smul_eq_mul, pow_succ]
  field_simp
  ring

private noncomputable def velocityDerivative (R : ℝ) (U x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  ((-3 * R / (4 * ‖x‖ ^ 3) + 3 * R ^ 3 / (4 * ‖x‖ ^ 5)) * inner ℝ U x) •
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) +
    (3 * R / (4 * ‖x‖ ^ 3) + 3 * R ^ 3 / (4 * ‖x‖ ^ 5)) •
      (innerSL ℝ x).smulRight U +
    (-3 * R / (4 * ‖x‖ ^ 3) + 3 * R ^ 3 / (4 * ‖x‖ ^ 5)) •
      (innerSL ℝ U).smulRight x +
    ((9 * R / (4 * ‖x‖ ^ 5) - 15 * R ^ 3 / (4 * ‖x‖ ^ 7)) * inner ℝ U x) •
      (innerSL ℝ x).smulRight x

private lemma velocity_derivative (R : ℝ) (U x : EuclideanSpace ℝ (Fin 3)) (hx : x ≠ 0) :
    fderiv ℝ (velocity R U) x = velocityDerivative R U x := by
  have h0 : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have h1 := inv_norm_pow_derivative 0 x hx
  have h3 := inv_norm_pow_derivative 2 x hx
  have h5 := inv_norm_pow_derivative 4 x hx
  have ha := (hasFDerivAt_const (1 : ℝ) x).sub (h1.const_mul (3 * R / 4)) |>.sub
    (h3.const_mul (R ^ 3 / 4))
  have hb := (h3.const_mul (-3 * R / 4)).add (h5.const_mul (3 * R ^ 3 / 4))
  have hu := (ha.smul_const U).add ((hb.mul (innerSL ℝ U).hasFDerivAt).smul (hasFDerivAt_id x))
  have hv : HasFDerivAt (velocity R U) (velocityDerivative R U x) x := by
    convert! hu using 1
    · funext y
      rw [velocity_expanded]
      ext i
      simp [div_eq_mul_inv, mul_inv_rev, smul_eq_mul]
      ring
    · ext y i
      simp [velocityDerivative, smul_eq_mul]
      field_simp
      ring
  exact hv.fderiv

private lemma pressure_gradient (R μ P : ℝ) (U x : EuclideanSpace ℝ (Fin 3))
    (hx : x ≠ 0) : gradient (pressure R μ P U) x =
      -(3 * μ * R / (2 * ‖x‖ ^ 3)) • U +
        (9 * μ * R * inner ℝ U x / (2 * ‖x‖ ^ 5)) • x := by
  have hn := MathlibExt.Analysis.InnerProductSpace.NormDerivative.hasFDerivAt_norm
    (K := ℝ) hx
  have h0 : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hinv := (hasDerivAt_inv (pow_ne_zero 3 h0)).comp_hasFDerivAt x (hn.pow 3)
  have hi := (innerSL ℝ U).hasFDerivAt.mul hinv
  have hp := (hasFDerivAt_const P x).sub (hi.const_mul (3 * μ * R / 2))
  have hg : HasGradientAt (pressure R μ P U)
      (-(3 * μ * R / (2 * ‖x‖ ^ 3)) • U +
        (9 * μ * R * inner ℝ U x / (2 * ‖x‖ ^ 5)) • x) x := by
    apply hasGradientAt_iff_hasFDerivAt.mpr
    convert! hp using 1
    ext y
    simp [InnerProductSpace.toDual_apply_apply,
      MathlibExt.Analysis.InnerProductSpace.NormDerivative.reInnerSL_apply, smul_eq_mul]
    field_simp
    ring
  exact hg.gradient

private lemma velocity_second_direction (R : ℝ) (U x v : EuclideanSpace ℝ (Fin 3))
    (hx : x ≠ 0) :
    iteratedFDeriv ℝ 2 (velocity R U) x ![v, v] =
      ((-9 * R / (4 * ‖x‖ ^ 5) - 15 * R ^ 3 / (4 * ‖x‖ ^ 7)) * (inner ℝ x v) ^ 2 +
        (3 * R / (4 * ‖x‖ ^ 3) + 3 * R ^ 3 / (4 * ‖x‖ ^ 5)) * inner ℝ v v) • U +
      ((2 * (9 * R / (4 * ‖x‖ ^ 5) - 15 * R ^ 3 / (4 * ‖x‖ ^ 7))) *
          inner ℝ U v * inner ℝ x v +
        (-45 * R / (4 * ‖x‖ ^ 7) + 105 * R ^ 3 / (4 * ‖x‖ ^ 9)) *
          inner ℝ U x * (inner ℝ x v) ^ 2 +
        (9 * R / (4 * ‖x‖ ^ 5) - 15 * R ^ 3 / (4 * ‖x‖ ^ 7)) *
          inner ℝ U x * inner ℝ v v) • x +
      (2 * (-3 * R / (4 * ‖x‖ ^ 3) + 3 * R ^ 3 / (4 * ‖x‖ ^ 5)) * inner ℝ U v +
        2 * (9 * R / (4 * ‖x‖ ^ 5) - 15 * R ^ 3 / (4 * ‖x‖ ^ 7)) *
          inner ℝ U x * inner ℝ x v) • v := by
  have h0 : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have h3 := inv_norm_pow_derivative 2 x hx
  have h5 := inv_norm_pow_derivative 4 x hx
  have h7 := inv_norm_pow_derivative 6 x hx
  have hb := (h3.const_mul (-3 * R / 4)).add (h5.const_mul (3 * R ^ 3 / 4))
  have hc := (h3.const_mul (3 * R / 4)).add (h5.const_mul (3 * R ^ 3 / 4))
  have hd := (h5.const_mul (9 * R / 4)).sub (h7.const_mul (15 * R ^ 3 / 4))
  have hv := (innerSL ℝ v).hasFDerivAt (x := x)
  have hU := (innerSL ℝ U).hasFDerivAt (x := x)
  have ht := ((hc.mul hv).smul_const U).add
    ((hb.mul_const (inner ℝ U v)).smul (hasFDerivAt_id x)) |>.add
    ((hb.mul hU).smul_const v) |>.add
    (((hd.mul hU).mul hv).smul (hasFDerivAt_id x))
  have he : (fun y => fderiv ℝ (velocity R U) y v) =ᶠ[𝓝 x]
      (fun y =>
        (((3 * R / 4) * (‖y‖ ^ 3)⁻¹ + (3 * R ^ 3 / 4) * (‖y‖ ^ 5)⁻¹) * inner ℝ v y) • U +
        (((-3 * R / 4) * (‖y‖ ^ 3)⁻¹ + (3 * R ^ 3 / 4) * (‖y‖ ^ 5)⁻¹) * inner ℝ U v) • y +
        (((-3 * R / 4) * (‖y‖ ^ 3)⁻¹ + (3 * R ^ 3 / 4) * (‖y‖ ^ 5)⁻¹) * inner ℝ U y) • v +
        ((((9 * R / 4) * (‖y‖ ^ 5)⁻¹ - (15 * R ^ 3 / 4) * (‖y‖ ^ 7)⁻¹) *
          inner ℝ U y) * inner ℝ v y) • y) := by
    filter_upwards [eventually_ne_nhds hx] with y hy
    rw [velocity_derivative R U y hy]
    ext i
    simp [velocityDerivative, smul_eq_mul, div_eq_mul_inv, real_inner_comm]
    ring
  have hts := ht.congr_of_eventuallyEq he
  have hu : ContDiffAt ℝ ∞ (velocity R U) x :=
    (velocity_smooth R U).contDiffAt (isOpen_compl_singleton.mem_nhds (by simpa))
  have hdu : DifferentiableAt ℝ (fderiv ℝ (velocity R U)) x :=
    (hu.fderiv_right (m := 1) (by simp)).differentiableAt (by norm_num)
  have heval := congrArg (fun A : EuclideanSpace ℝ (Fin 3) →L[ℝ]
      EuclideanSpace ℝ (Fin 3) => A v) (fderiv_clm_apply hdu (differentiableAt_const (c := v)))
  have he2 : iteratedFDeriv ℝ 2 (velocity R U) x ![v, v] =
      fderiv ℝ (fun y => fderiv ℝ (velocity R U) y v) x v := by
    rw [iteratedFDeriv_two_apply]
    simpa using heval.symm
  rw [he2, hts.fderiv]
  ext i
  simp [smul_eq_mul, real_inner_comm]
  field_simp
  ring

private lemma velocity_laplacian (R : ℝ) (U x : EuclideanSpace ℝ (Fin 3)) (hx : x ≠ 0) :
    Laplacian.laplacian (velocity R U) x =
      -(3 * R / (2 * ‖x‖ ^ 3)) • U + (9 * R * inner ℝ U x / (2 * ‖x‖ ^ 5)) • x := by
  have h0 : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  let A := -9 * R / (4 * ‖x‖ ^ 5) - 15 * R ^ 3 / (4 * ‖x‖ ^ 7)
  let B := -3 * R / (4 * ‖x‖ ^ 3) + 3 * R ^ 3 / (4 * ‖x‖ ^ 5)
  let C := 3 * R / (4 * ‖x‖ ^ 3) + 3 * R ^ 3 / (4 * ‖x‖ ^ 5)
  let d := 9 * R / (4 * ‖x‖ ^ 5) - 15 * R ^ 3 / (4 * ‖x‖ ^ 7)
  let e := -45 * R / (4 * ‖x‖ ^ 7) + 105 * R ^ 3 / (4 * ‖x‖ ^ 9)
  have hterm : ∀ i, iteratedFDeriv ℝ 2 (velocity R U) x ![b i, b i] =
      (A * (inner ℝ x (b i)) ^ 2 + C) • U +
      (2 * d * (inner ℝ U (b i) * inner ℝ x (b i)) +
        e * inner ℝ U x * (inner ℝ x (b i)) ^ 2 + d * inner ℝ U x) • x +
      (2 * B) • (inner ℝ U (b i) • b i) +
      (2 * d * inner ℝ U x) • (inner ℝ x (b i) • b i) := by
    intro i
    rw [velocity_second_direction R U x (b i) hx, b.inner_eq_one]
    ext j
    simp [A, B, C, d, e, smul_eq_mul]
    ring
  have hU : ∑ i, inner ℝ U (b i) • b i = U := by
    simpa only [OrthonormalBasis.repr_apply_apply, real_inner_comm] using b.sum_repr U
  have hxsum : ∑ i, inner ℝ x (b i) • b i = x := by
    simpa only [OrthonormalBasis.repr_apply_apply, real_inner_comm] using b.sum_repr x
  have hcross : ∑ i, inner ℝ U (b i) * inner ℝ x (b i) = inner ℝ U x := by
    simpa only [real_inner_comm] using b.sum_inner_mul_inner U x
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis (velocity R U) b]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_smul, ← Finset.smul_sum]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, b.sum_sq_inner_left, hcross, hU, hxsum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ext i
  simp [A, B, C, d, e, smul_eq_mul]
  field_simp
  ring

private lemma velocity_divergence (R : ℝ) (U x : EuclideanSpace ℝ (Fin 3)) (hx : x ≠ 0) :
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 3)) (fderiv ℝ (velocity R U) x).toLinearMap = 0 := by
  have h0 : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  rw [velocity_derivative R U x hx]
  simp [velocityDerivative, LinearMap.trace_smulRight, real_inner_comm]
  field_simp
  ring

private lemma velocity_boundary_derivative {R : ℝ} (hR : 0 < R)
    (U x : EuclideanSpace ℝ (Fin 3)) (hx : ‖x‖ = R) :
    fderiv ℝ (velocity R U) x =
      (innerSL ℝ x).smulRight
        ((3 / (2 * R ^ 2)) • U - (3 * inner ℝ U x / (2 * R ^ 4)) • x) := by
  have hR0 := hR.ne'
  have hx0 : x ≠ 0 := by intro h; simp [h] at hx; linarith
  rw [velocity_derivative R U x hx0]
  ext y i
  simp [velocityDerivative, hx, smul_eq_mul]
  field_simp
  ring

private lemma boundary_traction {R : ℝ} (hR : 0 < R) (μ P : ℝ)
    (U x : EuclideanSpace ℝ (Fin 3)) (hx : ‖x‖ = R) :
    (-(pressure R μ P U x) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) +
      μ • (fderiv ℝ (velocity R U) x +
        ContinuousLinearMap.adjoint (fderiv ℝ (velocity R U) x))) (R⁻¹ • x) =
      -P • (R⁻¹ • x) + (3 * μ / (2 * R)) • U := by
  have hR0 := hR.ne'
  have ha : ContinuousLinearMap.adjoint (fderiv ℝ (velocity R U) x) (R⁻¹ • x) = 0 := by
    apply ext_inner_right ℝ
    intro y
    rw [ContinuousLinearMap.adjoint_inner_left, velocity_boundary_derivative hR U x hx]
    simp [inner_smul_left, inner_smul_right, inner_sub_right, hx, real_inner_comm]
    field_simp
    ring_nf
    simp
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.id_apply, ha, add_zero]
  rw [velocity_boundary_derivative hR U x hx]
  ext i
  simp [pressure, hx, smul_eq_mul]
  field_simp
  ring

private lemma projection_bound (U x : EuclideanSpace ℝ (Fin 3)) :
    ‖(inner ℝ U x / ‖x‖ ^ 2) • x‖ ≤ ‖U‖ := by
  by_cases hx : x = 0
  · simp [hx]
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [norm_smul, Real.norm_eq_abs, abs_div, abs_pow, abs_norm]
  calc
    |inner ℝ U x| / ‖x‖ ^ 2 * ‖x‖ = |inner ℝ U x| / ‖x‖ := by field_simp
    _ ≤ ‖U‖ := (div_le_iff₀ hn).mpr (abs_real_inner_le_norm U x)

private lemma velocity_error_bound (R : ℝ) (U x : EuclideanSpace ℝ (Fin 3)) :
    ‖velocity R U x - U‖ ≤
      (3 * |R| / (4 * ‖x‖)) * (2 * ‖U‖) +
        (|R| ^ 3 / (4 * ‖x‖ ^ 3)) * (4 * ‖U‖) := by
  have hp := projection_bound U x
  have hp3 : ‖(3 * inner ℝ U x / ‖x‖ ^ 2) • x‖ ≤ 3 * ‖U‖ := by
    have he : (3 * inner ℝ U x / ‖x‖ ^ 2) • x =
        (3 : ℝ) • ((inner ℝ U x / ‖x‖ ^ 2) • x) := by
      rw [smul_smul]
      congr 1
      ring
    rw [he, norm_smul]
    simpa using mul_le_mul_of_nonneg_left hp (by norm_num : (0 : ℝ) ≤ 3)
  have hs1 : ‖3 * R / (4 * ‖x‖)‖ = 3 * |R| / (4 * ‖x‖) := by
    norm_num [norm_div, norm_mul, Real.norm_eq_abs]
  have hs2 : ‖R ^ 3 / (4 * ‖x‖ ^ 3)‖ = |R| ^ 3 / (4 * ‖x‖ ^ 3) := by
    norm_num [norm_div, norm_mul, norm_pow, Real.norm_eq_abs]
  have he : velocity R U x - U =
      -((3 * R / (4 * ‖x‖)) • (U + (inner ℝ U x / ‖x‖ ^ 2) • x) +
        (R ^ 3 / (4 * ‖x‖ ^ 3)) • (U - (3 * inner ℝ U x / ‖x‖ ^ 2) • x)) := by
    unfold velocity
    abel
  rw [he, norm_neg]
  calc
    _ ≤ ‖(3 * R / (4 * ‖x‖)) • (U + (inner ℝ U x / ‖x‖ ^ 2) • x)‖ +
        ‖(R ^ 3 / (4 * ‖x‖ ^ 3)) • (U - (3 * inner ℝ U x / ‖x‖ ^ 2) • x)‖ := norm_add_le _ _
    _ ≤ _ := by
      rw [norm_smul, norm_smul, hs1, hs2]
      apply add_le_add
      · apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact (norm_add_le _ _).trans (by linarith)
      · apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact (norm_sub_le _ _).trans (by linarith)

private lemma velocity_limit (R : ℝ) (U : EuclideanSpace ℝ (Fin 3)) :
    Tendsto (velocity R U) (comap (fun x : EuclideanSpace ℝ (Fin 3) => ‖x‖) atTop) (𝓝 U) := by
  have hn : Tendsto (fun x : EuclideanSpace ℝ (Fin 3) => ‖x‖)
      (comap (fun x : EuclideanSpace ℝ (Fin 3) => ‖x‖) atTop) atTop := tendsto_comap
  have hi := tendsto_inv_atTop_zero.comp hn
  have hbound : Tendsto (fun x : EuclideanSpace ℝ (Fin 3) =>
      (3 * |R| / (4 * ‖x‖)) * (2 * ‖U‖) +
        (|R| ^ 3 / (4 * ‖x‖ ^ 3)) * (4 * ‖U‖))
      (comap (fun x : EuclideanSpace ℝ (Fin 3) => ‖x‖) atTop) (𝓝 0) := by
    convert!
      ((hi.const_mul (3 * |R| / 4)).mul_const (2 * ‖U‖)).add
        (((hi.pow 3).const_mul (|R| ^ 3 / 4)).mul_const (4 * ‖U‖)) using 1
    · funext x
      simp [div_eq_mul_inv, mul_inv_rev, ← inv_pow]
      ring
    · simp
  exact tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero (fun x => norm_nonneg _) (velocity_error_bound R U) hbound)

private lemma dipole_bound (C : ℝ) (U x : EuclideanSpace ℝ (Fin 3)) :
    ‖C * (inner ℝ U x / ‖x‖ ^ 3)‖ ≤ |C| * ‖U‖ / ‖x‖ ^ 2 := by
  by_cases hx : x = 0
  · simp [hx]
  have h0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [norm_mul, norm_div]
  simp only [Real.norm_eq_abs, abs_pow, abs_norm]
  calc
    _ ≤ |C| * (‖U‖ * ‖x‖ / ‖x‖ ^ 3) := by
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg C)
      exact div_le_div_of_nonneg_right (abs_real_inner_le_norm U x) (by positivity)
    _ = _ := by field_simp

private lemma pressure_limit (R μ P : ℝ) (hμ : 0 < μ) (U : EuclideanSpace ℝ (Fin 3)) :
    Tendsto (pressure R μ P U)
      (comap (fun x : EuclideanSpace ℝ (Fin 3) => ‖x‖) atTop) (𝓝 P) := by
  have hn : Tendsto (fun x : EuclideanSpace ℝ (Fin 3) => ‖x‖)
      (comap (fun x : EuclideanSpace ℝ (Fin 3) => ‖x‖) atTop) atTop := tendsto_comap
  have hi := tendsto_inv_atTop_zero.comp hn
  have hb : ∀ x : EuclideanSpace ℝ (Fin 3), ‖pressure R μ P U x - P‖ ≤
      (3 * μ * |R| / 2) * ‖U‖ / ‖x‖ ^ 2 := by
    intro x
    simpa [pressure, abs_div, abs_mul, abs_of_pos hμ] using dipole_bound (3 * μ * R / 2) U x
  have hl : Tendsto (fun x : EuclideanSpace ℝ (Fin 3) =>
      (3 * μ * |R| / 2) * ‖U‖ / ‖x‖ ^ 2)
      (comap (fun x : EuclideanSpace ℝ (Fin 3) => ‖x‖) atTop) (𝓝 0) := by
    simpa [div_eq_mul_inv, ← inv_pow] using (hi.pow 2).const_mul ((3 * μ * |R| / 2) * ‖U‖)
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun x => norm_nonneg _) hb hl)

private def antipode (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨-y.1, by simpa only [Metric.mem_sphere, dist_zero_right, norm_neg] using y.2⟩

private lemma antipode_involutive : Function.Involutive antipode := by
  intro y
  apply Subtype.ext
  simp [antipode]

open scoped Pointwise in
private lemma sphere_integral_zero :
    (∫ y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      (y : EuclideanSpace ℝ (Fin 3))
      ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere) = 0 := by
  have hc : Continuous antipode := continuous_subtype_val.neg.subtype_mk _
  have hcone : ∀ s : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      Neg.neg ⁻¹' (Set.Ioo (0 : ℝ) 1 • (Subtype.val '' s)) =
        Set.Ioo (0 : ℝ) 1 • (Subtype.val '' (antipode ⁻¹' s)) := by
    intro s
    ext z
    change -z ∈ Set.image2 (fun r v => r • v) (Set.Ioo (0 : ℝ) 1) (Subtype.val '' s) ↔
      z ∈ Set.image2 (fun r v => r • v) (Set.Ioo (0 : ℝ) 1) (Subtype.val '' (antipode ⁻¹' s))
    simp only [Set.mem_image2, Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨r, hr, _, ⟨y, hy, rfl⟩, h⟩
      refine ⟨r, hr, -(y : EuclideanSpace ℝ (Fin 3)), ⟨antipode y, ?_, rfl⟩, ?_⟩
      · simpa only [antipode_involutive y] using hy
      · simpa using congrArg Neg.neg h
    · rintro ⟨r, hr, _, ⟨y, hy, rfl⟩, h⟩
      refine ⟨r, hr, -(y : EuclideanSpace ℝ (Fin 3)), ⟨antipode y, hy, rfl⟩, ?_⟩
      simpa using congrArg Neg.neg h
  have hm : MeasurePreserving antipode
      (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere
      (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere := by
    refine ⟨hc.measurable, ?_⟩
    apply Measure.ext
    intro s hs
    rw [Measure.map_apply hc.measurable hs, Measure.toSphere_apply' _ (hc.measurable hs),
      Measure.toSphere_apply' _ hs, ← hcone s]
    rw [Measure.measure_preimage_neg]
  have hi := hm.integral_comp (hc.measurableEmbedding antipode_involutive.injective)
    (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => (y : EuclideanSpace ℝ (Fin 3)))
  change (∫ y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      -(y : EuclideanSpace ℝ (Fin 3))
      ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere) = _ at hi
  rw [integral_neg] at hi
  ext i
  have h := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v i) hi
  simp only [PiLp.neg_apply] at h
  simp only [PiLp.zero_apply]
  linarith

private lemma sphere_coe_integrable :
    Integrable (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
      (y : EuclideanSpace ℝ (Fin 3))) (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere := by
  apply Integrable.of_bound continuous_subtype_val.aestronglyMeasurable 1
  filter_upwards with y
  exact le_of_eq (by simpa only [Metric.mem_sphere, dist_zero_right] using y.2)

private lemma sphere_area :
    (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.real Set.univ = 4 * Real.pi := by
  rw [Measure.toSphere_real_apply_univ]
  norm_num [measureReal_def, EuclideanSpace.volume_ball_fin_three]
  rw [ENNReal.toReal_ofReal (by positivity)]
  ring

private lemma integrate_boundary {R : ℝ} (hR : 0 < R) (μ P : ℝ)
    (U : EuclideanSpace ℝ (Fin 3)) (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (hf : ∀ x, ‖x‖ = R → f x = -P • (R⁻¹ • x) + (3 * μ / (2 * R)) • U) :
    let dA : Measure (EuclideanSpace ℝ (Fin 3)) := ENNReal.ofReal (R ^ 2) • Measure.map
      (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
        R • (y : EuclideanSpace ℝ (Fin 3)))
      (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere
    Integrable f dA ∧ (∫ x, f x ∂dA) = (6 * Real.pi * μ * R) • U := by
  let g : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3) :=
    fun y => R • (y : EuclideanSpace ℝ (Fin 3))
  have hR0 := hR.ne'
  have hg : MeasurableEmbedding g :=
    (continuous_subtype_val.const_smul R).measurableEmbedding (by
      intro y z h
      apply Subtype.ext
      have he := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => R⁻¹ • v) h
      simpa [g, smul_smul, hR0] using he)
  have he : f ∘ g = fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
      -P • (y : EuclideanSpace ℝ (Fin 3)) + (3 * μ / (2 * R)) • U := by
    funext y
    have hy : ‖(y : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
      simpa only [Metric.mem_sphere, dist_zero_right] using y.2
    rw [Function.comp_apply, hf (g y) (by simp [g, norm_smul, abs_of_pos hR, hy])]
    simp [g, smul_smul, hR0]
  have hi : Integrable (f ∘ g) (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere := by
    rw [he]
    exact (sphere_coe_integrable.smul (-P)).add (integrable_const _)
  refine ⟨(hg.integrable_map_iff.mpr hi).smul_measure (by simp), ?_⟩
  rw [integral_smul_measure, hg.integral_map]
  change (ENNReal.ofReal (R ^ 2)).toReal •
    (∫ y, (f ∘ g) y ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere) = _
  rw [he]
  dsimp only
  have hadd := integral_add
    (f := fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
      -P • (y : EuclideanSpace ℝ (Fin 3)))
    (g := fun _ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => (3 * μ / (2 * R)) • U)
    (sphere_coe_integrable.smul (-P)) (integrable_const _)
  rw [hadd,
    integral_smul, sphere_integral_zero, smul_zero, zero_add, integral_const, sphere_area,
    ENNReal.toReal_ofReal (sq_nonneg R), smul_smul, smul_smul]
  congr 1
  field_simp
  ring

/-- The explicit steady Stokes velocity `u` and pressure `p` for a fixed sphere of radius `R > 0`,
viscosity `μ > 0`, ambient pressure `P_infty`, and arbitrary oncoming velocity `U` have these
properties:

1. Both fields are smooth on the punctured Euclidean space. On `D = {x | R < ‖x‖}` they satisfy
   `μ • Δ u = gradient p` and zero divergence, expressed as the trace of `fderiv ℝ u`.
2. The velocity vanishes on `‖x‖ = R`. Along the filter where `‖x‖` tends to infinity, `u` tends
   to `U` and `p` tends to `P_infty`.
3. The Newtonian stress `σ = -p I + μ (Du + Duᵀ)` gives traction
   `σ x (n x) = -P_infty • n x + (3 * μ / (2 * R)) • U` on the sphere, with `n x = R⁻¹ • x`
   pointing from the sphere into the fluid. Here `Du` is the full Fréchet derivative of the
   explicit velocity, and its real adjoint is the transpose.
4. This traction is integrable for the surface area measure `dA`, and its integral is
   `(6 * Real.pi * μ * R) • U`.

The area measure `dA` is `R²` times the pushforward of the standard unit-sphere measure
`volume.toSphere` under dilation by `R`.

Source: D. Tong, *Fluid Mechanics*, University of Cambridge lecture notes, Sections 3.4–3.4.1,
Eqs. (3.26)–(3.27), stress tensor (3.5), pp. 77–83,
https://www.damtp.cam.ac.uk/user/tong/fluids/fluids.pdf. -/
public theorem stokes_flow_past_sphere {R μ P_infty : ℝ} (hR : 0 < R) (hμ : 0 < μ)
    (U : EuclideanSpace ℝ (Fin 3)) :
    let D : Set (EuclideanSpace ℝ (Fin 3)) := {x | R < ‖x‖}
    let u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun x =>
      U - (3 * R / (4 * ‖x‖)) • (U + (inner ℝ U x / ‖x‖ ^ 2) • x) -
        (R ^ 3 / (4 * ‖x‖ ^ 3)) • (U - (3 * inner ℝ U x / ‖x‖ ^ 2) • x)
    let p : EuclideanSpace ℝ (Fin 3) → ℝ := fun x =>
      P_infty - (3 * μ * R / 2) * (inner ℝ U x / ‖x‖ ^ 3)
    let σ : EuclideanSpace ℝ (Fin 3) →
        EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) := fun x =>
      -(p x) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) +
        μ • (fderiv ℝ u x + ContinuousLinearMap.adjoint (fderiv ℝ u x))
    let n : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun x => R⁻¹ • x
    let dA : Measure (EuclideanSpace ℝ (Fin 3)) :=
      ENNReal.ofReal (R ^ 2) • Measure.map
        (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
          R • (y : EuclideanSpace ℝ (Fin 3)))
        (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere
    ContDiffOn ℝ ∞ u ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) ∧
    ContDiffOn ℝ ∞ p ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) ∧
    (∀ x ∈ D, μ • Laplacian.laplacian u x = gradient p x ∧
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 3)) (fderiv ℝ u x).toLinearMap = 0) ∧
    (∀ x, ‖x‖ = R → u x = 0) ∧
    Tendsto u (comap (fun x : EuclideanSpace ℝ (Fin 3) => ‖x‖) atTop) (𝓝 U) ∧
    Tendsto p (comap (fun x : EuclideanSpace ℝ (Fin 3) => ‖x‖) atTop) (𝓝 P_infty) ∧
    (∀ x, ‖x‖ = R → σ x (n x) = -P_infty • n x + (3 * μ / (2 * R)) • U) ∧
    Integrable (fun x => σ x (n x)) dA ∧
    (∫ x, σ x (n x) ∂dA) = (6 * Real.pi * μ * R) • U
 := by
  change ContDiffOn ℝ ∞ (velocity R U) {0}ᶜ ∧
    ContDiffOn ℝ ∞ (pressure R μ P_infty U) {0}ᶜ ∧ _
  refine ⟨velocity_smooth R U, pressure_smooth R μ P_infty U, ?_,
    velocity_boundary hR U, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have hx0 : x ≠ 0 := by
      intro he
      simp only [he, norm_zero, Set.mem_ofPred_eq] at hx
      linarith
    refine ⟨?_, velocity_divergence R U x hx0⟩
    change μ • Laplacian.laplacian (velocity R U) x = gradient (pressure R μ P_infty U) x
    rw [velocity_laplacian R U x hx0, pressure_gradient R μ P_infty U x hx0]
    ext i
    simp [smul_eq_mul]
    ring
  · exact velocity_limit R U
  · exact pressure_limit R μ P_infty hμ U
  · exact fun x hx => boundary_traction hR μ P_infty U x hx
  · exact (integrate_boundary hR μ P_infty U _
      (fun x hx => boundary_traction hR μ P_infty U x hx)).1
  · exact (integrate_boundary hR μ P_infty U _
      (fun x hx => boundary_traction hR μ P_infty U x hx)).2

end MathlibExt.Physics
