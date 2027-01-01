/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PartitionCongruences.PrimeCusps
public import MathlibExt.NumberTheory.PartitionCongruences.EulerFactors
public import MathlibExt.NumberTheory.ModularForms.EisensteinTwoGamma0
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.Transform
import Mathlib.Tactic

/-!
# Fricke transforms of the generators

The eta ratio is inverted by the Fricke substitution, with an extra
factor from the square root of the level. At level eleven the weight-two
eta product and Eisenstein difference both have Fricke sign minus one.
-/

open Complex hiding eta
open UpperHalfPlane hiding I
open ModularForm ModularGroup EisensteinSeries Matrix
open scoped Manifold MatrixGroups Real

namespace MathlibExt.PartitionCongruences

variable {p : ℕ}

private theorem scaled_im (hp : p ≠ 0) (z : ℍ) : 0 < ((p : ℂ) * z).im := by
  simpa using mul_pos (show (0 : ℝ) < p by positivity) z.im_pos

/-- Multiplying the Fricke argument by the nonzero level gives ordinary inversion. -/
public theorem level_fricke (hp : p ≠ 0) (z : ℍ) :
    (p : ℂ) * frickeArg p z = -1 / (z : ℂ) := by
  rw [fricke_matrix hp, coe_frickeGL_smul]
  have h : (p : ℂ) ≠ 0 := by exact_mod_cast hp
  field_simp

/-- The diagonal Hecke matrix at a positive level sends the Fricke
argument to the ordinary inversion of the original argument. -/
public theorem diagonal_fricke (hp : p ≠ 0) (z : ℍ) :
    heckeDiagMatrix p • frickeArg p z = S • z := by
  apply UpperHalfPlane.ext
  rw [coe_heckeDiagMatrix_smul hp, level_fricke hp, modular_S_smul]
  simp [neg_div]

namespace Eta

/-- At nonzero level the eta quotient has no zeros on the upper half-plane. -/
public theorem quotient_ne (hp : p ≠ 0) (z : ℍ) : quotient p z ≠ 0 :=
  div_ne_zero (eta_ne_zero (scaled_im hp z)) (eta_ne_zero z.2)

private theorem scaled_md (hp : p ≠ 0) : MDiff (fun z : ℍ ↦ eta (p * (z : ℂ))) := by
  intro z
  exact (differentiableAt_eta_of_mem_upperHalfPlaneSet (scaled_im hp z)).mdifferentiableAt.comp
    z ((mdifferentiable_const.mul mdifferentiable_coe) z)

/-- At nonzero level the eta quotient is holomorphic on the upper half-plane. -/
public theorem quotient_md (hp : p ≠ 0) : MDiff (quotient p) := by
  have hd : MDiff (fun z : ℍ ↦ eta z) := fun z ↦
    (differentiableAt_eta_of_mem_upperHalfPlaneSet z.2).mdifferentiableAt.comp z
      (mdifferentiable_coe z)
  exact (scaled_md hp).div hd fun z ↦ eta_ne_zero z.2

/-- The level eleven eta product never vanishes on the upper half-plane. -/
public theorem product_ne (z : ℍ) : product z ≠ 0 := by
  have h := eta_ne_zero (scaled_im (p := 11) (by decide) z)
  push_cast at h
  exact mul_ne_zero (pow_ne_zero _ (eta_ne_zero z.2)) (pow_ne_zero _ h)

/-- The level eleven eta product is holomorphic on the upper half-plane. -/
public theorem product_md : MDiff product := by
  have hd : MDiff (fun z : ℍ ↦ eta z) := fun z ↦
    (differentiableAt_eta_of_mem_upperHalfPlaneSet z.2).mdifferentiableAt.comp z
      (mdifferentiable_coe z)
  have hm := scaled_md (p := 11) (by decide)
  push_cast at hm
  exact (hd.pow 2).mul (hm.pow 2)

/-- For a natural number times an upper half-plane argument, the
principal square root splits into the product of square roots. -/
public theorem sqrt_level (p : ℕ) (z : ℍ) : sqrt (p * (z : ℂ)) = sqrt p * sqrt (z : ℂ) := by
  apply mul_cpow
  have ha : arg p = 0 := by
    rw [← ofReal_natCast]
    exact arg_ofReal_of_nonneg (Nat.cast_nonneg _)
  rw [ha, zero_add]
  exact arg_mem_Ioc _

/-- At nonzero level the eta ratio at the Fricke argument is the
reciprocal of the original ratio times the inverse square root
of the level, in the displayed product identity. -/
public theorem quotient_fricke (hp : p ≠ 0) (z : ℍ) :
    sqrt p * quotient p (frickeArg p z) * quotient p z = 1 := by
  have hs := sqrt_level p z
  rw [quotient, quotient, level_fricke hp, fricke_matrix hp, coe_frickeGL_smul]
  have hz := eta_comp_eq_csqrt_I_inv (show (z : ℂ) ∈ upperHalfPlaneSet from z.2)
  have hw := eta_comp_eq_csqrt_I_inv (show (p : ℂ) * z ∈ upperHalfPlaneSet from scaled_im hp z)
  simp only [Function.comp_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul] at hz hw
  rw [hz, hw, hs]
  have h1 : sqrt p ≠ 0 := by simp [Complex.sqrt, hp]
  have h2 : sqrt (z : ℂ) ≠ 0 := by simp [Complex.sqrt, z.ne_zero]
  have h3 : sqrt I ≠ 0 := by simp [Complex.sqrt]
  have h4 := eta_ne_zero z.2
  have h5 := eta_ne_zero (scaled_im hp z)
  field_simp

/-- At level `p²` with `p ≠ 0` the factor in the inversion law for
the eta quotient is `1/p`. -/
public theorem square_fricke (hp : p ≠ 0) (z : ℍ) :
    (p : ℂ) * quotient (p ^ 2) (frickeArg (p ^ 2) z) * quotient (p ^ 2) z = 1 := by
  have h := quotient_fricke (pow_ne_zero 2 hp) z
  have hs : sqrt (↑(p ^ 2) : ℂ) = p := by
    rw [Nat.cast_pow, Complex.sqrt, pow_cpow_ofNat_inv]
    all_goals
      have ha : arg p = 0 := by
        rw [← ofReal_natCast]
        exact arg_ofReal_of_nonneg (Nat.cast_nonneg _)
      rw [ha]
      linarith [Real.pi_pos]
  rwa [hs] at h

/-- The level eleven eta product at the Fricke argument equals the
original product times `-11z²`. -/
public theorem product_fricke (z : ℍ) :
    product (frickeArg 11 z) = -11 * (z : ℂ) ^ 2 * product z := by
  have hl := level_fricke (p := 11) (by decide) z
  have hf : (frickeArg 11 z : ℂ) = -1 / ((↑(11 : ℕ) : ℂ) * z) := by
    rw [fricke_matrix (by decide), coe_frickeGL_smul]
  have hi := scaled_im (p := 11) (by decide) z
  push_cast at hl hf hi
  have hz := eta_comp_eq_csqrt_I_inv (show (z : ℂ) ∈ upperHalfPlaneSet from z.2)
  have hw := eta_comp_eq_csqrt_I_inv (show 11 * (z : ℂ) ∈ upperHalfPlaneSet from hi)
  simp only [Function.comp_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul] at hz hw
  rw [product, product, hl, hf, hz, hw]
  simp only [mul_pow, inv_pow, Complex.sqrt, cpow_ofNat_inv_pow]
  rw [show I⁻¹ = -I by simp]
  ring_nf
  simp [I_sq]

end Eta

private theorem e2_inversion (z : ℍ) :
    E2 (S • z) = (E2 z - 1 / (2 * riemannZeta 2) * (2 * π * I / z)) * (z : ℂ) ^ 2 := by
  have h := congrFun (E2_slash_action S) z
  rw [SL_slash_apply, denom_S, _root_.zpow_neg, _root_.zpow_ofNat, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, D2_S] at h
  rw [← h, inv_mul_cancel_right₀ (pow_ne_zero 2 z.ne_zero)]

/-- For any nonzero level `p` the weight-two Eisenstein difference
`p E₂(pz) - E₂(z)` at the Fricke argument is `-pz²` times its value at
`z`. The anomalous terms in `EisensteinSeries.E2_slash_action` cancel. -/
public theorem eisenstein_fricke (p : ℕ) [NeZero p] (z : ℍ) :
    eisensteinTwoGamma0 p (frickeArg p z) =
      -(p : ℂ) * (z : ℂ) ^ 2 * eisensteinTwoGamma0 p z := by
  rw [eisensteinTwoGamma0_apply, eisensteinTwoGamma0_apply, diagonal_fricke (NeZero.ne p),
    frickeArg, e2_inversion, e2_inversion, coe_heckeDiagMatrix_smul (NeZero.ne p)]
  have hp : (p : ℂ) ≠ 0 := NeZero.ne _
  have hz := z.ne_zero
  field_simp
  ring

end MathlibExt.PartitionCongruences
