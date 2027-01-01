/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal.HermitianForms
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars

/-!
# Holomorphic automorphisms of the unit ball

The involutive automorphism `moebius a` of the unit ball of `ℂⁿ` which exchanges `0` and `a`, for
`‖a‖ < 1`. It preserves the open ball, the closed ball and the sphere, and it is holomorphic near
the closed ball.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal

local notation "En" => KahlerClassGeometry.Coordinates

open Complex Set
open scoped ContDiff Topology ComplexConjugate

variable {n : ℕ}

-- The factor `√(1 - ‖a‖ ^ 2)` in the definition of `moebius a`.
def moebiusFactor (a : En n) : ℝ := Real.sqrt (1 - ‖a‖ ^ 2)

-- The map `z ↦ (1 - ⟪a, z⟫)⁻¹ • ((1 - ⟪a, z⟫ / (1 + s)) • a - s • z)` of `ℂⁿ`, where
-- `s = √(1 - ‖a‖ ^ 2)`. For `‖a‖ < 1` it is an involutive holomorphic automorphism of the unit ball
-- which exchanges `0` and `a`.
def moebius (a z : En n) : En n :=
  (1 - inner ℂ a z)⁻¹ •
    ((1 - inner ℂ a z / (1 + (moebiusFactor a : ℂ))) • a - (moebiusFactor a : ℂ) • z)

private theorem moebiusFactor_pos {a : En n} (ha : ‖a‖ < 1) : 0 < moebiusFactor a :=
  Real.sqrt_pos.mpr (by nlinarith [norm_nonneg a])

private theorem moebiusFactor_sq {a : En n} (ha : ‖a‖ < 1) : moebiusFactor a ^ 2 = 1 - ‖a‖ ^ 2 :=
  Real.sq_sqrt (by nlinarith [norm_nonneg a])

private theorem one_add_moebiusFactor_ne {a : En n} : (1 + (moebiusFactor a : ℂ)) ≠ 0 := by
  have h : (0 : ℝ) < 1 + moebiusFactor a := by
    have := Real.sqrt_nonneg (1 - ‖a‖ ^ 2)
    unfold moebiusFactor; linarith
  exact_mod_cast h.ne'

theorem moebius_denom {a z : En n} (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) : 1 - inner ℂ a z ≠ 0 := by
  intro h
  have h1 : inner ℂ a z = 1 := (sub_eq_zero.mp h).symm
  have h2 := norm_inner_le_norm (𝕜 := ℂ) a z
  rw [h1, norm_one] at h2
  nlinarith [norm_nonneg a, norm_nonneg z]

private theorem inner_self_eq_moebiusFactor {a : En n} (ha : ‖a‖ < 1) :
    inner ℂ a a = 1 - (moebiusFactor a : ℂ) ^ 2 := by
  rw [inner_self_eq_norm_sq_to_K]
  have h := moebiusFactor_sq ha
  have h2 : ‖a‖ ^ 2 = 1 - moebiusFactor a ^ 2 := by linarith
  have h3 : ((‖a‖ ^ 2 : ℝ) : ℂ) = ((1 - moebiusFactor a ^ 2 : ℝ) : ℂ) := by rw [h2]
  push_cast at h3
  exact h3

theorem moebius_zero (a : En n) : moebius a 0 = a := by simp [moebius]

theorem moebius_self {a : En n} (ha : ‖a‖ < 1) : moebius a a = 0 := by
  have h1 : (1 - inner ℂ a a / (1 + (moebiusFactor a : ℂ))) = moebiusFactor a := by
    rw [inner_self_eq_moebiusFactor ha]
    have := one_add_moebiusFactor_ne (a := a)
    field_simp
    ring
  rw [moebius, h1, sub_self, smul_zero]

private theorem inner_moebius {a z : En n} (ha : ‖a‖ < 1) (h : 1 - inner ℂ a z ≠ 0) :
    1 - inner ℂ a (moebius a z) = (moebiusFactor a : ℂ) ^ 2 / (1 - inner ℂ a z) := by
  have := one_add_moebiusFactor_ne (a := a)
  rw [moebius, inner_smul_right, inner_sub_right, inner_smul_right, inner_smul_right,
    inner_self_eq_moebiusFactor ha]
  field_simp
  ring

theorem moebius_moebius {a z : En n} (ha : ‖a‖ < 1) (h : 1 - inner ℂ a z ≠ 0) :
    moebius a (moebius a z) = z := by
  have hs : (moebiusFactor a : ℂ) ≠ 0 := by exact_mod_cast (moebiusFactor_pos ha).ne'
  have h1 := one_add_moebiusFactor_ne (a := a)
  have h2 := inner_moebius ha h
  have h3 : inner ℂ a (moebius a z) = 1 - (moebiusFactor a : ℂ) ^ 2 / (1 - inner ℂ a z) := by
    rw [← h2]; ring
  set α := inner ℂ a z with hα
  set s : ℂ := (moebiusFactor a : ℂ) with hsd
  have h4 : moebius a (moebius a z) = (s ^ 2 / (1 - α))⁻¹ •
      ((1 - (1 - s ^ 2 / (1 - α)) / (1 + s)) • a -
        s • ((1 - α)⁻¹ • ((1 - α / (1 + s)) • a - s • z))) := by
    rw [moebius, h2, h3]
    rfl
  rw [h4]
  have h5 : (s ^ 2 / (1 - α))⁻¹ • ((1 - (1 - s ^ 2 / (1 - α)) / (1 + s)) • a -
        s • ((1 - α)⁻¹ • ((1 - α / (1 + s)) • a - s • z))) =
      ((s ^ 2 / (1 - α))⁻¹ * ((1 - (1 - s ^ 2 / (1 - α)) / (1 + s)) -
        s * ((1 - α)⁻¹ * (1 - α / (1 + s))))) • a +
      ((s ^ 2 / (1 - α))⁻¹ * (s * ((1 - α)⁻¹ * s))) • z := by module
  rw [h5]
  have h6 : (1 - (1 - s ^ 2 / (1 - α)) / (1 + s)) - s * ((1 - α)⁻¹ * (1 - α / (1 + s))) = 0 := by
    field_simp
    ring
  have h7 : (s ^ 2 / (1 - α))⁻¹ * (s * ((1 - α)⁻¹ * s)) = 1 := by
    field_simp
  rw [h6, h7, mul_zero, zero_smul, zero_add, one_smul]

private theorem moebius_norm {a z : En n} (ha : ‖a‖ < 1) (h : 1 - inner ℂ a z ≠ 0) :
    1 - ‖moebius a z‖ ^ 2 = moebiusFactor a ^ 2 * (1 - ‖z‖ ^ 2) / ‖1 - inner ℂ a z‖ ^ 2 := by
  have hs0 := moebiusFactor_pos ha
  have h0 : 0 < ‖1 - inner ℂ a z‖ ^ 2 := by positivity
  set α := inner ℂ a z with hα
  set s := moebiusFactor a with hs
  have hs1 : (0 : ℝ) < 1 + s := by linarith
  have ha2 : ‖a‖ ^ 2 = 1 - s ^ 2 := by have := moebiusFactor_sq ha; linarith
  have h1 : ‖moebius a z‖ ^ 2 = ‖(1 - α / (1 + (s : ℂ))) • a - (s : ℂ) • z‖ ^ 2 / ‖1 - α‖ ^ 2 := by
    rw [moebius, norm_smul, norm_inv, mul_pow, inv_pow]; ring
  have h2 : (1 - α / (1 + (s : ℂ))) = ((1 + s : ℝ) : ℂ)⁻¹ * ((1 + s : ℝ) - α) := by
    have : ((1 + s : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hs1.ne'
    push_cast at this ⊢
    field_simp
  have h3 : ‖(1 - α / (1 + (s : ℂ))) • a - (s : ℂ) • z‖ ^ 2 =
      ‖1 - α‖ ^ 2 - s ^ 2 * (1 - ‖z‖ ^ 2) := by
    rw [@norm_sub_sq ℂ, norm_smul, norm_smul, mul_pow, mul_pow, ha2, inner_smul_left,
      inner_smul_right, ← hα, h2]
    have e1 : ‖((1 + s : ℝ) : ℂ)⁻¹ * ((1 + s : ℝ) - α)‖ ^ 2 =
        (1 + s)⁻¹ ^ 2 * ((1 + s - α.re) ^ 2 + α.im ^ 2) := by
      rw [norm_mul, mul_pow, norm_inv, Complex.norm_real, Real.norm_of_nonneg hs1.le,
        ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    have e2 : ‖(1 : ℂ) - α‖ ^ 2 = (1 - α.re) ^ 2 + α.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
    have e3 : ‖(s : ℂ)‖ ^ 2 = s ^ 2 := by
      rw [Complex.norm_real, Real.norm_of_nonneg hs0.le]
    have e4 :
        RCLike.re ((starRingEnd ℂ) (((1 + s : ℝ) : ℂ)⁻¹ * ((1 + s : ℝ) - α)) * ((s : ℂ) * α)) =
          (1 + s)⁻¹ * s * ((1 + s - α.re) * α.re - α.im ^ 2) := by
      have h4 : (starRingEnd ℂ) (((1 + s : ℝ) : ℂ)⁻¹ * ((1 + s : ℝ) - α)) =
          ((1 + s : ℝ) : ℂ)⁻¹ * (((1 + s : ℝ) : ℂ) - (starRingEnd ℂ) α) := by
        rw [map_mul (starRingEnd ℂ), map_inv₀ (starRingEnd ℂ), Complex.conj_ofReal,
          map_sub (starRingEnd ℂ), Complex.conj_ofReal]
      have : (((1 + s : ℝ) : ℂ)⁻¹ * (((1 + s : ℝ) : ℂ) - (starRingEnd ℂ) α) * ((s : ℂ) * α)) =
          (((1 + s)⁻¹ * s : ℝ) : ℂ) * ((((1 + s : ℝ) : ℂ) - (starRingEnd ℂ) α) * α) := by
        push_cast; ring
      rw [h4, this]
      change (_ : ℂ).re = _
      rw [Complex.re_ofReal_mul]
      congr 1
      simp only [Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
      ring
    rw [e1, e2, e3, e4]
    field_simp
    ring
  rw [h1, h3]
  field_simp
  ring

theorem moebius_ball {a z : En n} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) : ‖moebius a z‖ < 1 := by
  have hd := moebius_denom ha hz.le
  have h := moebius_norm ha hd
  have h1 : 0 < moebiusFactor a ^ 2 * (1 - ‖z‖ ^ 2) / ‖1 - inner ℂ a z‖ ^ 2 := by
    have := moebiusFactor_pos ha
    have h2 : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
    positivity
  rw [← h] at h1
  nlinarith [norm_nonneg (moebius a z)]

theorem moebius_closedBall {a z : En n} (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) : ‖moebius a z‖ ≤ 1 := by
  have hd := moebius_denom ha hz
  have h := moebius_norm ha hd
  have h1 : 0 ≤ moebiusFactor a ^ 2 * (1 - ‖z‖ ^ 2) / ‖1 - inner ℂ a z‖ ^ 2 := by
    have h2 : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
    positivity
  rw [← h] at h1
  nlinarith [norm_nonneg (moebius a z)]

theorem moebius_sphere {a z : En n} (ha : ‖a‖ < 1) (hz : ‖z‖ = 1) : ‖moebius a z‖ = 1 := by
  have hd := moebius_denom ha hz.le
  have h := moebius_norm ha hd
  rw [hz] at h
  simp only [one_pow, sub_self, mul_zero, zero_div] at h
  have h1 : ‖moebius a z‖ ^ 2 = 1 := by linarith
  nlinarith [norm_nonneg (moebius a z)]

theorem moebius_holo {a z : En n} (h : 1 - inner ℂ a z ≠ 0) : ContDiffAt ℂ ∞ (moebius a) z := by
  have h1 : ContDiffAt ℂ ∞ (fun z ↦ inner ℂ a z) z := (innerSL ℂ a).contDiff.contDiffAt
  refine ((contDiffAt_const.sub h1).inv h).smul ?_
  exact ((contDiffAt_const.sub (h1.div_const _)).smul contDiffAt_const).sub
    (contDiffAt_id.const_smul _)

theorem moebius_smooth {a z : En n} (ha : ‖a‖ < 1) (h : 1 - inner ℂ a z ≠ 0) :
    ContDiffAt ℝ ∞ (fun y : En n × En n ↦ moebius y.1 y.2) (a, z) := by
  have h1 : ContDiffAt ℝ ∞ (fun y : En n × En n ↦ inner ℂ y.1 y.2) (a, z) :=
    contDiffAt_fst.inner ℂ contDiffAt_snd
  have h2 : ContDiffAt ℝ ∞ (fun y : En n × En n ↦ moebiusFactor y.1) (a, z) := by
    have h3 : ContDiffAt ℝ ∞ (fun y : En n × En n ↦ 1 - ‖y.1‖ ^ 2) (a, z) :=
      contDiffAt_const.sub (contDiffAt_fst.norm_sq ℝ)
    exact h3.sqrt (by simp only; nlinarith [norm_nonneg a])
  have h3 : ContDiffAt ℝ ∞ (fun y : En n × En n ↦ (moebiusFactor y.1 : ℂ)) (a, z) :=
    (Complex.ofRealCLM.contDiff.contDiffAt).comp (a, z) h2
  have h4 : ContDiffAt ℝ ∞ (fun y : En n × En n ↦ inner ℂ y.1 y.2 / (1 + (moebiusFactor y.1 : ℂ)))
      (a, z) := by
    simp only [div_eq_mul_inv]
    have h5 : ContDiffAt ℝ ∞ (fun y : En n × En n ↦ 1 + (moebiusFactor y.1 : ℂ)) (a, z) :=
      contDiffAt_const.add h3
    exact h1.mul (h5.inv one_add_moebiusFactor_ne)
  refine ((contDiffAt_const.sub h1).inv h).smul ?_
  exact ((contDiffAt_const.sub h4).smul contDiffAt_fst).sub (h3.smul contDiffAt_snd)

end MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal
