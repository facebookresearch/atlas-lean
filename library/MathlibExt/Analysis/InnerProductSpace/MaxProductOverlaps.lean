/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Maximal product of overlaps with two unit vectors

For unit vectors `a`, `b` in a complex inner product space, the maximum over unit vectors `x` of
`|⟪a, x⟫| ^ 2 * |⟪b, x⟫| ^ 2` is `(1 + |⟪a, b⟫|) ^ 2 / 4`. The upper bound reduces to the plane spanned
by `a` and `b`; the maximum is attained at a normalised phase-aligned `a + b`.

## Main results

* `InnerProductSpace.isGreatest_norm_inner_sq_mul_norm_inner_sq`
-/

@[expose] public section

open InnerProductSpace Complex ComplexConjugate

private lemma pythagorean {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (u v : V) (h : @inner ℂ V _ u v = 0) : ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
  have hvu : @inner ℂ V _ v u = 0 := by
    have h1 := @inner_conj_symm ℂ V _ _ _ v u; rw [h] at h1; simp at h1; exact h1.symm
  have key : (‖u + v‖ : ℝ) ^ 2 = RCLike.re (@inner ℂ _ _ (u+v) (u+v)) :=
    (inner_self_eq_norm_sq _).symm
  rw [key, inner_add_left, inner_add_right, inner_add_right, h, hvu]
  simp only [add_zero, zero_add, map_add]
  rw [inner_self_eq_norm_sq, inner_self_eq_norm_sq]

private lemma inner_proj_zero {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (a b : V) (ha : ‖a‖ = 1) :
    @inner ℂ V _ a (b - @inner ℂ V _ a b • a) = 0 := by
  rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, ha]; push_cast; ring

private lemma norm_proj_perp_sq {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (a b : V) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    ‖b - @inner ℂ V _ a b • a‖ ^ 2 = 1 - ‖@inner ℂ V _ a b‖ ^ 2 := by
  have hperp := inner_proj_zero a b ha
  have hpyth := pythagorean (@inner ℂ V _ a b • a) (b - @inner ℂ V _ a b • a) (by
    rw [inner_smul_left, hperp, mul_zero])
  have h1 : ‖b‖ ^ 2 = ‖@inner ℂ V _ a b • a‖ ^ 2 + ‖b - @inner ℂ V _ a b • a‖ ^ 2 := by
    conv_lhs => rw [show b = @inner ℂ V _ a b • a + (b - @inner ℂ V _ a b • a) from by abel]
    exact hpyth
  rw [norm_smul, ha, mul_one, hb] at h1; linarith

private lemma sum_sq_inner_le {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (a b x : V) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hx : ‖x‖ = 1) :
    ‖⟪a, x⟫_ℂ‖ ^ 2 + ‖⟪b, x⟫_ℂ‖ ^ 2 ≤ 1 + ‖⟪a, b⟫_ℂ‖ := by
  set c := b - ⟪a, b⟫_ℂ • a
  set x' := x - ⟪a, x⟫_ℂ • a
  have hcnorm_sq : ‖c‖ ^ 2 = 1 - ‖⟪a, b⟫_ℂ‖ ^ 2 := norm_proj_perp_sq a b ha hb
  have hx'norm_sq : ‖x'‖ ^ 2 = 1 - ‖⟪a, x⟫_ℂ‖ ^ 2 := norm_proj_perp_sq a x ha hx
  have hγ_le : ‖⟪a, b⟫_ℂ‖ ≤ 1 := by
    calc ‖⟪a, b⟫_ℂ‖ ≤ ‖a‖ * ‖b‖ := norm_inner_le_norm a b
      _ = 1 := by rw [ha, hb, mul_one]
  have hbx : ⟪b, x⟫_ℂ = conj (⟪a, b⟫_ℂ) * ⟪a, x⟫_ℂ + ⟪c, x'⟫_ℂ := by
    change ⟪b, x⟫_ℂ = conj (⟪a, b⟫_ℂ) * ⟪a, x⟫_ℂ + ⟪b - ⟪a, b⟫_ℂ • a, x - ⟪a, x⟫_ℂ • a⟫_ℂ
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      inner_self_eq_norm_sq_to_K, ha, inner_conj_symm]
    push_cast; ring
  have hbx_bound : ‖⟪b, x⟫_ℂ‖ ≤ ‖⟪a, b⟫_ℂ‖ * ‖⟪a, x⟫_ℂ‖ + ‖c‖ * ‖x'‖ := by
    rw [hbx]
    calc ‖conj (⟪a, b⟫_ℂ) * ⟪a, x⟫_ℂ + ⟪c, x'⟫_ℂ‖
        ≤ ‖conj (⟪a, b⟫_ℂ) * ⟪a, x⟫_ℂ‖ + ‖⟪c, x'⟫_ℂ‖ := norm_add_le _ _
      _ ≤ ‖⟪a, b⟫_ℂ‖ * ‖⟪a, x⟫_ℂ‖ + ‖c‖ * ‖x'‖ := by
          gcongr
          · rw [norm_mul, RCLike.norm_conj]
          · exact norm_inner_le_norm c x'
  suffices h : ‖⟪a, x⟫_ℂ‖ ^ 2 + (‖⟪a, b⟫_ℂ‖ * ‖⟪a, x⟫_ℂ‖ + ‖c‖ * ‖x'‖) ^ 2 ≤ 1 + ‖⟪a, b⟫_ℂ‖ by
    nlinarith [norm_nonneg (⟪b, x⟫_ℂ), sq_nonneg (‖⟪b, x⟫_ℂ‖),
               sq_nonneg (‖⟪a, b⟫_ℂ‖ * ‖⟪a, x⟫_ℂ‖ + ‖c‖ * ‖x'‖)]
  have hg : ‖⟪a, b⟫_ℂ‖ ^ 2 + ‖c‖ ^ 2 = 1 := by linarith
  have hu : ‖⟪a, x⟫_ℂ‖ ^ 2 + ‖x'‖ ^ 2 = 1 := by linarith
  have identity : ‖⟪a, x⟫_ℂ‖ ^ 2 + (‖⟪a, b⟫_ℂ‖ * ‖⟪a, x⟫_ℂ‖ + ‖c‖ * ‖x'‖) ^ 2 =
      1 + ‖⟪a, b⟫_ℂ‖ * (‖⟪a, b⟫_ℂ‖ * (2 * ‖⟪a, x⟫_ℂ‖ ^ 2 - 1) +
        2 * ‖c‖ * ‖⟪a, x⟫_ℂ‖ * ‖x'‖) := by nlinarith
  have aux : (2 * ‖⟪a, x⟫_ℂ‖ ^ 2 - 1) ^ 2 + 4 * ‖⟪a, x⟫_ℂ‖ ^ 2 * ‖x'‖ ^ 2 = 1 := by
    nlinarith
  have cs_le : ‖⟪a, b⟫_ℂ‖ * (2 * ‖⟪a, x⟫_ℂ‖ ^ 2 - 1) +
      2 * ‖c‖ * ‖⟪a, x⟫_ℂ‖ * ‖x'‖ ≤ 1 := by
    have lagrange2 : (‖⟪a, b⟫_ℂ‖ * (2 * ‖⟪a, x⟫_ℂ‖ ^ 2 - 1) +
        2 * ‖c‖ * ‖⟪a, x⟫_ℂ‖ * ‖x'‖) ^ 2 +
        (‖c‖ * (2 * ‖⟪a, x⟫_ℂ‖ ^ 2 - 1) -
        2 * ‖⟪a, b⟫_ℂ‖ * ‖⟪a, x⟫_ℂ‖ * ‖x'‖) ^ 2 = 1 := by nlinarith
    nlinarith [sq_nonneg (‖c‖ * (2 * ‖⟪a, x⟫_ℂ‖ ^ 2 - 1) -
                           2 * ‖⟪a, b⟫_ℂ‖ * ‖⟪a, x⟫_ℂ‖ * ‖x'‖),
               sq_nonneg (‖⟪a, b⟫_ℂ‖ * (2 * ‖⟪a, x⟫_ℂ‖ ^ 2 - 1) +
                           2 * ‖c‖ * ‖⟪a, x⟫_ℂ‖ * ‖x'‖)]
  nlinarith [norm_nonneg (⟪a, b⟫_ℂ),
             mul_le_mul_of_nonneg_left cs_le (norm_nonneg (⟪a, b⟫_ℂ))]

private lemma exists_unit_mul_eq_norm (z : ℂ) :
    ∃ μ : ℂ, ‖μ‖ = 1 ∧ μ * z = (‖z‖ : ℝ) := by
  by_cases h : z = 0
  · exact ⟨1, by simp, by simp [h]⟩
  · refine ⟨(‖z‖ : ℂ) / z, ?_, ?_⟩
    · have : ‖(↑‖z‖ : ℂ)‖ = ‖z‖ := by simp [Complex.norm_real]
      rw [norm_div, this]; exact div_self (norm_ne_zero_iff.mpr h)
    · field_simp

namespace InnerProductSpace

/-- For unit vectors `a`, `b` in a complex inner product space (complex scalars), the greatest value
of `‖⟪a, x⟫‖ ^ 2 * ‖⟪b, x⟫‖ ^ 2` over unit `x` is `(1 + ‖⟪a, b⟫‖) ^ 2 / 4`. -/
theorem isGreatest_norm_inner_sq_mul_norm_inner_sq {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (a b : V) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    IsGreatest
      {r : ℝ | ∃ x : V, ‖x‖ = 1 ∧
        r = ‖⟪a, x⟫_ℂ‖ ^ 2 * ‖⟪b, x⟫_ℂ‖ ^ 2}
      ((1 + ‖⟪a, b⟫_ℂ‖) ^ 2 / 4) := by
  constructor
  · obtain ⟨μ, hμ, hμab⟩ := exists_unit_mul_eq_norm (⟪a, b⟫_ℂ)
    set w := a + μ • b with hw_def
    have hN_sq : ‖w‖ ^ 2 = 2 + 2 * ‖⟪a, b⟫_ℂ‖ := by
      have key : (‖w‖ ^ 2 : ℝ) = RCLike.re ⟪w, w⟫_ℂ := (inner_self_eq_norm_sq _).symm
      rw [key, hw_def, inner_add_left, inner_add_right, inner_add_right]
      simp only [inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, ha]
      rw [hμab, norm_smul, hμ, one_mul, hb]
      have hconj_ab : (starRingEnd ℂ) μ * ⟪b, a⟫_ℂ = (‖⟪a, b⟫_ℂ‖ : ℝ) := by
        rw [show ⟪b, a⟫_ℂ = (starRingEnd ℂ) ⟪a, b⟫_ℂ from (inner_conj_symm b a).symm,
            ← map_mul, hμab]; exact conj_ofReal _
      rw [hconj_ab]; simp [map_add]; ring
    have hN_pos : (0 : ℝ) < ‖w‖ := by
      have h2 : (0 : ℝ) ≤ ‖w‖ := norm_nonneg _
      nlinarith [norm_nonneg (⟪a, b⟫_ℂ)]
    have hN_ne : ‖w‖ ≠ 0 := hN_pos.ne'
    set x := (↑(‖w‖⁻¹) : ℂ) • w
    have hx_norm : ‖x‖ = 1 := by
      change ‖(↑(‖w‖⁻¹) : ℂ) • w‖ = 1
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hN_pos.le),
          inv_mul_cancel₀ hN_ne]
    have haw : ⟪a, w⟫_ℂ = (↑(1 + ‖⟪a, b⟫_ℂ‖) : ℂ) := by
      rw [hw_def, inner_add_right, inner_smul_right, inner_self_eq_norm_sq_to_K, ha, hμab]
      push_cast; ring
    have hax : ⟪a, x⟫_ℂ = (↑(‖w‖⁻¹ * (1 + ‖⟪a, b⟫_ℂ‖)) : ℂ) := by
      change ⟪a, (↑(‖w‖⁻¹) : ℂ) • w⟫_ℂ = _
      rw [inner_smul_right, haw]; push_cast; ring
    have hax_norm : ‖⟪a, x⟫_ℂ‖ = ‖w‖⁻¹ * (1 + ‖⟪a, b⟫_ℂ‖) := by
      rw [hax, Complex.norm_real, Real.norm_of_nonneg]
      exact mul_nonneg (inv_nonneg.mpr hN_pos.le) (by linarith [norm_nonneg (⟪a, b⟫_ℂ)])
    have hbw : ⟪b, w⟫_ℂ = μ * (↑(1 + ‖⟪a, b⟫_ℂ‖) : ℂ) := by
      rw [hw_def, inner_add_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hb]
      rw [show ⟪b, a⟫_ℂ = (starRingEnd ℂ) ⟪a, b⟫_ℂ from (inner_conj_symm b a).symm]
      have hμconj : μ * (starRingEnd ℂ) μ = 1 := by rw [RCLike.mul_conj, hμ]; simp
      have hconj_inner : (starRingEnd ℂ) ⟪a, b⟫_ℂ = (↑‖⟪a, b⟫_ℂ‖ : ℂ) * μ := by
        have h1 : (starRingEnd ℂ) (μ * ⟪a, b⟫_ℂ) = (↑‖⟪a, b⟫_ℂ‖ : ℂ) := by
          rw [hμab]; exact conj_ofReal _
        rw [map_mul] at h1
        calc (starRingEnd ℂ) ⟪a, b⟫_ℂ
            = (μ * (starRingEnd ℂ) μ) * (starRingEnd ℂ) ⟪a, b⟫_ℂ := by rw [hμconj, one_mul]
          _ = μ * ((starRingEnd ℂ) μ * (starRingEnd ℂ) ⟪a, b⟫_ℂ) := by ring
          _ = μ * (↑‖⟪a, b⟫_ℂ‖ : ℂ) := by rw [h1]
          _ = (↑‖⟪a, b⟫_ℂ‖ : ℂ) * μ := by ring
      rw [hconj_inner]; push_cast; ring
    have hbx_norm : ‖⟪b, x⟫_ℂ‖ = ‖w‖⁻¹ * (1 + ‖⟪a, b⟫_ℂ‖) := by
      change ‖⟪b, (↑(‖w‖⁻¹) : ℂ) • w⟫_ℂ‖ = _
      rw [inner_smul_right, hbw]
      rw [show (↑(‖w‖⁻¹) : ℂ) * (μ * ↑(1 + ‖⟪a, b⟫_ℂ‖)) =
          μ * (↑(‖w‖⁻¹ * (1 + ‖⟪a, b⟫_ℂ‖)) : ℂ) from by push_cast; ring]
      rw [norm_mul, hμ, one_mul, Complex.norm_real, Real.norm_of_nonneg]
      exact mul_nonneg (inv_nonneg.mpr hN_pos.le) (by linarith [norm_nonneg (⟪a, b⟫_ℂ)])
    refine ⟨x, hx_norm, ?_⟩
    rw [hax_norm, hbx_norm]
    have hγ_pos : (0 : ℝ) < 1 + ‖⟪a, b⟫_ℂ‖ := by linarith [norm_nonneg (⟪a, b⟫_ℂ)]
    have hN_sq' : ‖w‖ ^ 2 = 2 * (1 + ‖⟪a, b⟫_ℂ‖) := by linarith
    field_simp
    nlinarith
  · intro r ⟨x, hx, hr⟩
    rw [hr]
    have hle := sum_sq_inner_le a b x ha hb hx
    nlinarith [sq_nonneg (‖⟪a, x⟫_ℂ‖ ^ 2 - ‖⟪b, x⟫_ℂ‖ ^ 2),
               sq_nonneg (‖⟪a, x⟫_ℂ‖), sq_nonneg (‖⟪b, x⟫_ℂ‖),
               norm_nonneg (⟪a, x⟫_ℂ), norm_nonneg (⟪b, x⟫_ℂ),
               sq_nonneg (1 + ‖⟪a, b⟫_ℂ‖ - (‖⟪a, x⟫_ℂ‖ ^ 2 + ‖⟪b, x⟫_ℂ‖ ^ 2))]

end InnerProductSpace
