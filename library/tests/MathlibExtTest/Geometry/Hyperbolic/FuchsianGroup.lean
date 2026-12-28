/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.Hyperbolic.FuchsianGroup

/-! # Tests for Fuchsian groups, the trace classification and Dirichlet polygons -/

open MathlibExt.Hyperbolic
open scoped MatrixGroups UpperHalfPlane

namespace MathlibExtTest.FuchsianGroup

/-! ### The trace classification -/

private theorem discr_eq (A : SL(2, ℝ)) :
    (A : Matrix (Fin 2) (Fin 2) ℝ).discr = (A : Matrix (Fin 2) (Fin 2) ℝ).trace ^ 2 - 4 := by
  rw [Matrix.discr_fin_two, A.det_coe, mul_one]

private theorem sq_sub_four_neg_iff (t : ℝ) : t ^ 2 - 4 < 0 ↔ |t| < 2 := by
  rw [sub_neg, show (4 : ℝ) = 2 ^ 2 by norm_num, sq_lt_sq, abs_two]

private theorem sq_sub_four_eq_zero_iff (t : ℝ) : t ^ 2 - 4 = 0 ↔ |t| = 2 := by
  rw [sub_eq_zero, show (4 : ℝ) = 2 ^ 2 by norm_num, sq_eq_sq_iff_abs_eq_abs, abs_two]

private theorem sq_sub_four_pos_iff (t : ℝ) : 0 < t ^ 2 - 4 ↔ 2 < |t| := by
  rw [sub_pos, show (4 : ℝ) = 2 ^ 2 by norm_num, sq_lt_sq, abs_two]

private theorem det_scalar_eq (r : ℝ) : (Matrix.scalar (Fin 2) r).det = r * r := by
  rw [Matrix.scalar_apply, Matrix.det_diagonal, Fin.prod_univ_two]

/-- A matrix of `SL(2, ℝ)` is scalar exactly when its class in `PSL(2, ℝ)` is the identity. -/
private theorem mem_range_scalar_iff (A : SL(2, ℝ)) :
    (A : Matrix (Fin 2) (Fin 2) ℝ) ∈ Set.range (Matrix.scalar (Fin 2)) ↔
      (A : PSL(2, ℝ)) = 1 := by
  rw [QuotientGroup.eq_one_iff, Matrix.SpecialLinearGroup.mem_center_iff]
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨r, ?_, hr⟩
    have h := A.det_coe
    rw [← hr, det_scalar_eq] at h
    rw [Fintype.card_fin, sq, h]
  · rintro ⟨r, -, hr⟩
    exact ⟨r, hr⟩

-- Unfolded for a determinant-one lift, each class is the condition on `|tr A|`.
example (γ : PSL(2, ℝ)) : IsElliptic γ ↔
    ∃ A : SL(2, ℝ), (A : PSL(2, ℝ)) = γ ∧ |(A : Matrix (Fin 2) (Fin 2) ℝ).trace| < 2 := by
  refine exists_congr fun A ↦ and_congr_right fun _ ↦ ?_
  rw [Matrix.IsElliptic, discr_eq]
  exact sq_sub_four_neg_iff _

example (γ : PSL(2, ℝ)) : IsParabolic γ ↔ γ ≠ 1 ∧
    ∃ A : SL(2, ℝ), (A : PSL(2, ℝ)) = γ ∧ |(A : Matrix (Fin 2) (Fin 2) ℝ).trace| = 2 := by
  constructor
  · rintro ⟨A, rfl, hs, hd⟩
    refine ⟨fun h ↦ hs ((mem_range_scalar_iff A).mpr h), A, rfl, ?_⟩
    rw [discr_eq] at hd
    exact (sq_sub_four_eq_zero_iff _).mp hd
  · rintro ⟨hγ, A, rfl, ht⟩
    refine ⟨A, rfl, fun h ↦ hγ ((mem_range_scalar_iff A).mp h), ?_⟩
    rw [discr_eq]
    exact (sq_sub_four_eq_zero_iff _).mpr ht

example (γ : PSL(2, ℝ)) : IsHyperbolic γ ↔
    ∃ A : SL(2, ℝ), (A : PSL(2, ℝ)) = γ ∧ 2 < |(A : Matrix (Fin 2) (Fin 2) ℝ).trace| := by
  refine exists_congr fun A ↦ and_congr_right fun _ ↦ ?_
  rw [Matrix.IsHyperbolic, discr_eq]
  exact sq_sub_four_pos_iff _

private def rotation : SL(2, ℝ) := ⟨!![0, -1; 1, 0], by norm_num [Matrix.det_fin_two]⟩

private def translation : SL(2, ℝ) := ⟨!![1, 1; 0, 1], by norm_num [Matrix.det_fin_two]⟩

private noncomputable def dilation : SL(2, ℝ) :=
  ⟨!![2, 0; 0, 1 / 2], by norm_num [Matrix.det_fin_two]⟩

-- `z ↦ -1 / z` has trace `0`: elliptic.
example : IsElliptic (rotation : PSL(2, ℝ)) := by
  refine ⟨rotation, rfl, ?_⟩
  rw [Matrix.IsElliptic, discr_eq]
  norm_num [rotation, Matrix.trace_fin_two]

-- `z ↦ z + 1` has trace `2` and is not `±I`: parabolic.
example : IsParabolic (translation : PSL(2, ℝ)) := by
  refine ⟨translation, rfl, ?_, ?_⟩
  · rintro ⟨r, hr⟩
    have h := congrFun (congrFun hr 0) 1
    simp [translation] at h
  · rw [discr_eq]
    norm_num [translation, Matrix.trace_fin_two]

-- `z ↦ 4 z` has trace `5 / 2`: hyperbolic.
example : IsHyperbolic (dilation : PSL(2, ℝ)) := by
  refine ⟨dilation, rfl, ?_⟩
  rw [Matrix.IsHyperbolic, discr_eq]
  norm_num [dilation, Matrix.trace_fin_two]

-- The identity has no class: its lifts `±I` are scalar with trace `±2`.
example : ¬ IsElliptic 1 ∧ ¬ IsParabolic 1 ∧ ¬ IsHyperbolic 1 := by
  have key (A : SL(2, ℝ)) (hA : (A : PSL(2, ℝ)) = 1) :
      (A : Matrix (Fin 2) (Fin 2) ℝ).discr = 0 ∧
        (A : Matrix (Fin 2) (Fin 2) ℝ) ∈ Set.range (Matrix.scalar (Fin 2)) := by
    obtain ⟨r, hr⟩ := (mem_range_scalar_iff A).mpr hA
    refine ⟨?_, r, hr⟩
    have h := A.det_coe
    rw [← hr, det_scalar_eq] at h
    rw [discr_eq, ← hr, Matrix.scalar_apply, Matrix.trace_diagonal, Fin.sum_univ_two]
    linear_combination 4 * h
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨A, hA, h⟩
    exact (key A hA).1.not_lt h
  · rintro ⟨A, hA, h, -⟩
    exact h (key A hA).2
  · rintro ⟨A, hA, h⟩
    exact (key A hA).1.not_gt h

/-! ### Fuchsian groups -/

private def trivial : FuchsianGroup := ⟨⊥, inferInstance⟩

private def translations (t : ℝ) : SL(2, ℝ) := ⟨!![1, t; 0, 1], by simp [Matrix.det_fin_two]⟩

private theorem continuous_translations : Continuous translations := by
  apply continuous_induced_rng.mpr
  change Continuous fun t : ℝ ↦ (!![1, t; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ)
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp <;> fun_prop

-- The whole group is not Fuchsian: the translations by `t` tend to the identity as `t → 0`.
example : ¬ DiscreteTopology (⊤ : Subgroup PSL(2, ℝ)) := by
  intro _
  let f : ℝ → (⊤ : Subgroup PSL(2, ℝ)) := fun t ↦ ⟨translations t, Subgroup.mem_top _⟩
  have hf : Continuous f :=
    (QuotientGroup.continuous_mk.comp continuous_translations).subtype_mk _
  have h : f 1 = f 0 := hf.isConst_of_preconnectedSpace 1 0
  have h0 : translations 0 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [translations]
  have h1 : (translations 1 : PSL(2, ℝ)) = 1 := by
    have h' : (translations 1 : PSL(2, ℝ)) = translations 0 := congrArg Subtype.val h
    rw [h', h0, QuotientGroup.mk_one]
  obtain ⟨r, hr⟩ := (mem_range_scalar_iff _).mpr h1
  have := congrFun (congrFun hr 0) 1
  simp [translations] at this

/-! ### Dirichlet polygons -/

-- The action of `PSL(2, ℝ)` is the Möbius action of a determinant-one lift.
example (A : SL(2, ℝ)) (z : ℍ) :
    ((Matrix.ProjectiveSpecialLinearGroup.toPGL (A : PSL(2, ℝ)) • z : ℍ) : ℂ) =
      (A 0 0 * z + A 0 1) / (A 1 0 * z + A 1 1) := by
  rw [Matrix.ProjectiveSpecialLinearGroup.toPGL_mk, UpperHalfPlane.pglMk_smul,
    UpperHalfPlane.coe_smul_of_det_pos (by simp)]
  simp [UpperHalfPlane.num, UpperHalfPlane.denom]

-- The center belongs to its Dirichlet polygon.
example (Γ : FuchsianGroup) (p : ℍ)
    (hp : ∀ γ ∈ Γ.val, Matrix.ProjectiveSpecialLinearGroup.toPGL γ • p = p → γ = 1) :
    p ∈ Γ.dirichletPolygon p hp :=
  fun γ _ ↦ by simp

-- The Dirichlet polygon of the trivial group is the whole plane.
example (p : ℍ)
    (hp : ∀ γ ∈ trivial.val, Matrix.ProjectiveSpecialLinearGroup.toPGL γ • p = p → γ = 1) :
    trivial.dirichletPolygon p hp = Set.univ := by
  refine Set.eq_univ_of_forall fun z γ hγ ↦ ?_
  rw [Subgroup.mem_bot.mp hγ, map_one, one_smul]

end MathlibExtTest.FuchsianGroup
