/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.Algebra.AntipodalDeterminant
import Mathlib.Tactic

/-! The obstruction on an invertible pencil is not simply a singular endpoint. -/

noncomputable section
open AntipodalDeterminant
open scoped Matrix unitInterval
namespace AntipodalDeterminantTest

-- For an invertible leading matrix in odd size the singular direction has t > 0.
-- In particular the pencil gives a finite, real generalized eigenvalue, not infinity.
example (A B : Matrix (Fin 3) (Fin 3) ℝ) (hA : IsUnit A) :
    ∃ (r : ℝ) (v : Fin 3 → ℝ), v ≠ 0 ∧ B *ᵥ v = r • (A *ᵥ v) := by
  obtain ⟨s, t, _, _, hd, ht⟩ := pencil (ι := Fin 3) (by decide) A B
  have ht' := ht (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hA))
  obtain ⟨v, hv, h⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  refine ⟨-s/t, v, hv, ?_⟩; funext i
  have e := congrFun h i
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Pi.zero_apply] at e ⊢
  field_simp [ht'.ne']; nlinarith

-- The even case works even for a matrix of negative determinant: no positivity of A is needed.
example : let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
    JoinedIn {B | IsUnit B} A (-A) ∧ A.det = -1 := by
  intro A; have hd : A.det = -1 := by norm_num [A, Matrix.det_fin_two]
  refine ⟨(joined_units_iff ((Matrix.isUnit_iff_isUnit_det A).mpr ?_)).mpr (by decide), hd⟩
  rw [hd]; exact isUnit_one.neg

-- In size zero the empty matrix is a unit at every parameter.
example : ∃ A B : Matrix (Fin 0) (Fin 0) ℝ, ∀ s t : ℝ, (s, t) ≠ (0, 0) → IsUnit (s • A + t • B) :=
  pencil_exists_iff.mpr (by decide)

-- Infinite-dimensional parameter spaces are not hidden by a finrank = 0 convention.
example (b : (ℕ →₀ ℝ) →ₗ[ℝ] (Fin 5 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ)) :
    ∃ x y, x ≠ 0 ∧ y ≠ 0 ∧ b x y = 0 := by
  have hn : Odd (Module.finrank ℝ (Fin 5 → ℝ)) := by rw [Module.finrank_pi]; decide
  by_contra! h
  have e := rank_le_one b hn fun x y hxy ↦ or_iff_not_imp_left.mpr fun hx ↦ by
    by_contra hy; exact h x y hx hy hxy
  exact Cardinal.one_lt_aleph0.not_ge (by simpa using e)

end AntipodalDeterminantTest
