/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.ProductTwoNilpotents
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open LinearMap Module Matrix Polynomial

namespace NilpotentProductTest

private abbrev F := ZMod 2
private abbrev Plane := F × F
private abbrev Space := F × Plane

-- A single length-two nilpotent chain on a plane is the exception, also in characteristic two.
private def shift₂ : End F Plane := inl F F F ∘ₗ snd F F F

example : ¬ ∃ L R : End F Plane, IsNilpotent L ∧ IsNilpotent R ∧ L * R = shift₂ := by
  intro h
  have hex := (shift₂.exists_mul_nilpotents_iff.mp h).2
  apply hex
  refine ⟨by simp [Plane, finrank_prod], ?_, ⟨2, LinearMap.ext fun _ => rfl⟩⟩
  rw [shift₂, range_comp_of_range_eq_top _ (range_eq_top.mpr snd_surjective),
    finrank_range_of_inj inl_injective, finrank_self]

-- Juxtaposing two copies of the exceptional block yields a square-zero product of rank two.
private def doubleShift : End F (Plane × Plane) := inl F Plane Plane ∘ₗ snd F Plane Plane

example : ∃ L R : End F (Plane × Plane), IsNilpotent L ∧ IsNilpotent R ∧ L * R = doubleShift ∧
    finrank F L.range = 2 ∧ finrank F R.range = 2 := by
  have hn : IsNilpotent doubleShift := ⟨2, LinearMap.ext fun _ => rfl⟩
  have hr : finrank F doubleShift.range = 2 := by
    rw [doubleShift, range_comp_of_range_eq_top _ (range_eq_top.mpr snd_surjective),
      finrank_range_of_inj inl_injective]
    simp [Plane, finrank_prod]
  have hd : finrank F (Plane × Plane) = 4 := by simp [Plane, finrank_prod]
  simpa only [hr] using doubleShift.exists_mul_nilpotents_of_singular hn.not_isUnit (by simp [hd])

-- The length-three chain is no longer exceptional. Both factors can have rank two.
private def firstTwo : Plane →ₗ[F] Space := (fst F F F).prod ((snd F F F).prod 0)
private def shift₃ : End F Space := firstTwo ∘ₗ snd F F Plane

example : ∃ L R : End F Space, IsNilpotent L ∧ IsNilpotent R ∧ L * R = shift₃ ∧
    finrank F L.range = 2 ∧ finrank F R.range = 2 := by
  have hn : IsNilpotent shift₃ := ⟨3, LinearMap.ext fun _ => rfl⟩
  have hi : Function.Injective firstTwo := fun x y h =>
    Prod.ext (congrArg (fun z : Space => z.1) h) (congrArg (fun z : Space => z.2.1) h)
  have hr : finrank F shift₃.range = 2 := by
    rw [shift₃, range_comp_of_range_eq_top _ (range_eq_top.mpr snd_surjective),
      finrank_range_of_inj hi]
    simp [Plane, finrank_prod]
  have hd : finrank F Space = 3 := by simp [Space, Plane, finrank_prod]
  simpa only [hr] using shift₃.exists_mul_nilpotents_of_singular hn.not_isUnit (by simp [hd])

private abbrev QPlane := Fin 2 → ℚ
private def rotation : Matrix (Fin 2) (Fin 2) ℚ := !![0, -1; 1, 0]
private noncomputable def rationalOp : End ℚ (ℚ × QPlane) :=
  inr ℚ ℚ QPlane ∘ₗ rotation.toLin' ∘ₗ snd ℚ ℚ QPlane

-- The invertible summand need not have a split characteristic polynomial.
example : ¬ rotation.charpoly.Splits := by
  have hc : rotation.charpoly = X ^ 2 + C 1 := by
    rw [Matrix.charpoly_fin_two]
    norm_num [rotation, Matrix.trace_fin_two, Matrix.det_fin_two]
  intro h
  rw [hc] at h
  have hd : (X ^ 2 + C (1 : ℚ)).natDegree = 2 := natDegree_X_pow_add_C
  obtain ⟨x, hx⟩ := h.exists_eval_eq_zero (degree_ne_of_natDegree_ne (by rw [hd]; decide))
  simp at hx
  nlinarith [sq_nonneg x]

example : ∃ L R : End ℚ (ℚ × QPlane), IsNilpotent L ∧ IsNilpotent R ∧ L * R = rationalOp ∧
    finrank ℚ L.range = 2 ∧ finrank ℚ R.range = 2 := by
  have hu : IsUnit rotation := (Matrix.isUnit_iff_isUnit_det _).mpr (by
    norm_num [rotation, Matrix.det_fin_two])
  have hs := rotation.toLin'.isUnit_iff_range_eq_top.mp (Matrix.isUnit_toLin'_iff.mpr hu)
  have hr : finrank ℚ rationalOp.range = 2 := by
    rw [rationalOp, range_comp_of_range_eq_top _ (by rw [range_comp_of_range_eq_top _
      (range_eq_top.mpr snd_surjective), hs]), finrank_range_of_inj inr_injective]
    simp [QPlane]
  have hd : finrank ℚ (ℚ × QPlane) = 3 := by simp [QPlane, finrank_prod]
  have hnu : ¬ IsUnit rationalOp := by
    intro h
    rw [rationalOp.isUnit_iff_range_eq_top.mp h, finrank_top, hd] at hr
    omega
  simpa only [hr] using rationalOp.exists_mul_nilpotents_of_singular hnu (by simp [hd])

-- The nonzero-space assumption in the equivalence matters: on the empty space zero is a unit
-- and is also the product of two nilpotents.
example : IsUnit (0 : End ℚ (Fin 0 → ℚ)) ∧
    ∃ L R : End ℚ (Fin 0 → ℚ), IsNilpotent L ∧ IsNilpotent R ∧ L * R = 0 := by
  refine ⟨?_, 0, 0, ⟨1, pow_one _⟩, ⟨1, pow_one _⟩, mul_zero _⟩
  rw [Subsingleton.elim (0 : End ℚ (Fin 0 → ℚ)) 1]
  exact isUnit_one

end NilpotentProductTest
