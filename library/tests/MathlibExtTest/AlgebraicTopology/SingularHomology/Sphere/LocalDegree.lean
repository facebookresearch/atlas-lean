/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.SingularHomology.Sphere.LocalDegree
import Mathlib.Analysis.Complex.Circle
import Mathlib.Data.ZMod.Basic

/-! # Empty, singleton and two-point fibers for the local degree formula -/

open CategoryTheory AlgebraicTopology Set

private noncomputable abbrev S := TopCat.sphere.{0} 1

-- In degree one the identity induces +1 locally, not −1 or zero. This uses the low-degree
-- case of the absolute-to-relative comparison and tests it with non-integral coefficients.
example (y : S) :
    let f := 𝟙 S
    let x : ↥(f ⁻¹' {y}) := ⟨y, rfl⟩
    let _ : Unique ↥(f ⁻¹' {y}) := ⟨⟨x⟩, fun z => Subtype.ext z.property⟩
    sphereLocalDegreeEndomorphism (AddCommGrpCat.of (ZMod 5)) (by decide : 1 ≠ 0) f y x 3 = 3 := by
  intro f x inst
  let G := AddCommGrpCat.of (ZMod 5)
  have h := sphereDegree_eq_sum_localDegrees_apply G (by decide : 1 ≠ 0) f y 3
  rw [Fintype.sum_unique, reducedSphereDegreeEndomorphism_id] at h
  exact h.symm

private noncomputable def circleCoord : S ≃ₜ Circle := by
  let e := Complex.orthonormalBasisOneI.repr.symm
  refine Homeomorph.ulift.trans (e.toHomeomorph.subtype fun x => ?_)
  change x ∈ Metric.sphere 0 1 ↔ e x ∈ Metric.sphere 0 1
  simp only [mem_sphere_zero_iff_norm, e.norm_map]

-- Fold the circle along the imaginary axis to its right semicircle. The fiber over +1 is
-- {+1,−1}, while the fiber over −1 is empty, so the two integer local contributions cancel.
private noncomputable def foldCircle : C(Circle, Circle) where
  toFun z := ⟨⟨|(z : ℂ).re|, (z : ℂ).im⟩, by
    apply mem_sphere_zero_iff_norm.mpr
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [Complex.sq_norm]
    change |(z : ℂ).re| * |(z : ℂ).re| + (z : ℂ).im * (z : ℂ).im = 1 ^ 2
    rw [← abs_mul, abs_of_nonneg (mul_self_nonneg _)]
    change Complex.normSq (z : ℂ) = 1 ^ 2
    rw [← Complex.sq_norm, Circle.norm_coe]⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    simp_rw [Complex.mk_eq_add_mul_I]
    fun_prop

private noncomputable def fold : S ⟶ S :=
  TopCat.ofHom ⟨fun x => circleCoord.symm (foldCircle (circleCoord x)),
    circleCoord.symm.continuous.comp (foldCircle.continuous.comp circleCoord.continuous)⟩

private noncomputable def plusPt : S := circleCoord.symm 1
private noncomputable def minusPt : S := circleCoord.symm (-1)

private theorem fold_plus_iff (x : S) : fold x = plusPt ↔ x = plusPt ∨ x = minusPt := by
  change circleCoord.symm (foldCircle (circleCoord x)) = circleCoord.symm 1 ↔ _
  rw [circleCoord.symm.injective.eq_iff]
  rw [← circleCoord.injective.eq_iff (a := x) (b := plusPt),
    ← circleCoord.injective.eq_iff (a := x) (b := minusPt)]
  simp only [plusPt, minusPt, circleCoord.apply_symm_apply]
  generalize circleCoord x = z
  have eqc (a b : Circle) : a = b ↔ (a : ℂ) = (b : ℂ) :=
    ⟨congrArg Subtype.val, Subtype.ext⟩
  rw [eqc (foldCircle z) 1, eqc z 1, eqc z (-1)]
  simp only [Circle.coe_neg, Circle.coe_one, Complex.ext_iff, Complex.neg_re, Complex.neg_im,
    Complex.one_re, Complex.one_im, neg_zero]
  change (|(z : ℂ).re| = 1 ∧ (z : ℂ).im = 0) ↔
    ((z : ℂ).re = 1 ∧ (z : ℂ).im = 0) ∨ ((z : ℂ).re = -1 ∧ (z : ℂ).im = 0)
  rw [abs_eq (by norm_num : (0 : ℝ) ≤ 1), or_and_right]

private theorem fold_misses (x : S) : fold x ≠ minusPt := by
  intro h
  have h' := circleCoord.symm.injective h
  have e := congrArg (fun z : Circle => (z : ℂ).re) h'
  change |((circleCoord x : Circle) : ℂ).re| = -1 at e
  linarith [abs_nonneg ((circleCoord x : ℂ).re)]

private theorem distinctPts : minusPt ≠ plusPt := by
  intro h
  have h' : (-1 : Circle) = 1 := circleCoord.symm.injective h
  have e := congrArg (fun z : Circle => (z : ℂ).re) h'
  norm_num at e

private noncomputable def foldPreimages : Bool ≃ ↥(fold ⁻¹' {plusPt}) := by
  classical
  refine ⟨(fun b => if b then ⟨minusPt, (fold_plus_iff _).mpr (.inr rfl)⟩
    else ⟨plusPt, (fold_plus_iff _).mpr (.inl rfl)⟩),
    (fun x => if x.val = plusPt then false else true), ?_, ?_⟩
  · intro b
    cases b <;> simp [distinctPts]
  · intro x
    apply Subtype.ext
    rcases (fold_plus_iff x.val).mp x.property with h | h <;> simp [h, distinctPts]

example :
    let _ := Fintype.ofEquiv Bool foldPreimages
    let D := sphereLocalDegreeEndomorphism (AddCommGrpCat.of ℤ) (by decide : 1 ≠ 0) fold plusPt
    D (foldPreimages false) 1 + D (foldPreimages true) 1 = 0 := by
  intro inst D
  let G := AddCommGrpCat.of ℤ
  have : IsEmpty ↥(fold ⁻¹' {minusPt}) := ⟨fun x => fold_misses x.val x.property⟩
  let _ : Fintype ↥(fold ⁻¹' {minusPt}) := Fintype.ofIsEmpty
  have hz := sphereDegree_eq_sum_localDegrees_apply G (by decide : 1 ≠ 0) fold minusPt (1 : ℤ)
  have hf := sphereDegree_eq_sum_localDegrees_apply G (by decide : 1 ≠ 0) fold plusPt (1 : ℤ)
  rw [← foldPreimages.sum_comp] at hf
  simpa [Fintype.sum_bool, add_comm] using hf.symm.trans (hz.trans (by simp))
