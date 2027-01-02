/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.AugmentedWeilAlgebra.TensorProduct
meta import Mathlib.Tactic.NormNum

/-!
# Three-factor tensor coproducts of augmented Weil algebras

Lift the algebra tensor associator independently of the coproduct construction. Check that
it transports each of the three inclusions, then use coproduct uniqueness to compare the two
iterated descents. Evaluate both bracketings directly on signed rational dual numbers, using
the dual number model and scalings from the sibling `TensorProduct.lean` test (`QW`, `scaleMap`).
-/

open CategoryTheory AugmentedWeilAlgebra
open scoped TensorProduct

namespace MathlibExtTest.RingTheory.AugmentedWeilAlgebra.TensorProductAssoc

noncomputable section

section Generic

universe u v

variable {𝕜 : Type v} [instField : Field 𝕜] (A B C : AugmentedWeilAlgebra.{u} 𝕜)

/-- The native algebra associator preserves the iterated augmentations. -/
def reassoc : tensorProduct 𝕜 (tensorProduct 𝕜 A B) C ≅
    tensorProduct 𝕜 A (tensorProduct 𝕜 B C) :=
  isoMk (Algebra.TensorProduct.assoc 𝕜 𝕜 𝕜 A.carrier B.carrier C.carrier) (by
    apply AlgHom.toLinearMap_injective
    apply TensorProduct.ext_threefold (M := A.carrier) (N := B.carrier) (P := C.carrier)
    intro a b c
    exact (mul_assoc (A.augmentation a) (B.augmentation b) (C.augmentation c)).symm)

/-- The first inclusion becomes the outer left inclusion. -/
theorem first_inclusion :
    tensorProductIncludeLeft 𝕜 A B ≫ tensorProductIncludeLeft 𝕜 (tensorProduct 𝕜 A B) C ≫
      (reassoc A B C).hom = tensorProductIncludeLeft 𝕜 A (tensorProduct 𝕜 B C) := by
  apply AugmentedWeilAlgebra.hom_ext
  apply AlgHom.ext
  intro a
  exact Algebra.TensorProduct.assoc_tmul (T := 𝕜) 𝕜 𝕜 A.carrier
    a (1 : B.carrier) (1 : C.carrier)

/-- The middle inclusion changes from right then left to left then right. -/
theorem middle_inclusion :
    tensorProductIncludeRight 𝕜 A B ≫ tensorProductIncludeLeft 𝕜 (tensorProduct 𝕜 A B) C ≫
      (reassoc A B C).hom =
    tensorProductIncludeLeft 𝕜 B C ≫ tensorProductIncludeRight 𝕜 A (tensorProduct 𝕜 B C) := by
  apply AugmentedWeilAlgebra.hom_ext
  apply AlgHom.ext
  intro b
  exact Algebra.TensorProduct.assoc_tmul (T := 𝕜) 𝕜 𝕜 A.carrier
    (1 : A.carrier) b (1 : C.carrier)

/-- The outer right inclusion becomes two successive right inclusions. -/
theorem last_inclusion :
    tensorProductIncludeRight 𝕜 (tensorProduct 𝕜 A B) C ≫ (reassoc A B C).hom =
    tensorProductIncludeRight 𝕜 B C ≫ tensorProductIncludeRight 𝕜 A (tensorProduct 𝕜 B C) := by
  apply AugmentedWeilAlgebra.hom_ext
  apply AlgHom.ext
  intro c
  exact Algebra.TensorProduct.assoc_tmul (T := 𝕜) 𝕜 𝕜 A.carrier
    (1 : A.carrier) (1 : B.carrier) c

variable {A B C} {D : AugmentedWeilAlgebra.{u} 𝕜} (f : A ⟶ D) (g : B ⟶ D) (h : C ⟶ D)

/-- Descending after reassociation agrees with descending first from the left pair. -/
theorem reassoc_desc :
    (reassoc A B C).hom ≫ tensorProductDesc f (tensorProductDesc g h) =
      tensorProductDesc (tensorProductDesc f g) h := by
  apply tensorProduct_hom_ext (tensorProduct 𝕜 A B) C D
  · rw [← Category.assoc, tensorProductIncludeLeft_comp_desc]
    apply tensorProduct_hom_ext A B D
    · rw [← Category.assoc, first_inclusion]
      simp
    · rw [← Category.assoc, middle_inclusion]
      simp
  · rw [← Category.assoc, last_inclusion]
    simp

example : (reassoc A B C).inv ≫ tensorProductDesc (tensorProductDesc f g) h =
    tensorProductDesc f (tensorProductDesc g h) := by
  rw [← reassoc_desc, Iso.inv_hom_id_assoc]

end Generic

/-- Rational dual numbers with carrier in `Type 1`, as in the binary tensor product test. -/
abbrev QD : AugmentedWeilAlgebra.{1} ℚ := finiteSquareZero ℚ 1

/-- The element `x + y ε` of `QD`. -/
def dual (x y : ℚ) : QD.carrier := ULift.up (x, fun _ => y)

/-- Scale the coefficient of `ε` by `q`, as in the binary tensor product test. -/
def scale (q : ℚ) : QD ⟶ QD :=
  finiteSquareZeroMap ℚ (q • (LinearMap.id : (Fin 1 → ℚ) →ₗ[ℚ] (Fin 1 → ℚ)))

theorem scale_dual (q x y : ℚ) :
    (forgetToCommAlgCat.map (scale q)).hom (dual x y) = dual x (q * y) := by
  apply ULift.ext
  rw [scale, finiteSquareZeroMap_apply]
  apply TrivSqZeroExt.ext
  · exact TrivSqZeroExt.fst_map _ _
  · rw [TrivSqZeroExt.snd_map]
    rfl

theorem dual_mul (x y z w : ℚ) :
    dual x y * dual z w = dual (x * z) (x * w + y * z) := rfl

/-- The left-associated descent with weights `2`, `-3`, `5`. -/
def leftDesc : tensorProduct ℚ (tensorProduct ℚ QD QD) QD ⟶ QD :=
  tensorProductDesc (tensorProductDesc (scale 2) (scale (-3))) (scale 5)

/-- The right-associated descent with the same weights. -/
def rightDesc : tensorProduct ℚ QD (tensorProduct ℚ QD QD) ⟶ QD :=
  tensorProductDesc (scale 2) (tensorProductDesc (scale (-3)) (scale 5))

/-- Transport the three copies of `ε` and read off their distinct signed weights. -/
theorem signed_inclusions :
    let readWeight (i : QD ⟶ tensorProduct ℚ (tensorProduct ℚ QD QD) QD) :=
      (forgetToCommAlgCat.map ((i ≫ (reassoc QD QD QD).hom) ≫ rightDesc)).hom (dual 0 1)
    let l := tensorProductIncludeLeft ℚ (tensorProduct ℚ QD QD) QD
    readWeight (tensorProductIncludeLeft ℚ QD QD ≫ l) = dual 0 2 ∧
      readWeight (tensorProductIncludeRight ℚ QD QD ≫ l) = dual 0 (-3) ∧
      readWeight (tensorProductIncludeRight ℚ (tensorProduct ℚ QD QD) QD) = dual 0 5 := by
  simp only [Category.assoc _ _ (reassoc QD QD QD).hom, first_inclusion, middle_inclusion,
    last_inclusion]
  simp only [rightDesc, Category.assoc, tensorProductIncludeLeft_comp_desc,
    tensorProductIncludeRight_comp_desc, scale_dual, mul_one]
  exact ⟨rfl, rfl, rfl⟩

-- Compute each product separately, without rewriting by `reassoc_desc` or `mul_assoc`.
-- The three contributions to the tangent coefficient are -24, -48 and 60.
theorem left_signed : (forgetToCommAlgCat.map leftDesc).hom
    ((dual 2 1 ⊗ₜ[ℚ] dual 3 (-2)) ⊗ₜ[ℚ] dual (-4) 2) = dual (-24) (-12) := by
  erw [leftDesc, tensorProductDesc_tmul, tensorProductDesc_tmul]
  simp only [scale_dual]
  erw [dual_mul, dual_mul]
  exact congrArg₂ dual (by norm_num) (by norm_num)

theorem right_signed : (forgetToCommAlgCat.map rightDesc).hom
    (dual 2 1 ⊗ₜ[ℚ] (dual 3 (-2) ⊗ₜ[ℚ] dual (-4) 2)) = dual (-24) (-12) := by
  erw [rightDesc, tensorProductDesc_tmul, tensorProductDesc_tmul]
  simp only [scale_dual]
  erw [dual_mul, dual_mul]
  exact congrArg₂ dual (by norm_num) (by norm_num)

end

end MathlibExtTest.RingTheory.AugmentedWeilAlgebra.TensorProductAssoc
