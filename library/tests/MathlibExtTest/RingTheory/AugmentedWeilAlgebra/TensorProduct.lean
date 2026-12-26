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
# Tests for tensor products of augmented Weil algebras

The generic examples keep independent field and carrier universes. Over `ℚ`, with carriers in
`Type 1`, the tensor product of two copies of `ℚ[ε]` has a nonzero mixed product `ε ⊗ ε`, its
left direction stays outside the square of the augmentation ideal, the morphism induced by two
different scalings recovers each of them, and the unit isomorphisms act by their stated formulas
in both directions. The tensor product is compared with the chosen coproduct in both directions.
-/

open CategoryTheory CategoryTheory.Limits AugmentedWeilAlgebra
open scoped TensorProduct

namespace MathlibExtTest.RingTheory.AugmentedWeilAlgebra.TensorProduct

section Generic

universe u v

variable {𝕜 : Type v} [Field 𝕜] {A B C : AugmentedWeilAlgebra.{u} 𝕜}

example (r : 𝕜) : ∃ a : A.carrier, A.augmentation a = r :=
  (AlgHom.leftInverse_algebraMap A.augmentation).surjective r

example : ((tensorProduct 𝕜 A B).carrier : Type (max u v)) = (A.carrier ⊗[𝕜] B.carrier) := rfl

example (a : A.carrier) (b : B.carrier) :
    (tensorProduct 𝕜 A B).augmentation (a ⊗ₜ[𝕜] b) = A.augmentation a * B.augmentation b :=
  tensorProduct_augmentation_tmul 𝕜 A B a b

example : (tensorProduct 𝕜 A B).order = A.order + B.order := rfl

example : RingHom.ker (tensorProduct 𝕜 A B).augmentation.toRingHom ^
    (A.order + B.order + 1) = ⊥ :=
  (tensorProduct 𝕜 A B).augmentationKernel_pow_succ

example (a : A.carrier) :
    (forgetToCommAlgCat.map (tensorProductIncludeLeft 𝕜 A B)).hom a = a ⊗ₜ[𝕜] 1 := rfl

example (b : B.carrier) :
    (forgetToCommAlgCat.map (tensorProductIncludeRight 𝕜 A B)).hom b = 1 ⊗ₜ[𝕜] b := rfl

example (f : A ⟶ C) (g : B ⟶ C) (a : A.carrier) (b : B.carrier) :
    (forgetToCommAlgCat.map (tensorProductDesc f g)).hom (a ⊗ₜ[𝕜] b) =
      (forgetToCommAlgCat.map f).hom a * (forgetToCommAlgCat.map g).hom b :=
  tensorProductDesc_tmul f g a b

example (f : A ⟶ C) (g : B ⟶ C) : tensorProductIncludeLeft 𝕜 A B ≫ tensorProductDesc f g = f :=
  tensorProductIncludeLeft_comp_desc f g

example (f : A ⟶ C) (g : B ⟶ C) : tensorProductIncludeRight 𝕜 A B ≫ tensorProductDesc f g = g :=
  tensorProductIncludeRight_comp_desc f g

example (f g : tensorProduct 𝕜 A B ⟶ C)
    (hl : tensorProductIncludeLeft 𝕜 A B ≫ f = tensorProductIncludeLeft 𝕜 A B ≫ g)
    (hr : tensorProductIncludeRight 𝕜 A B ≫ f = tensorProductIncludeRight 𝕜 A B ≫ g) : f = g :=
  tensorProduct_hom_ext A B C hl hr

example : (tensorProductCofan A B).inl = tensorProductIncludeLeft 𝕜 A B := rfl

example : IsColimit (tensorProductCofan A B) := tensorProductIsBinaryCoproduct A B

example (f : A ⟶ C) (g : B ⟶ C) :
    (tensorProductIsBinaryCoproduct A B).desc (BinaryCofan.mk f g) = tensorProductDesc f g := rfl

example (x : (trivialScalar.{u} 𝕜).carrier) :
    (forgetToCommAlgCat.map (fromScalarCoefficient 𝕜 A)).hom x = algebraMap 𝕜 A.carrier x.down :=
  rfl

example (f : trivialScalar 𝕜 ⟶ A) : f = fromScalarCoefficient 𝕜 A :=
  (scalarCoefficientIsInitial 𝕜).hom_ext _ _

example : HasInitial (AugmentedWeilAlgebra.{u} 𝕜) := inferInstance

example : HasBinaryCoproducts (AugmentedWeilAlgebra.{u} 𝕜) := inferInstance

example : HasFiniteCoproducts (AugmentedWeilAlgebra.{u} 𝕜) := inferInstance

example : coprod.inl ≫
    (colimit.isoColimitCocone ⟨tensorProductCofan A B, tensorProductIsBinaryCoproduct A B⟩).hom =
      tensorProductIncludeLeft 𝕜 A B :=
  colimit.isoColimitCocone_ι_hom _ (Discrete.mk WalkingPair.left)

example : coprod.inr ≫
    (colimit.isoColimitCocone ⟨tensorProductCofan A B, tensorProductIsBinaryCoproduct A B⟩).hom =
      tensorProductIncludeRight 𝕜 A B :=
  colimit.isoColimitCocone_ι_hom _ (Discrete.mk WalkingPair.right)

example : tensorProductIncludeLeft 𝕜 A B ≫
    (colimit.isoColimitCocone ⟨tensorProductCofan A B, tensorProductIsBinaryCoproduct A B⟩).inv =
      coprod.inl :=
  colimit.isoColimitCocone_ι_inv ⟨tensorProductCofan A B, tensorProductIsBinaryCoproduct A B⟩
    (Discrete.mk WalkingPair.left)

example : tensorProductIncludeRight 𝕜 A B ≫
    (colimit.isoColimitCocone ⟨tensorProductCofan A B, tensorProductIsBinaryCoproduct A B⟩).inv =
      coprod.inr :=
  colimit.isoColimitCocone_ι_inv ⟨tensorProductCofan A B, tensorProductIsBinaryCoproduct A B⟩
    (Discrete.mk WalkingPair.right)

example (x : (trivialScalar.{u} 𝕜).carrier) (a : A.carrier) :
    (forgetToCommAlgCat.map (tensorProductLeftUnit 𝕜 A).hom).hom (x ⊗ₜ[𝕜] a) = x.down • a :=
  tensorProductLeftUnit_hom_tmul 𝕜 A x a

example (a : A.carrier) :
    (forgetToCommAlgCat.map (tensorProductLeftUnit 𝕜 A).inv).hom a =
      (ULift.up 1 : (trivialScalar.{u} 𝕜).carrier) ⊗ₜ[𝕜] a :=
  tensorProductLeftUnit_inv_apply 𝕜 A a

example (a : A.carrier) (x : (trivialScalar.{u} 𝕜).carrier) :
    (forgetToCommAlgCat.map (tensorProductRightUnit 𝕜 A).hom).hom (a ⊗ₜ[𝕜] x) = x.down • a :=
  tensorProductRightUnit_hom_tmul 𝕜 A a x

example (a : A.carrier) :
    (forgetToCommAlgCat.map (tensorProductRightUnit 𝕜 A).inv).hom a =
      a ⊗ₜ[𝕜] (ULift.up 1 : (trivialScalar.{u} 𝕜).carrier) :=
  tensorProductRightUnit_inv_apply 𝕜 A a

example : (tensorProductLeftUnit 𝕜 A).hom ≫ (tensorProductLeftUnit 𝕜 A).inv =
    𝟙 (tensorProduct 𝕜 (trivialScalar 𝕜) A) := (tensorProductLeftUnit 𝕜 A).hom_inv_id

example : (tensorProductLeftUnit 𝕜 A).inv ≫ (tensorProductLeftUnit 𝕜 A).hom = 𝟙 A :=
  (tensorProductLeftUnit 𝕜 A).inv_hom_id

example : (tensorProductRightUnit 𝕜 A).hom ≫ (tensorProductRightUnit 𝕜 A).inv =
    𝟙 (tensorProduct 𝕜 A (trivialScalar 𝕜)) := (tensorProductRightUnit 𝕜 A).hom_inv_id

example : (tensorProductRightUnit 𝕜 A).inv ≫ (tensorProductRightUnit 𝕜 A).hom = 𝟙 A :=
  (tensorProductRightUnit 𝕜 A).inv_hom_id

end Generic

/-- The dual numbers `ℚ[ε]` as `finiteSquareZero ℚ 1`, with carrier in `Type 1`. -/
abbrev QW : AugmentedWeilAlgebra.{1} ℚ := finiteSquareZero ℚ 1

/-- The tensor product `ℚ[ε] ⊗ ℚ[ε]`. -/
abbrev QT : AugmentedWeilAlgebra.{1} ℚ := tensorProduct ℚ QW QW

/-- The direction `ε = (0, 1)` of `QW`. -/
def epsilon : QW.carrier := ULift.up (TrivSqZeroExt.inr (fun _ => (1 : ℚ)))

theorem epsilon_ne_zero : epsilon ≠ 0 := by
  intro h
  have hx := congrArg (fun z : QW.carrier => z.down.snd 0) h
  exact one_ne_zero hx

/-- The coefficient of `ε`, as a linear functional on `QW`. -/
def tangentCoefficient : QW.carrier →ₗ[ℚ] ℚ :=
  let d : QW.carrier →ₗ[ℚ] TrivSqZeroExt ℚ (Fin 1 → ℚ) := ULift.moduleEquiv.toLinearMap
  (LinearMap.proj 0).comp ((TrivSqZeroExt.sndHom ℚ (Fin 1 → ℚ)).comp d)

/-- The linear functional `x ⊗ y ↦ (coefficient of ε in x) * (coefficient of ε in y)`. -/
def detectMixed : QW.carrier ⊗[ℚ] QW.carrier →ₗ[ℚ] ℚ :=
  (_root_.TensorProduct.lid ℚ ℚ).toLinearMap.comp
    (_root_.TensorProduct.map tangentCoefficient tangentCoefficient)

theorem detectMixed_epsilon : detectMixed (epsilon ⊗ₜ[ℚ] epsilon) = 1 := by
  simp only [detectMixed, LinearMap.comp_apply, _root_.TensorProduct.map_tmul]
  change (1 : ℚ) * 1 = 1
  norm_num

theorem mixedTensor_ne_zero : (epsilon ⊗ₜ[ℚ] epsilon : QW.carrier ⊗[ℚ] QW.carrier) ≠ 0 := by
  intro h
  have hx := congrArg detectMixed h
  rw [detectMixed_epsilon, map_zero] at hx
  exact one_ne_zero hx

/-- The left direction `ε ⊗ 1` of `QT`. -/
def leftDirection : QT.carrier :=
  (forgetToCommAlgCat.map (tensorProductIncludeLeft ℚ QW QW)).hom epsilon

/-- The right direction `1 ⊗ ε` of `QT`. -/
def rightDirection : QT.carrier :=
  (forgetToCommAlgCat.map (tensorProductIncludeRight ℚ QW QW)).hom epsilon

/-- The two directions of `QT` have nonzero product. -/
example : leftDirection * rightDirection ≠ 0 := by
  have h : (((epsilon ⊗ₜ[ℚ] (1 : QW.carrier)) *
      ((1 : QW.carrier) ⊗ₜ[ℚ] epsilon)) : QW.carrier ⊗[ℚ] QW.carrier) ≠ 0 := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    exact mixedTensor_ne_zero
  exact h

example : QT.augmentation leftDirection = 0 := by
  change QT.augmentation (epsilon ⊗ₜ[ℚ] (1 : QW.carrier)) = 0
  rw [tensorProduct_augmentation_tmul]
  change (0 : ℚ) * QW.augmentation 1 = 0
  rw [zero_mul]

example : QT.order = 2 := rfl

example : RingHom.ker QT.augmentation.toRingHom ^ 3 = ⊥ := QT.augmentationKernel_pow_succ

/-- The left direction lies outside the square of the augmentation ideal of `QT`. -/
example : leftDirection ∉ RingHom.ker QT.augmentation.toRingHom ^ 2 := by
  intro h
  have he : epsilon ∈ RingHom.ker QW.augmentation.toRingHom ^ 2 :=
    (Algebra.TensorProduct.includeLeft_mem_ker_productMap_pow_iff QW.augmentation QW.augmentation
      2 epsilon).mp h
  have hn : RingHom.ker QW.augmentation.toRingHom ^ 2 = ⊥ := QW.augmentationKernel_pow_succ
  rw [hn] at he
  exact epsilon_ne_zero he

/-- Multiplication of the direction by `q`. -/
def scaleDirections (q : ℚ) : (Fin 1 → ℚ) →ₗ[ℚ] (Fin 1 → ℚ) := q • LinearMap.id

/-- The morphism `a + b ε ↦ a + q b ε` of `QW`. -/
def scaleMap (q : ℚ) : QW ⟶ QW := finiteSquareZeroMap ℚ (scaleDirections q)

theorem scaleMap_coefficient (q : ℚ) (z : QW.carrier) :
    ((forgetToCommAlgCat.map (scaleMap q)).hom z).down.snd 0 = q * z.down.snd 0 := by
  rw [scaleMap, finiteSquareZeroMap_apply, TrivSqZeroExt.snd_map]
  rfl

/-- The morphism `QT ⟶ QW` induced by the scalings by `2` and `3`. -/
def weightedDesc : QT ⟶ QW := tensorProductDesc (scaleMap 2) (scaleMap 3)

example : ((forgetToCommAlgCat.map weightedDesc).hom leftDirection).down.snd 0 = 2 := by
  have h : (forgetToCommAlgCat.map weightedDesc).hom leftDirection =
      (forgetToCommAlgCat.map (scaleMap 2)).hom epsilon :=
    congrArg (fun f : QW ⟶ QW => (forgetToCommAlgCat.map f).hom epsilon)
      (tensorProductIncludeLeft_comp_desc (scaleMap 2) (scaleMap 3))
  rw [h, scaleMap_coefficient]
  norm_num [epsilon]

example : ((forgetToCommAlgCat.map weightedDesc).hom rightDirection).down.snd 0 = 3 := by
  have h : (forgetToCommAlgCat.map weightedDesc).hom rightDirection =
      (forgetToCommAlgCat.map (scaleMap 3)).hom epsilon :=
    congrArg (fun f : QW ⟶ QW => (forgetToCommAlgCat.map f).hom epsilon)
      (tensorProductIncludeRight_comp_desc (scaleMap 2) (scaleMap 3))
  rw [h, scaleMap_coefficient]
  norm_num [epsilon]

/-- The element `3 + 5 ε` of `QW`. -/
def sampleLeft : QW.carrier := ULift.up (3, fun _ => (5 : ℚ))

/-- The scalar `2` of `trivialScalar ℚ`. -/
def twoScalar : (trivialScalar.{1} ℚ).carrier := ULift.up 2

example : ((forgetToCommAlgCat.map (tensorProductLeftUnit ℚ QW).hom).hom
    (twoScalar ⊗ₜ[ℚ] sampleLeft)).down.snd 0 = 10 := by
  rw [tensorProductLeftUnit_hom_tmul]
  change (2 : ℚ) * 5 = 10
  norm_num

example : ((forgetToCommAlgCat.map (tensorProductRightUnit ℚ QW).hom).hom
    (sampleLeft ⊗ₜ[ℚ] twoScalar)).down.fst = 6 := by
  rw [tensorProductRightUnit_hom_tmul]
  change (2 : ℚ) * 3 = 6
  norm_num

/-- The unique morphism from the scalars sends `2` to `2 + 0 ε`. -/
example : ((forgetToCommAlgCat.map (fromScalarCoefficient ℚ QW)).hom twoScalar).down.fst = 2 ∧
    ((forgetToCommAlgCat.map (fromScalarCoefficient ℚ QW)).hom twoScalar).down.snd 0 = 0 :=
  ⟨rfl, rfl⟩

/-- The inverse unit maps followed by the forward ones return `3 + 5 ε`. -/
example : (forgetToCommAlgCat.map (tensorProductLeftUnit ℚ QW).hom).hom
    ((forgetToCommAlgCat.map (tensorProductLeftUnit ℚ QW).inv).hom sampleLeft) = sampleLeft := by
  rw [tensorProductLeftUnit_inv_apply]
  exact (tensorProductLeftUnit_hom_tmul ℚ QW (ULift.up 1) sampleLeft).trans
    (one_smul ℚ sampleLeft)

example : (forgetToCommAlgCat.map (tensorProductRightUnit ℚ QW).hom).hom
    ((forgetToCommAlgCat.map (tensorProductRightUnit ℚ QW).inv).hom sampleLeft) = sampleLeft := by
  rw [tensorProductRightUnit_inv_apply]
  exact (tensorProductRightUnit_hom_tmul ℚ QW sampleLeft (ULift.up 1)).trans
    (one_smul ℚ sampleLeft)

end MathlibExtTest.RingTheory.AugmentedWeilAlgebra.TensorProduct
