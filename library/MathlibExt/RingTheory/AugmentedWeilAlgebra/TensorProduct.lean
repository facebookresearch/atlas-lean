/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.AugmentedWeilAlgebra.SquareZero
public import MathlibExt.RingTheory.TensorProduct.Augmentation
public import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
public import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Tensor products of augmented Weil algebras

The tensor product `tensorProduct 𝕜 A B` of augmented Weil algebras has carrier
`A.carrier ⊗[𝕜] B.carrier`, augmentation
`Algebra.TensorProduct.productMap A.augmentation B.augmentation`, which sends `a ⊗ₜ b` to
`A.augmentation a * B.augmentation b`, and order `A.order + B.order`. With the inclusions
`a ↦ a ⊗ₜ 1` and `b ↦ 1 ⊗ₜ b` it is a binary coproduct: the morphism induced by `f : A ⟶ C` and
`g : B ⟶ C` sends `a ⊗ₜ b` to `f a * g b`. The field `trivialScalar 𝕜` is initial, through the
algebra maps `x ↦ algebraMap 𝕜 W.carrier x.down`, so the category has finite coproducts; it is a
unit for the tensor product on both sides, with inverse algebra maps `a ↦ ULift.up 1 ⊗ₜ a` and
`a ↦ a ⊗ₜ ULift.up 1`.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace AugmentedWeilAlgebra

universe u v

variable (𝕜 : Type v) [Field 𝕜]

/-- The tensor product of augmented Weil algebras `A` and `B`: carrier
`A.carrier ⊗[𝕜] B.carrier`, augmentation
`Algebra.TensorProduct.productMap A.augmentation B.augmentation`
(`a ⊗ₜ b ↦ A.augmentation a * B.augmentation b`) and order `A.order + B.order`. -/
def tensorProduct (A B : AugmentedWeilAlgebra.{u} 𝕜) : AugmentedWeilAlgebra.{u} 𝕜 where
  carrier := CommAlgCat.of 𝕜 (A.carrier ⊗[𝕜] B.carrier)
  augmentation := Algebra.TensorProduct.productMap A.augmentation B.augmentation
  moduleFinite := inferInstance
  order := A.order + B.order
  augmentationKernel_pow_succ :=
    Algebra.TensorProduct.productMap_ker_pow_eq_bot A.augmentation B.augmentation
      A.augmentationKernel_pow_succ B.augmentationKernel_pow_succ

/-- `(tensorProduct 𝕜 A B).augmentation (a ⊗ₜ b) = A.augmentation a * B.augmentation b`. -/
@[simp]
theorem tensorProduct_augmentation_tmul (A B : AugmentedWeilAlgebra.{u} 𝕜) (a : A.carrier)
    (b : B.carrier) :
    (tensorProduct 𝕜 A B).augmentation (a ⊗ₜ[𝕜] b) = A.augmentation a * B.augmentation b :=
  rfl

/-- The morphism `A ⟶ tensorProduct 𝕜 A B` with algebra map
`Algebra.TensorProduct.includeLeft`, `a ↦ a ⊗ₜ 1`. -/
def tensorProductIncludeLeft (A B : AugmentedWeilAlgebra.{u} 𝕜) : A ⟶ tensorProduct 𝕜 A B :=
  homMk Algebra.TensorProduct.includeLeft
    (Algebra.TensorProduct.productMap_left A.augmentation B.augmentation)

/-- The morphism `B ⟶ tensorProduct 𝕜 A B` with algebra map
`Algebra.TensorProduct.includeRight`, `b ↦ 1 ⊗ₜ b`. -/
def tensorProductIncludeRight (A B : AugmentedWeilAlgebra.{u} 𝕜) : B ⟶ tensorProduct 𝕜 A B :=
  homMk Algebra.TensorProduct.includeRight
    (Algebra.TensorProduct.productMap_right A.augmentation B.augmentation)

variable {𝕜}

/-- The morphism `tensorProduct 𝕜 A B ⟶ C` induced by `f : A ⟶ C` and `g : B ⟶ C`, with algebra
map `Algebra.TensorProduct.productMap`, `a ⊗ₜ b ↦ f a * g b`. -/
def tensorProductDesc {A B C : AugmentedWeilAlgebra.{u} 𝕜} (f : A ⟶ C) (g : B ⟶ C) :
    tensorProduct 𝕜 A B ⟶ C :=
  let f' : A.carrier →ₐ[𝕜] C.carrier := (forgetToCommAlgCat.map f).hom
  let g' : B.carrier →ₐ[𝕜] C.carrier := (forgetToCommAlgCat.map g).hom
  homMk (Algebra.TensorProduct.productMap f' g') (by
    have hf : C.augmentation.comp f' = A.augmentation := augmentation_comm f
    have hg : C.augmentation.comp g' = B.augmentation := augmentation_comm g
    have h : C.augmentation.comp (Algebra.TensorProduct.productMap f' g') =
        Algebra.TensorProduct.productMap A.augmentation B.augmentation := by
      rw [Algebra.TensorProduct.comp_productMap, hf, hg]
    exact h)

/-- The algebra map of `tensorProductDesc f g` sends `a ⊗ₜ b` to `f a * g b`. -/
@[simp]
theorem tensorProductDesc_tmul {A B C : AugmentedWeilAlgebra.{u} 𝕜} (f : A ⟶ C) (g : B ⟶ C)
    (a : A.carrier) (b : B.carrier) :
    (forgetToCommAlgCat.map (tensorProductDesc f g)).hom (a ⊗ₜ[𝕜] b) =
      (forgetToCommAlgCat.map f).hom a * (forgetToCommAlgCat.map g).hom b :=
  rfl

/-- `tensorProductIncludeLeft 𝕜 A B ≫ tensorProductDesc f g = f`. -/
@[simp]
theorem tensorProductIncludeLeft_comp_desc {A B C : AugmentedWeilAlgebra.{u} 𝕜}
    (f : A ⟶ C) (g : B ⟶ C) :
    tensorProductIncludeLeft 𝕜 A B ≫ tensorProductDesc f g = f := by
  apply hom_ext
  exact Algebra.TensorProduct.productMap_left
    (forgetToCommAlgCat.map f).hom (forgetToCommAlgCat.map g).hom

/-- `tensorProductIncludeRight 𝕜 A B ≫ tensorProductDesc f g = g`. -/
@[simp]
theorem tensorProductIncludeRight_comp_desc {A B C : AugmentedWeilAlgebra.{u} 𝕜}
    (f : A ⟶ C) (g : B ⟶ C) :
    tensorProductIncludeRight 𝕜 A B ≫ tensorProductDesc f g = g := by
  apply hom_ext
  exact Algebra.TensorProduct.productMap_right
    (forgetToCommAlgCat.map f).hom (forgetToCommAlgCat.map g).hom

/-- Two morphisms `tensorProduct 𝕜 A B ⟶ C` that agree after composition with both inclusions
are equal. -/
@[ext]
theorem tensorProduct_hom_ext (A B C : AugmentedWeilAlgebra.{u} 𝕜)
    {f g : tensorProduct 𝕜 A B ⟶ C}
    (hl : tensorProductIncludeLeft 𝕜 A B ≫ f = tensorProductIncludeLeft 𝕜 A B ≫ g)
    (hr : tensorProductIncludeRight 𝕜 A B ≫ f = tensorProductIncludeRight 𝕜 A B ≫ g) :
    f = g := by
  apply hom_ext
  apply Algebra.TensorProduct.ext
  · exact congrArg (fun h : A ⟶ C => (forgetToCommAlgCat.map h).hom) hl
  · exact congrArg (fun h : B ⟶ C => (forgetToCommAlgCat.map h).hom) hr

/-- The binary cofan with point `tensorProduct 𝕜 A B` and legs `tensorProductIncludeLeft 𝕜 A B`
and `tensorProductIncludeRight 𝕜 A B`. -/
def tensorProductCofan (A B : AugmentedWeilAlgebra.{u} 𝕜) : BinaryCofan A B :=
  BinaryCofan.mk (tensorProductIncludeLeft 𝕜 A B) (tensorProductIncludeRight 𝕜 A B)

/-- `tensorProduct 𝕜 A B` with its two inclusions is a binary coproduct of `A` and `B`; the
morphism induced by `f : A ⟶ C` and `g : B ⟶ C` is `tensorProductDesc f g`. -/
def tensorProductIsBinaryCoproduct (A B : AugmentedWeilAlgebra.{u} 𝕜) :
    IsColimit (tensorProductCofan A B) :=
  BinaryCofan.IsColimit.mk _ (fun f g => tensorProductDesc f g)
    (fun f g => tensorProductIncludeLeft_comp_desc f g)
    (fun f g => tensorProductIncludeRight_comp_desc f g)
    (fun f g m hl hr => by
      apply tensorProduct_hom_ext A B
      · exact hl.trans (tensorProductIncludeLeft_comp_desc f g).symm
      · exact hr.trans (tensorProductIncludeRight_comp_desc f g).symm)

variable (𝕜)

/-- The morphism `trivialScalar 𝕜 ⟶ W` with algebra map `x ↦ algebraMap 𝕜 W.carrier x.down`. -/
def fromScalarCoefficient (W : AugmentedWeilAlgebra.{u} 𝕜) : trivialScalar.{u} 𝕜 ⟶ W :=
  homMk ((Algebra.ofId 𝕜 W.carrier).comp ULift.algEquiv.toAlgHom) (by
    apply AlgHom.ext
    intro x
    exact W.augmentation.commutes x.down)

/-- `trivialScalar 𝕜` is an initial augmented Weil algebra: every morphism
`trivialScalar 𝕜 ⟶ W` equals `fromScalarCoefficient 𝕜 W`. -/
def scalarCoefficientIsInitial : IsInitial (trivialScalar.{u} 𝕜) :=
  IsInitial.ofUniqueHom (fromScalarCoefficient 𝕜) (fun W f => by
    apply hom_ext
    apply AlgHom.ext
    intro x
    exact (forgetToCommAlgCat.map f).hom.commutes x.down)

/-- Augmented Weil algebras have an initial object, `trivialScalar 𝕜`. -/
instance hasInitial : HasInitial (AugmentedWeilAlgebra.{u} 𝕜) :=
  (scalarCoefficientIsInitial.{u} 𝕜).hasInitial

/-- Every pair `A`, `B` has a binary coproduct, with colimit cocone `tensorProductCofan A B`. -/
instance hasBinaryCoproduct (A B : AugmentedWeilAlgebra.{u} 𝕜) : HasBinaryCoproduct A B :=
  ⟨⟨⟨tensorProductCofan A B, tensorProductIsBinaryCoproduct A B⟩⟩⟩

/-- Augmented Weil algebras have all binary coproducts. -/
instance hasBinaryCoproducts : HasBinaryCoproducts (AugmentedWeilAlgebra.{u} 𝕜) :=
  hasBinaryCoproducts_of_hasColimit_pair _

/-- Augmented Weil algebras have all finite coproducts, from the initial object and binary
coproducts. -/
instance hasFiniteCoproducts : HasFiniteCoproducts (AugmentedWeilAlgebra.{u} 𝕜) :=
  hasFiniteCoproducts_of_has_binary_and_initial

/-- The left unit isomorphism `tensorProduct 𝕜 (trivialScalar 𝕜) A ≅ A`: its algebra map sends
`x ⊗ₜ a` to `x.down • a`, and its inverse algebra map sends `a` to `ULift.up 1 ⊗ₜ a`. -/
def tensorProductLeftUnit (A : AugmentedWeilAlgebra.{u} 𝕜) :
    tensorProduct 𝕜 (trivialScalar 𝕜) A ≅ A :=
  isoMk
    ((Algebra.TensorProduct.congr
      (ULift.algEquiv : ULift.{u} 𝕜 ≃ₐ[𝕜] 𝕜) (AlgEquiv.refl : A.carrier ≃ₐ[𝕜] A.carrier)).trans
      (Algebra.TensorProduct.lid 𝕜 A.carrier)) (by
    apply Algebra.TensorProduct.ext'
    intro r a
    let r' : ULift.{u} 𝕜 := r
    change A.augmentation ((Algebra.TensorProduct.lid 𝕜 A.carrier)
      ((Algebra.TensorProduct.congr
        (ULift.algEquiv : ULift.{u} 𝕜 ≃ₐ[𝕜] 𝕜)
        (AlgEquiv.refl : A.carrier ≃ₐ[𝕜] A.carrier)) (r' ⊗ₜ[𝕜] a))) =
      Algebra.TensorProduct.productMap
        (ULift.algEquiv.toAlgHom : ULift.{u} 𝕜 →ₐ[𝕜] 𝕜) A.augmentation
        (r' ⊗ₜ[𝕜] a)
    rw [Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul,
      Algebra.TensorProduct.lid_tmul, Algebra.TensorProduct.productMap_apply_tmul]
    change A.augmentation (r'.down • a) = r'.down * A.augmentation a
    simp [Algebra.smul_def])

/-- The algebra map of `(tensorProductLeftUnit 𝕜 A).hom` sends `x ⊗ₜ a` to `x.down • a`. -/
@[simp]
theorem tensorProductLeftUnit_hom_tmul (A : AugmentedWeilAlgebra.{u} 𝕜)
    (x : (trivialScalar.{u} 𝕜).carrier) (a : A.carrier) :
    (forgetToCommAlgCat.map (tensorProductLeftUnit 𝕜 A).hom).hom (x ⊗ₜ[𝕜] a) = x.down • a :=
  rfl

/-- The algebra map of `(tensorProductLeftUnit 𝕜 A).inv` sends `a` to `ULift.up 1 ⊗ₜ a`. -/
@[simp]
theorem tensorProductLeftUnit_inv_apply (A : AugmentedWeilAlgebra.{u} 𝕜) (a : A.carrier) :
    (forgetToCommAlgCat.map (tensorProductLeftUnit 𝕜 A).inv).hom a =
      (ULift.up 1 : (trivialScalar.{u} 𝕜).carrier) ⊗ₜ[𝕜] a :=
  rfl

/-- The right unit isomorphism `tensorProduct 𝕜 A (trivialScalar 𝕜) ≅ A`: its algebra map sends
`a ⊗ₜ x` to `x.down • a`, and its inverse algebra map sends `a` to `a ⊗ₜ ULift.up 1`. -/
def tensorProductRightUnit (A : AugmentedWeilAlgebra.{u} 𝕜) :
    tensorProduct 𝕜 A (trivialScalar 𝕜) ≅ A :=
  isoMk
    ((Algebra.TensorProduct.congr (AlgEquiv.refl : A.carrier ≃ₐ[𝕜] A.carrier)
      (ULift.algEquiv : ULift.{u} 𝕜 ≃ₐ[𝕜] 𝕜)).trans
      (Algebra.TensorProduct.rid 𝕜 𝕜 A.carrier)) (by
    apply Algebra.TensorProduct.ext'
    intro a r
    let r' : ULift.{u} 𝕜 := r
    change A.augmentation ((Algebra.TensorProduct.rid 𝕜 𝕜 A.carrier)
      ((Algebra.TensorProduct.congr (AlgEquiv.refl : A.carrier ≃ₐ[𝕜] A.carrier)
        (ULift.algEquiv : ULift.{u} 𝕜 ≃ₐ[𝕜] 𝕜)) (a ⊗ₜ[𝕜] r'))) =
      Algebra.TensorProduct.productMap A.augmentation
        (ULift.algEquiv.toAlgHom : ULift.{u} 𝕜 →ₐ[𝕜] 𝕜)
        (a ⊗ₜ[𝕜] r')
    rw [Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul,
      Algebra.TensorProduct.rid_tmul, Algebra.TensorProduct.productMap_apply_tmul]
    change A.augmentation (r'.down • a) = A.augmentation a * r'.down
    simp [Algebra.smul_def, mul_comm])

/-- The algebra map of `(tensorProductRightUnit 𝕜 A).hom` sends `a ⊗ₜ x` to `x.down • a`. -/
@[simp]
theorem tensorProductRightUnit_hom_tmul (A : AugmentedWeilAlgebra.{u} 𝕜) (a : A.carrier)
    (x : (trivialScalar.{u} 𝕜).carrier) :
    (forgetToCommAlgCat.map (tensorProductRightUnit 𝕜 A).hom).hom (a ⊗ₜ[𝕜] x) = x.down • a :=
  rfl

/-- The algebra map of `(tensorProductRightUnit 𝕜 A).inv` sends `a` to `a ⊗ₜ ULift.up 1`. -/
@[simp]
theorem tensorProductRightUnit_inv_apply (A : AugmentedWeilAlgebra.{u} 𝕜) (a : A.carrier) :
    (forgetToCommAlgCat.map (tensorProductRightUnit 𝕜 A).inv).hom a =
      a ⊗ₜ[𝕜] (ULift.up 1 : (trivialScalar.{u} 𝕜).carrier) :=
  rfl

end AugmentedWeilAlgebra
