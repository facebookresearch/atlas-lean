/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


module

public import MathlibExt.Algebra.Homology.Hochschild.CotangentCoefficientData
public import MathlibExt.Algebra.Category.CommAlgCat.Cotangent
public import MathlibExt.Algebra.Category.ModuleCat.TensorBifunctor
public import Mathlib.LinearAlgebra.TensorProduct.Tower

/-! # Coefficient cotangent objects and tensor coordinates -/

@[expose] public section
noncomputable section

open CategoryTheory
open scoped TensorProduct

universe u v w

namespace ModuleCat.Algebra.Hochschild.Symmetric.RationalProperShuffle.AugmentedAlgebra

variable (k : Type u) [CommRing k] (B : CommAlgCat.{max u v} k)
  (M : Type w) [AddCommGroup M] [Module k M] [Module B M]
  [SMulCommClass k B M] [IsScalarTower k B M]

attribute [local instance] coefficientModule coefficientCommutes coefficientTower
attribute [local instance] CommAlgCat.cotangentAlgebra CommAlgCat.cotangentScalarTower

/-- The scalar tower of a coefficient module along an augmentation.

For `P → B`, the action on `M` restricted through the augmentation gives `IsScalarTower P B
M`. -/
local instance coefficientThroughTarget (P : Over B) : IsScalarTower P.left B M :=
  IsScalarTower.of_compHom P.left B M

/-- Commutation of source and target coefficient actions.

For `P → B`, the induced `P`-action on the `B`-module `M` commutes with the `B`-action. -/
local instance coefficientSourceTargetCommutes (P : Over B) : SMulCommClass P.left B M where
  smul_comm p b m := by
    change P.hom.hom p • (b • m) = b • (P.hom.hom p • m)
    exact smul_comm (P.hom.hom p) b m

/-- The left-coefficient tensor functor on cotangent modules.

For `P → B`, this is the `B`-module `M ⊗[B] (B ⊗[P] Ω[P/k])`, with `M` in the left tensor
factor. -/
def nativeCoefficientFunctor : Over B ⥤ ModuleCat.{max u v w} B :=
  CommAlgCat.cotangentFunctor k B ⋙
    (ModuleCat.tensorBifunctorAt.{max u v, w, max u v} B).obj (ModuleCat.of B M)

/-- The ground restriction of the coefficient cotangent functor.

Apply the left-coefficient tensor functor over `B` and restrict its scalar action along `k →
B`. -/
def nativeGroundCoefficientFunctor : Over B ⥤ ModuleCat.{max u v w} k :=
  nativeCoefficientFunctor k B M ⋙ ModuleCat.restrictScalars (algebraMap k B)

/-- The coefficient scalar-tower cancellation for cotangent modules.

For `P → B`, the ground-linear equivalence `M ⊗[B] (B ⊗[P] Ω[P/k]) ≃ₗ[k] M ⊗[P] Ω[P/k]`
multiplies the middle scalar into the coefficient. -/
def coefficientTensorCancellation (P : Over B) :
    M ⊗[B] (B ⊗[P.left] KaehlerDifferential k P.left) ≃ₗ[k]
      M ⊗[P.left] KaehlerDifferential k P.left :=
  (TensorProduct.AlgebraTensorModule.cancelBaseChange
    P.left B B M (KaehlerDifferential k P.left)).restrictScalars k

/-- The tensor coordinates of ground-restricted coefficient cotangents.

The ground-restricted coefficient cotangent object is linearly equivalent to the same tensor
carrier `M ⊗[B] (B ⊗[P] Ω[P/k])`, with its given compatible ground action. -/
def nativeCoefficientRestrictionEquiv (P : Over B) :
    (nativeGroundCoefficientFunctor k B M).obj P ≃ₗ[k]
      M ⊗[B] (B ⊗[P.left] KaehlerDifferential k P.left) where
  toFun := id
  invFun := id
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  map_add' := fun _ _ => rfl
  map_smul' r x := by
    let T := M ⊗[B] (B ⊗[P.left] KaehlerDifferential k P.left)
    let y : T := x
    change (algebraMap k B r) • y = (RingHom.id k r) • y
    exact IsScalarTower.algebraMap_smul B r y

/-- The comparison with the lifted coefficient cotangent target.

Scalar restriction, tensor cancellation, and the coefficient carrier lift identify the ground
coefficient tensor object with the cotangent target `ULift.{u}(M ⊗[P] Ω[P/k])`. -/
def nativeCoefficientLevelIso (P : Over B) :
    (nativeGroundCoefficientFunctor k B M).obj P ≅ cotangentModule k B M P :=
  ((nativeCoefficientRestrictionEquiv k B M P).trans
    ((coefficientTensorCancellation k B M P).trans
      (ULift.moduleEquiv : ULift.{u} (M ⊗[P.left] KaehlerDifferential k P.left) ≃ₗ[k]
        M ⊗[P.left] KaehlerDifferential k P.left).symm)).toModuleIso

omit [SMulCommClass k B M] in
/-- The differential-tensor value of the coefficient cotangent comparison.

The comparison sends `m ⊗ (b ⊗ dp)` to `up((b • m) ⊗ dp)`. This coordinate formula is stated
without a rational scalar assumption. -/
theorem nativeCoefficientLevelIso_tmul_D (P : Over B) (m : M) (b : B) (p : P.left) :
    (nativeCoefficientLevelIso k B M P).hom.hom
      (m ⊗ₜ[B] (b ⊗ₜ[P.left] KaehlerDifferential.D k P.left p)) =
        ULift.up ((b • m) ⊗ₜ[P.left] KaehlerDifferential.D k P.left p) := rfl

/-- The unit-middle value of the coefficient cotangent comparison.

The comparison sends `m ⊗ (1 ⊗ dp)` to `up(m ⊗ dp)`. -/
theorem nativeCoefficientLevelIso_one_D (P : Over B) (m : M) (p : P.left) :
    (nativeCoefficientLevelIso k B M P).hom.hom
      (m ⊗ₜ[B] ((1 : B) ⊗ₜ[P.left] KaehlerDifferential.D k P.left p)) =
        ULift.up (m ⊗ₜ[P.left] KaehlerDifferential.D k P.left p) := by
  let z : M ⊗[P.left] KaehlerDifferential k P.left := m ⊗ₜ[P.left] KaehlerDifferential.D k P.left p
  have h : (1 : B) • m = m := one_smul B m
  have ht : ((1 : B) • m) ⊗ₜ[P.left] KaehlerDifferential.D k P.left p = z :=
    congrArg (fun m' : M => m' ⊗ₜ[P.left] KaehlerDifferential.D k P.left p) h
  exact (nativeCoefficientLevelIso_tmul_D k B M P m 1 p).trans (congrArg ULift.up ht)

/-- The inverse differential-tensor value of the cotangent comparison.

The inverse comparison sends `up(m ⊗ dp)` to `m ⊗ (1 ⊗ dp)`. -/
theorem nativeCoefficientLevelIso_inv_D (P : Over B) (m : M) (p : P.left) :
    (nativeCoefficientLevelIso k B M P).inv.hom
      (ULift.up (m ⊗ₜ[P.left] KaehlerDifferential.D k P.left p)) =
        m ⊗ₜ[B] ((1 : B) ⊗ₜ[P.left] KaehlerDifferential.D k P.left p) := by
  let e := nativeCoefficientLevelIso k B M P
  let x : (nativeGroundCoefficientFunctor k B M).obj P :=
    m ⊗ₜ[B] ((1 : B) ⊗ₜ[P.left] KaehlerDifferential.D k P.left p)
  have h : e.hom.hom x = ULift.up (m ⊗ₜ[P.left] KaehlerDifferential.D k P.left p) :=
    nativeCoefficientLevelIso_one_D k B M P m p
  exact (congrArg e.inv.hom h.symm).trans (ModuleCat.inv_hom_apply e x)

omit [Module k M] [SMulCommClass k B M] [IsScalarTower k B M] in
/-- The differential formula for a ground coefficient cotangent map.

For `f : P → Q` over `B`, the map sends `m ⊗ (1 ⊗ dp)` to `m ⊗ (1 ⊗ d(f(p)))`. -/
theorem nativeGroundCoefficientFunctor_map_D {P Q : Over B} (f : P ⟶ Q) (m : M) (p : P.left) :
    ((nativeGroundCoefficientFunctor k B M).map f).hom
      (m ⊗ₜ[B] ((1 : B) ⊗ₜ[P.left] KaehlerDifferential.D k P.left p)) =
        m ⊗ₜ[B] ((1 : B) ⊗ₜ[Q.left] KaehlerDifferential.D k Q.left (f.left.hom p)) := by
  change m ⊗ₜ[B] (CommAlgCat.cotangentMap k B f).hom
      ((1 : B) ⊗ₜ[P.left] KaehlerDifferential.D k P.left p) = _
  have hTensor := CommAlgCat.cotangentMap_tensor k B f (1 : B) p
  dsimp only [CommAlgCat.cotangentTensor] at hTensor
  exact congrArg (fun x : B ⊗[Q.left] KaehlerDifferential k Q.left => m ⊗ₜ[B] x) hTensor

end ModuleCat.Algebra.Hochschild.Symmetric.RationalProperShuffle.AugmentedAlgebra
