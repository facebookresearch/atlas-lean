/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Module.TensorOuterMiddleModuleCoordinate
public import MathlibExt.Algebra.Category.ModuleCat.AlgebraScalarExtension

/-!
# The actual outer-middle module functor

For a `k`-algebra `A`, the coefficient module `X` is sent to the original
`A ⊗[k] (X ⊗[k] A)` with its constructed enveloping action. Its maps are the
same coefficient maps as the generic semiring API. The E-linear coordinate
gives a natural isomorphism to extension of scalars to `E = A ⊗[k] Aᵐᵒᵖ`.

The common carrier universe is `max u v w`. Commutative-ring and ring
hypotheses are used only to form the actual ModuleCat objects and categories.
-/

@[expose] public section
noncomputable section

open CategoryTheory
open scoped TensorProduct
open MulOpposite

namespace TensorProduct.OuterMiddleAction

universe u v w

variable (k : Type u) [CommRing k]
variable (A : Type v) [Ring A] [Algebra k A]

/-- The original outer-middle tensor, with its actual local enveloping-module structure. -/
def outerObject (X : ModuleCat.{max u v w} k) :
    ModuleCat.{max u v w} (A ⊗[k] Aᵐᵒᵖ) := by
  letI := outerModule k A X
  exact ModuleCat.of (A ⊗[k] Aᵐᵒᵖ) (A ⊗[k] (X ⊗[k] A))

/-- The E-linear coordinate is an isomorphism of the two actual ModuleCat objects. -/
def outerCoordinateIso (X : ModuleCat.{max u v w} k) :
    outerObject k A X ≅ (ModuleCat.algebraScalarExtension k (A ⊗[k] Aᵐᵒᵖ)).obj X := by
  letI := outerModule k A X
  exact (coordinateModuleEquiv k A X).toModuleIso

/-- The original coefficient map, presented through native E-linear base change. -/
def outerMap {X Y : ModuleCat.{max u v w} k} (f : X ⟶ Y) :
    outerObject k A X ⟶ outerObject k A Y :=
  (outerCoordinateIso k A X).hom ≫
    (ModuleCat.algebraScalarExtension k (A ⊗[k] Aᵐᵒᵖ)).map f ≫
    (outerCoordinateIso k A Y).inv

/-- This presentation has exactly the function of the frozen generic coefficient map. -/
@[simp]
theorem outerMap_apply {X Y : ModuleCat.{max u v w} k} (f : X ⟶ Y)
    (y : A ⊗[k] (X ⊗[k] A)) :
    outerMap k A f y = coefficientMap (AlgHom.id k A) f.hom y := by
  apply (TensorPower.outerTensorCoordinate k A Y).injective
  change TensorPower.outerTensorCoordinate k A Y
    ((TensorPower.outerTensorCoordinate k A Y).symm
      (f.hom.baseChange (A ⊗[k] Aᵐᵒᵖ)
        (TensorPower.outerTensorCoordinate k A X y))) =
      TensorPower.outerTensorCoordinate k A Y (coefficientMap (AlgHom.id k A) f.hom y)
  calc
    TensorPower.outerTensorCoordinate k A Y
        ((TensorPower.outerTensorCoordinate k A Y).symm
          (f.hom.baseChange (A ⊗[k] Aᵐᵒᵖ) (TensorPower.outerTensorCoordinate k A X y))) =
        f.hom.baseChange (A ⊗[k] Aᵐᵒᵖ) (TensorPower.outerTensorCoordinate k A X y) :=
      LinearEquiv.apply_symm_apply _ _
    _ = TensorPower.outerTensorCoordinate k A Y (coefficientMap (AlgHom.id k A) f.hom y) :=
      (coefficientMap_coordinate_baseChange f.hom y).symm

/-- The actual outer-middle tensors and coefficient maps form a functor. -/
def outerFunctor :
    ModuleCat.{max u v w} k ⥤ ModuleCat.{max u v w} (A ⊗[k] Aᵐᵒᵖ) where
  obj := outerObject k A
  map := outerMap k A
  map_id X := by
    change (outerCoordinateIso k A X).hom ≫
      (ModuleCat.algebraScalarExtension k (A ⊗[k] Aᵐᵒᵖ)).map (𝟙 X) ≫
        (outerCoordinateIso k A X).inv = 𝟙 (outerObject k A X)
    rw [(ModuleCat.algebraScalarExtension k (A ⊗[k] Aᵐᵒᵖ)).map_id X,
      Category.id_comp, Iso.hom_inv_id]
  map_comp f g := by
    simp only [outerMap, (ModuleCat.algebraScalarExtension k (A ⊗[k] Aᵐᵒᵖ)).map_comp f g,
      Category.assoc, Iso.inv_hom_id_assoc]

/-- The genuine coordinate components give the natural isomorphism to scalar extension. -/
def outerFunctorCoordinateIso :
    outerFunctor k A ≅ ModuleCat.algebraScalarExtension k (A ⊗[k] Aᵐᵒᵖ) := by
  refine NatIso.ofComponents (fun X => ?_) ?_
  · change outerObject k A X ≅
      (ModuleCat.algebraScalarExtension k (A ⊗[k] Aᵐᵒᵖ)).obj X
    exact outerCoordinateIso k A X
  · intro X Y f
    change outerMap k A f ≫ (outerCoordinateIso k A Y).hom =
      (outerCoordinateIso k A X).hom ≫
        (ModuleCat.algebraScalarExtension k (A ⊗[k] Aᵐᵒᵖ)).map f
    simp only [outerMap, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The functor map retains the original pure coefficient formula. -/
@[simp]
theorem outerFunctor_map_tmul {X Y : ModuleCat.{max u v w} k} (f : X ⟶ Y)
    (a b : A) (x : X) :
    (outerFunctor k A).map f (a ⊗ₜ[k] (x ⊗ₜ[k] b)) =
      a ⊗ₜ[k] (f x ⊗ₜ[k] b) := by
  letI := outerModule k A X
  letI := outerModule k A Y
  change (outerMap k A f).hom (a ⊗ₜ[k] (x ⊗ₜ[k] b)) =
    a ⊗ₜ[k] (f.hom x ⊗ₜ[k] b)
  have hmap : (outerMap k A f).hom (a ⊗ₜ[k] (x ⊗ₜ[k] b)) =
      (coefficientMap (AlgHom.id k A) f.hom (a ⊗ₜ[k] (x ⊗ₜ[k] b)) :
        A ⊗[k] (Y ⊗[k] A)) := outerMap_apply k A f _
  have hcoeff :
      (coefficientMap (AlgHom.id k A) f.hom (a ⊗ₜ[k] (x ⊗ₜ[k] b)) :
        A ⊗[k] (Y ⊗[k] A)) = a ⊗ₜ[k] (f.hom x ⊗ₜ[k] b) := by
    simpa only [AlgHom.id_apply] using coefficientMap_tmul (AlgHom.id k A) f.hom a b x
  exact Eq.trans hmap hcoeff

/-- The natural coordinate is the original pure enveloping coordinate. -/
@[simp]
theorem outerFunctorCoordinateIso_hom_tmul (X : ModuleCat.{max u v w} k)
    (a b : A) (x : X) :
    (outerFunctorCoordinateIso k A).hom.app X (a ⊗ₜ[k] (x ⊗ₜ[k] b)) =
      (a ⊗ₜ[k] op b) ⊗ₜ[k] x := by
  letI := outerModule k A X
  change (outerCoordinateIso k A X).hom.hom (a ⊗ₜ[k] (x ⊗ₜ[k] b)) =
    (a ⊗ₜ[k] op b) ⊗ₜ[k] x
  change (coordinateModuleEquiv k A X (a ⊗ₜ[k] (x ⊗ₜ[k] b)) :
    (A ⊗[k] Aᵐᵒᵖ) ⊗[k] X) = (a ⊗ₜ[k] op b) ⊗ₜ[k] x
  exact coordinateModuleEquiv_tmul k A X a b x

/-- Additivity comes from the native scalar-extension maps through the actual natural coordinate. -/
instance outerFunctor_additive : (outerFunctor.{u, v, w} k A).Additive :=
  Functor.additive_of_iso (outerFunctorCoordinateIso k A).symm

end TensorProduct.OuterMiddleAction
