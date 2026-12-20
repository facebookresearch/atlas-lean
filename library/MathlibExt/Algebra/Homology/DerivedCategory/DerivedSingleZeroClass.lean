/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusSingle

/-!
# Coefficient classes in degree-zero derived cohomology

For a left-exact additive functor `F`, its canonical degree-zero derived-single
comparison transports a coefficient morphism `z : P ⟶ F.obj A` to a cohomology morphism.
Projection back recovers `z`, so a nonzero coefficient
morphism stays nonzero. Naturality uses the coefficient map `F.map f`.
-/

@[expose] public section

namespace CategoryTheory.Functor

open Limits

universe uC uD vC vD wC wD

variable {C : Type uC} {D : Type uD} [Category.{vC} C] [Category.{vD} D]
  [Abelian C] [Abelian D] [EnoughInjectives C]
  [HasDerivedCategory.{wC} C] [HasDerivedCategory.{wD} D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]

/-- Transport a coefficient morphism through the inverse of the
canonical degree-zero derived-single comparison. -/
noncomputable def derivedSingleZeroClass {P : D} (A : C) (z : P ⟶ F.obj A) :
    P ⟶ (DerivedCategory.Plus.homologyFunctor D 0).obj
      (F.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.singleFunctor C 0).obj A)) :=
  z ≫ F.rightDerivedFunctorPlusZeroIso.inv.app A

/-- The canonical coefficient projection reads the coefficient
morphism exactly, including its sign and scalar value. -/
@[reassoc]
theorem derivedSingleZeroClass_projection {P : D} (A : C) (z : P ⟶ F.obj A) :
    F.derivedSingleZeroClass A z ≫ F.rightDerivedFunctorPlusZeroIso.hom.app A = z := by
  simp only [derivedSingleZeroClass, Category.assoc, Iso.inv_hom_id_app, Category.comp_id]

/-- A nonzero coefficient class is nonzero in degree-zero
derived cohomology under this canonical comparison. -/
theorem derivedSingleZeroClass_ne_zero {P : D} (A : C) (z : P ⟶ F.obj A)
    (hz : z ≠ 0) : F.derivedSingleZeroClass A z ≠ 0 := by
  intro h
  apply hz
  rw [← F.derivedSingleZeroClass_projection A z, h, Limits.zero_comp]

/-- The transported class commutes with the coefficient map
and the induced cohomology map of the derived-single morphism. -/
@[reassoc]
theorem derivedSingleZeroClass_naturality {P : D} {A B : C} (f : A ⟶ B)
    (z : P ⟶ F.obj A) :
    F.derivedSingleZeroClass A z ≫
        (DerivedCategory.Plus.homologyFunctor D 0).map
          (F.rightDerivedFunctorPlus.map ((DerivedCategory.Plus.singleFunctor C 0).map f)) =
      F.derivedSingleZeroClass B (z ≫ F.map f) := by
  dsimp only [derivedSingleZeroClass]
  simpa only [Functor.comp_map, Category.assoc] using congrArg (fun q => z ≫ q)
    (F.rightDerivedFunctorPlusZeroIso.inv.naturality f).symm

end CategoryTheory.Functor
