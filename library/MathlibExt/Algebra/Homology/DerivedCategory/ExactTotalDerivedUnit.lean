/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.KInjectiveRightDerived
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.CategoryTheory.Functor.Derived.PointwiseRightDerived

/-!
# The total-derived unit of an exact coefficient functor

An exact coefficient functor already induces a functor on the derived category.
Its factorization through the homotopy localization is an isomorphism. Derived
uniqueness compares that functor with the canonical total right-derived functor
and makes the total-derived unit invertible on every homotopy-category object.
-/

@[expose] public noncomputable section

namespace CategoryTheory.Functor

open Limits

universe uC uD vC vD wC wD w

variable {C : Type uC} {D : Type uD} [Category.{vC} C] [Category.{vD} D]
  [Abelian C] [Abelian D] [EnoughInjectives C] [IsGrothendieckAbelian.{w} C]
  [HasDerivedCategory.{wC} C] [HasDerivedCategory.{wD} D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

local notation "FH" => F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh
local notation "W" => HomotopyCategory.quasiIso C (ComplexShape.up ℤ)
local notation "RF" => FH.totalRightDerived DerivedCategory.Qh W
local notation "uF" => FH.totalRightDerivedUnit DerivedCategory.Qh W

/-- The total-derived unit of an exact functor is invertible on every unbounded cochain model. -/
theorem isIso_totalRightDerivedUnit_app_of_exact
    (A : HomotopyCategory C (ComplexShape.up ℤ)) : IsIso (uF.app A) := by
  let e := F.mapDerivedCategoryFactorsh
  letI : F.mapDerivedCategory.IsRightDerivedFunctor e.inv W :=
    Functor.isRightDerivedFunctor_of_inverts W F.mapDerivedCategory e
  let χ := Functor.rightDerivedNatIso RF F.mapDerivedCategory uF e.inv W (Iso.refl FH)
  have h : uF.app A ≫ χ.hom.app (DerivedCategory.Qh.obj A) = e.inv.app A := by
    simpa only [Functor.rightDerivedNatIso_hom, Iso.refl_hom, NatTrans.id_app,
      Category.id_comp] using
      Functor.rightDerivedNatTrans_app RF F.mapDerivedCategory uF e.inv W (𝟙 FH) A
  letI : IsIso (χ.hom.app (DerivedCategory.Qh.obj A)) := inferInstance
  letI : IsIso (e.inv.app A) := inferInstance
  exact IsIso.of_isIso_fac_right h

end CategoryTheory.Functor
