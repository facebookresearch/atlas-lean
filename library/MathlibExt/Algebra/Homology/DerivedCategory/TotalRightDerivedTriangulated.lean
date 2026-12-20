/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.KInjectiveRightDerivedTriangulated
public import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusUnboundedComparison

/-!
# Triangulation of the canonical total right-derived functor

For an additive coefficient functor out of a Grothendieck abelian category,
K-injective resolutions and the canonical total-derived unit give a triangulated
functor on the unbounded derived category. The structural property is derived,
using its universal unit and K-injective resolutions.
-/

@[expose] public noncomputable section

namespace CategoryTheory.Functor

open Limits

universe uC uD vC vD wC wD w

variable {C : Type uC} {D : Type uD} [Category.{vC} C] [Category.{vD} D]
  [Abelian C] [Abelian D] [EnoughInjectives C] [IsGrothendieckAbelian.{w} C]
  [HasDerivedCategory.{wC} C] [HasDerivedCategory.{wD} D]
  (F : C ⥤ D) [F.Additive]

/-- K-injective resolutions earn triangulation of the canonical total right
derived functor on all unbounded derived inputs. -/
theorem totalRightDerived_isTriangulated_of_isGrothendieckAbelian :
    (((F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).totalRightDerived
      DerivedCategory.Qh (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))).IsTriangulated) :=
  Functor.isTriangulated_rightDerived_of_kInjective_resolutions
    (CochainComplex.exists_quasiIso_isKInjective_of_isGrothendieckAbelian (C := C))
    (F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
    ((F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).totalRightDerived
      DerivedCategory.Qh (HomotopyCategory.quasiIso C (ComplexShape.up ℤ)))
    ((F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).totalRightDerivedUnit
      DerivedCategory.Qh (HomotopyCategory.quasiIso C (ComplexShape.up ℤ)))

end CategoryTheory.Functor
