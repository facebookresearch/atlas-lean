/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Shift.SingleFunctorsShiftUnitNaturality
public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence

/-!
# Shift naturality of the bounded derived single unit

The homotopy-category derived unit induces a morphism between its
postcomposed single families. Single-family and homology shifts give the
cohomological degree-shift square for its source and target.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory

namespace CategoryTheory.Functor

universe uC vC uD vD wC wD

variable {C : Type uC} [Category.{vC} C] [Abelian C] [EnoughInjectives C]
  [HasDerivedCategory.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
  (F : C ⥤ D) [F.Additive]

/-- The derived unit commutes with the degree shift of its single-object family. -/
lemma rightDerivedFunctorPlusUnith_single_shift_family (n : ℤ) (M : C) :
    let S := HomotopyCategory.Plus.singleFunctors C
    let P := F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh
    let G := DerivedCategory.Plus.Qh ⋙ F.rightDerivedFunctorPlus
    let H := DerivedCategory.Plus.homologyFunctor D 0
    (H.shift n).map (F.rightDerivedFunctorPlusUnith.app ((S.functor n).obj M)) ≫
        (H.shift n).map (((S.postcomp G).shiftIso (-n) n 0 (by omega)).inv.app M) ≫
        (H.shiftIso (-n) n 0 (by omega)).hom.app (((S.postcomp G).functor 0).obj M) =
      (H.shift n).map (((S.postcomp P).shiftIso (-n) n 0 (by omega)).inv.app M) ≫
        (H.shiftIso (-n) n 0 (by omega)).hom.app (((S.postcomp P).functor 0).obj M) ≫
        (H.shift 0).map (F.rightDerivedFunctorPlusUnith.app ((S.functor 0).obj M)) := by
  let S := HomotopyCategory.Plus.singleFunctors C
  let P := F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh
  let G := DerivedCategory.Plus.Qh ⋙ F.rightDerivedFunctorPlus
  let H := DerivedCategory.Plus.homologyFunctor D 0
  let f : S.postcomp P ⟶ S.postcomp G :=
    { hom := fun r => whiskerLeft (S.functor r) F.rightDerivedFunctorPlusUnith
      comm := fun r a b h =>
        SingleFunctors.postcompNatTrans_shift_compat S F.rightDerivedFunctorPlusUnith r a b h }
  simpa only [zero_add] using SingleFunctors.hom_shiftSequence_naturality H f 0 n M

end CategoryTheory.Functor
