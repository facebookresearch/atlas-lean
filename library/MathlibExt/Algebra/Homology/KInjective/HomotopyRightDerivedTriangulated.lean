/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/

module

public import MathlibExt.Algebra.Homology.KInjective.HomotopyDerivability
public import Mathlib.CategoryTheory.Functor.Derived.RightDerivedCommShift
public import Mathlib.CategoryTheory.Localization.DerivabilityStructure.DerivesTriangulated

/-!
# Triangulated right-derived functors through K-injective models

The K-injective homotopy subcategory is triangulated and gives pointwise
right-derived functors. The total right-derived functor and its universal unit
inherit shift compatibility. The derived functor is triangulated when the
original homotopy functor is triangulated.

## References

* N. Spaltenstein, *Resolutions of unbounded complexes*, Compositio Math. 65 (1988).
* C. Serpé, *Resolution of unbounded complexes in Grothendieck categories*,
  J. Pure Appl. Algebra 177 (2003), 103–112.
* Mathlib's localization derivability structures and K-injective homotopy categories.
-/

@[expose] public section

noncomputable section

universe wD w vH uH v u

open CategoryTheory CategoryTheory.Limits

namespace HomotopyCategory.KInjectiveResolution

variable (C : Type u) [Category.{v} C] [Abelian C]
  [IsGrothendieckAbelian.{w} C] [HasDerivedCategory.{wD} C]


variable {H : Type uH} [Category.{vH} H]

/-- The total right-derived functor obtained through K-injective homotopy models. -/
def totalRightDerived (F : HomotopyCategory C (ComplexShape.up ℤ) ⥤ H) :
    DerivedCategory C ⥤ H :=
  letI : F.HasPointwiseRightDerivedFunctor (weakEquivalences C) :=
    hasPointwiseRightDerivedFunctor C F
  F.totalRightDerived
    (show HomotopyCategory C (ComplexShape.up ℤ) ⥤ DerivedCategory C from
      DerivedCategory.Qh) (weakEquivalences C)

/-- The universal unit of the canonical total right-derived functor. -/
def totalRightDerivedUnit (F : HomotopyCategory C (ComplexShape.up ℤ) ⥤ H) :
    F ⟶ (show HomotopyCategory C (ComplexShape.up ℤ) ⥤ DerivedCategory C from
      DerivedCategory.Qh) ⋙ totalRightDerived C F :=
  letI : F.HasPointwiseRightDerivedFunctor (weakEquivalences C) :=
    hasPointwiseRightDerivedFunctor C F
  F.totalRightDerivedUnit
    (show HomotopyCategory C (ComplexShape.up ℤ) ⥤ DerivedCategory C from
      DerivedCategory.Qh) (weakEquivalences C)

instance totalRightDerived_isRightDerivedFunctor
    (F : HomotopyCategory C (ComplexShape.up ℤ) ⥤ H) :
    (totalRightDerived C F).IsRightDerivedFunctor
      (totalRightDerivedUnit C F) (weakEquivalences C) := by
  letI : F.HasPointwiseRightDerivedFunctor (weakEquivalences C) :=
    hasPointwiseRightDerivedFunctor C F
  change (F.totalRightDerived
    (show HomotopyCategory C (ComplexShape.up ℤ) ⥤ DerivedCategory C from
      DerivedCategory.Qh) (weakEquivalences C)).IsRightDerivedFunctor
        (F.totalRightDerivedUnit
          (show HomotopyCategory C (ComplexShape.up ℤ) ⥤ DerivedCategory C from
            DerivedCategory.Qh) (weakEquivalences C)) (weakEquivalences C)
  infer_instance

section Shift

variable [HasShift H ℤ]
  (F : HomotopyCategory C (ComplexShape.up ℤ) ⥤ H) [F.CommShift ℤ]

/-- The shift structure is the structure induced by the universal unit. -/
instance totalRightDerived_commShift : (totalRightDerived C F).CommShift ℤ :=
  Functor.IsRightDerivedFunctor.commShift (totalRightDerived C F)
    (totalRightDerivedUnit C F) (weakEquivalences C) ℤ

/-- The universal unit commutes with the induced shifts. -/
instance totalRightDerivedUnit_commShift :
    NatTrans.CommShift (totalRightDerivedUnit C F) ℤ :=
  Functor.IsRightDerivedFunctor.natTrans_commShift (totalRightDerived C F)
    (totalRightDerivedUnit C F) (weakEquivalences C) ℤ

end Shift

section Triangulated

variable [HasZeroObject H] [HasShift H ℤ] [Preadditive H]
  [∀ (n : ℤ), (shiftFunctor H n).Additive] [Pretriangulated H]
  (F : HomotopyCategory C (ComplexShape.up ℤ) ⥤ H)
  [F.CommShift ℤ] [F.IsTriangulated]

/-- Any universal right-derived functor of a triangulated homotopy
functor is triangulated when its universal unit is shift-compatible. -/
theorem isTriangulated_of_isRightDerivedFunctor
    {RF : DerivedCategory C ⥤ H} [RF.CommShift ℤ]
    (α : F ⟶ (show HomotopyCategory C (ComplexShape.up ℤ) ⥤ DerivedCategory C from
      DerivedCategory.Qh) ⋙ RF) [NatTrans.CommShift α ℤ]
    [RF.IsRightDerivedFunctor α (weakEquivalences C)] : RF.IsTriangulated := by
  letI : (localizer C).functor.CommShift ℤ :=
    inferInstanceAs ((property C).ι.CommShift ℤ)
  letI : (localizer C).functor.IsTriangulated :=
    inferInstanceAs ((property C).ι.IsTriangulated)
  exact (derives C F).isTriangulated_of_isRightDerivedFunctor α

/-- The total right-derived functor is triangulated with its induced shift structure. -/
theorem totalRightDerived_isTriangulated : (totalRightDerived C F).IsTriangulated :=
  isTriangulated_of_isRightDerivedFunctor C F (totalRightDerivedUnit C F)


end Triangulated

end HomotopyCategory.KInjectiveResolution
