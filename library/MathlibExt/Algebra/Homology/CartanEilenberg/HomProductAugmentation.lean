/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Category.Grp.Limits
public import MathlibExt.Algebra.Homology.CartanEilenberg.MixedResolutionTotalShape
public import MathlibExt.Algebra.Homology.CartanEilenberg.ResolutionAxisTotal
public import MathlibExt.Algebra.Homology.ProjectiveHomInjectiveTotalComparison
public meta import Lean.Elab.Tactic.Omega

/-!
# Product total comparisons for two resolution augmentations

Take Hom from a projective resolution into a complex resolved in each
cochain degree. Totalize the two nonnegative resolution indices at fixed
coefficient degree, then take the product total across the integer degree
and the combined resolution degree. The two augmentation maps keep the
same combined resolution degree and use the signed native totals.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex HomologicalComplex₂

universe v u

namespace CategoryTheory.ProjectiveResolution

local notation "cN" => ComplexShape.down ℕ
local notation "cZ" => ComplexShape.down ℤ

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- At a fixed coefficient degree, form the opposite Hom bicomplex with the
coefficient resolution index first and the projective index second. -/
abbrev groupedHomBicomplex (K : ChainComplex C ℕ) :
    ChainComplex Cᵒᵖ ℕ ⥤ HomologicalComplex₂ (AddCommGrpCat.{v}ᵒᵖ) cN cN :=
  (oppositeHomColumns K).mapHomologicalComplex cN

/-- Total of the two nonnegative resolution directions at one coefficient degree.
The inner projective differential carries the sign of the coefficient resolution degree. -/
abbrev groupedHomTotal (K : ChainComplex C ℕ) :
    ChainComplex Cᵒᵖ ℕ ⥤ ChainComplex (AddCommGrpCat.{v}ᵒᵖ) ℕ :=
  groupedHomBicomplex K ⋙ totalFunctor (AddCommGrpCat.{v}ᵒᵖ) cN cN cN

/-- If the coefficient resolution is supported in degree zero, the grouped
total is naturally the projective Hom complex with that coefficient. -/
def groupedHomTotalSingleIso (K : ChainComplex C ℕ) :
    ChainComplex.single₀ Cᵒᵖ ⋙ groupedHomTotal K ≅ oppositeHomColumns K := by
  let S := ChainComplex.single₀ Cᵒᵖ
  let H := oppositeHomColumns K
  let B := groupedHomBicomplex K
  let T := totalFunctor (AddCommGrpCat.{v}ᵒᵖ) cN cN cN
  let J := ChainComplex.single₀ (ChainComplex (AddCommGrpCat.{v}ᵒᵖ) ℕ)
  exact (Functor.associator S B T).symm ≪≫
    CategoryTheory.Functor.isoWhiskerRight (singleMapHomologicalComplex H cN 0) T ≪≫
    Functor.associator H J T ≪≫
    CategoryTheory.Functor.isoWhiskerLeft H
      (outerSingleDownNatTotalNatIso (C := (AddCommGrpCat.{v}ᵒᵖ))) ≪≫
    Functor.rightUnitor H

/-- Naturality in the coefficient resolution of the augmentation in the
projective argument. -/
def groupedProjectiveAugmentation {X : C} (P : ProjectiveResolution X) :
    groupedHomTotal P.complex ⟶ (preadditiveCoyoneda.obj (op X)).op.mapHomologicalComplex cN :=
  totalAugmentationNatTransDownNat (groupedHomBicomplex P.complex)
    ((preadditiveCoyoneda.obj (op X)).op.mapHomologicalComplex cN)
    ((oppositeHomColumnsMap P.π ≫ (oppositeHomColumnsSingleIso X).hom).mapHomologicalComplex cN)

/-- Evaluation of the natural augmentation is the same native finite-row map. -/
theorem groupedProjectiveAugmentation_app {X : C} (P : ProjectiveResolution X)
    (U : CochainComplex C ℕ) :
    (groupedProjectiveAugmentation P).app U.op =
      totalAugmentationDownNat (P.injectiveHomColumnAugmentation U) :=
  rfl

/-- Resolution-first convention with the same coefficient-degree sign on the
resolution differential. -/
scoped instance naturalIntegerTotalShape : TotalComplexShape cN cZ cZ where
  π i := (i.1 : ℤ) + i.2
  ε₁ i := i.2.negOnePow
  ε₂ _ := 1
  rel₁ {s s'} hs q := by
    change s' + 1 = s at hs
    change ((s' : ℤ) + q) + 1 = (s : ℤ) + q
    omega
  rel₂ s {q q'} hq := by
    change q' + 1 = q at hq
    change ((s : ℤ) + q') + 1 = (s : ℤ) + q
    omega
  ε₂_ε₁ := by
    intro _ _ q q' _ hq
    change ((q' : ℤ) + 1 = q) at hq
    change ((1 : ℤˣ) * q'.negOnePow = (-q.negOnePow) * 1)
    rw [← hq, Int.negOnePow_succ]
    simp

/-- The two axis orders retain the same signs on the corresponding
differentials, so their flip has unit coefficient on every summand. -/
scoped instance integerNaturalTotalShapeSymmetry : TotalComplexShapeSymmetry cZ cN cZ where
  symm q s := add_comm (s : ℤ) q
  σ _ _ := 1
  σ_ε₁ _ _ := rfl
  σ_ε₂ q _ _ _ := by
    change (1 : ℤˣ) * q.negOnePow = q.negOnePow * 1
    rw [one_mul, mul_one]

/-- Combine the two resolution axes of the double Hom complex before
totalizing the coefficient degree. -/
abbrev groupedHomWithCoefficients (K : ChainComplex C ℕ)
    (I : HomologicalComplex₂ Cᵒᵖ cZ cN) : HomologicalComplex₂ (AddCommGrpCat.{v}ᵒᵖ) cZ cN :=
  ((groupedHomTotal K).mapHomologicalComplex cZ).obj I

/-- The actual opposite Hom complex with the original coefficient complex. -/
abbrev projectiveHomWithCoefficients (K : ChainComplex C ℕ) (A : ChainComplex Cᵒᵖ ℤ) :
    HomologicalComplex₂ (AddCommGrpCat.{v}ᵒᵖ) cZ cN :=
  ((oppositeHomColumns K).mapHomologicalComplex cZ).obj A

/-- The augmentation in the coefficient argument, at every coefficient and
combined resolution degree of the native double complexes. -/
def groupedCoefficientAugmentation (K : ChainComplex C ℕ)
    (I : HomologicalComplex₂ Cᵒᵖ cZ cN) {A : ChainComplex Cᵒᵖ ℤ}
    (a : I.flip.X 0 ⟶ A) (ha : ∀ q : ℤ, (I.X q).d 1 0 ≫ a.f q = 0) :
    groupedHomWithCoefficients K I ⟶ projectiveHomWithCoefficients K A :=
  ((groupedHomTotal K).mapHomologicalComplex cZ).map (resolutionAxisAugmentation I a ha) ≫
    (Functor.mapHomologicalComplexCompIso (groupedHomTotalSingleIso K) cZ).hom.app A

/-- The opposite Hom complex from the resolved object into the supplied coefficients. -/
abbrev representedHomWithCoefficients (X : C) (I : HomologicalComplex₂ Cᵒᵖ cZ cN) :
    HomologicalComplex₂ (AddCommGrpCat.{v}ᵒᵖ) cZ cN :=
  (((preadditiveCoyoneda.obj (op X)).op.mapHomologicalComplex cN).mapHomologicalComplex cZ).obj I

/-- The augmentation in the projective argument, applied to every coefficient degree. -/
def groupedResolutionAugmentation {X : C} (P : ProjectiveResolution X)
    (I : HomologicalComplex₂ Cᵒᵖ cZ cN) :
    groupedHomWithCoefficients P.complex I ⟶ representedHomWithCoefficients X I :=
  ((groupedProjectiveAugmentation P).mapHomologicalComplex cZ).app I

/-- The comparison between the resolution-first and coefficient-first product totals. -/
def resolutionProductTotalFlipIso (L : HomologicalComplex₂ (AddCommGrpCat.{v}ᵒᵖ) cZ cN) :
    (L.flip.total cZ).unop ≅ resolutionProductTotal L :=
  (HomologicalComplex.unopFunctor AddCommGrpCat.{v} cZ).mapIso (L.totalFlipIso cZ).symm.op

/-- The comparison from the product total with the original coefficients
to the product total that resolves both arguments. -/
def coefficientProductComparison (K : ChainComplex C ℕ)
    (I : HomologicalComplex₂ Cᵒᵖ cZ cN) {A : ChainComplex Cᵒᵖ ℤ}
    (a : I.flip.X 0 ⟶ A) (ha : ∀ q : ℤ, (I.X q).d 1 0 ≫ a.f q = 0) :
    resolutionProductTotal (projectiveHomWithCoefficients K A) ⟶
      resolutionProductTotal (groupedHomWithCoefficients K I) :=
  (HomologicalComplex.unopFunctor AddCommGrpCat.{v} cZ).map
    (total.map (groupedCoefficientAugmentation K I a ha) cZ).op

/-- The comparison from the product total of Hom out of the resolved object
to the product total that resolves both arguments. -/
def representedProductComparison {X : C} (P : ProjectiveResolution X)
    (I : HomologicalComplex₂ Cᵒᵖ cZ cN) :
    resolutionProductTotal (representedHomWithCoefficients X I) ⟶
      resolutionProductTotal (groupedHomWithCoefficients P.complex I) :=
  (HomologicalComplex.unopFunctor AddCommGrpCat.{v} cZ).map
    (total.map (groupedResolutionAugmentation P I) cZ).op

end CategoryTheory.ProjectiveResolution
