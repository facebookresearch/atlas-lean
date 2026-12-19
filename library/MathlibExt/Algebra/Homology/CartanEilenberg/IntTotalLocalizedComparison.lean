/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Homology.CartanEilenberg.IntTotalResolutionModelNaturality

/-!
# Localized comparison of actual bounded integer CE totals

Each original termwise bound earns its actual total augmentation isomorphism
in the native bounded-above derived category. The resulting comparison has
independently chosen source and target bounds, and is represented by every
supplied bicomplex map respecting the original stored augmentations.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂

universe u v w

namespace CategoryTheory.CartanEilenbergResolutionInt

variable {C : Type u} [Category.{v} C] [Abelian C]
  {A B : ChainComplex C ℤ}

/-- The bound is a witness of the boundedness property of the same original
cochain complex, and does not change its native minus-category object. -/
theorem originalCochainMinus_bound_independent (b b' : ℤ)
    (hA : ∀ p : ℤ, p < b → IsZero (A.X p))
    (hA' : ∀ p : ℤ, p < b' → IsZero (A.X p)) :
    originalCochainMinus A b hA = originalCochainMinus A b' hA' := rfl

/-- Valid bounds leave the actual cochain total object unchanged. -/
theorem totalCochainMinus_bound_independent (Q : CartanEilenbergResolutionInt A)
    [Q.bicomplex.HasTotal (ComplexShape.down ℤ)] (b b' : ℤ)
    (hA : ∀ p : ℤ, p < b → IsZero (A.X p))
    (hA' : ∀ p : ℤ, p < b' → IsZero (A.X p)) :
    Q.totalCochainMinus b hA = Q.totalCochainMinus b' hA' := rfl

variable [HasDerivedCategory.{w} C]

/-- Compare two actual totals through their earned localized augmentations.
The two supplied bounds are independent witnesses on the original complex. -/
def localizedTotalComparisonIso (P Q : CartanEilenbergResolutionInt A)
    [P.bicomplex.HasTotal (ComplexShape.down ℤ)]
    [Q.bicomplex.HasTotal (ComplexShape.down ℤ)]
    [(resolutionZeroTarget A).HasTotal (ComplexShape.down ℤ)]
    (bP bQ : ℤ)
    (hP : ∀ p : ℤ, p < bP → IsZero (A.X p))
    (hQ : ∀ p : ℤ, p < bQ → IsZero (A.X p)) :
    (DerivedCategory.Minus.Q C).obj (P.totalCochainMinus bP hP) ≅
      (DerivedCategory.Minus.Q C).obj (Q.totalCochainMinus bQ hQ) :=
  P.localizedTotalAugmentationIso bP hP ≪≫
    (Q.localizedTotalAugmentationIso bQ hQ).symm

@[reassoc]
theorem localizedTotalComparisonIso_hom_augmentation
    (P Q : CartanEilenbergResolutionInt A)
    [P.bicomplex.HasTotal (ComplexShape.down ℤ)]
    [Q.bicomplex.HasTotal (ComplexShape.down ℤ)]
    [(resolutionZeroTarget A).HasTotal (ComplexShape.down ℤ)]
    (bP bQ : ℤ)
    (hP : ∀ p : ℤ, p < bP → IsZero (A.X p))
    (hQ : ∀ p : ℤ, p < bQ → IsZero (A.X p)) :
    (localizedTotalComparisonIso P Q bP bQ hP hQ).hom ≫
        (Q.localizedTotalAugmentationIso bQ hQ).hom =
      (P.localizedTotalAugmentationIso bP hP).hom := by
  let L := DerivedCategory.Minus.Q C
  let X := L.obj (originalCochainMinus A bP hP)
  let eP : L.obj (P.totalCochainMinus bP hP) ≅ X :=
    P.localizedTotalAugmentationIso bP hP
  let eQ : L.obj (Q.totalCochainMinus bQ hQ) ≅ X :=
    Q.localizedTotalAugmentationIso bQ hQ
  change (eP.hom ≫ eQ.inv) ≫ eQ.hom = eP.hom
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

@[simp]
theorem localizedTotalComparisonIso_refl (P : CartanEilenbergResolutionInt A)
    [P.bicomplex.HasTotal (ComplexShape.down ℤ)]
    [(resolutionZeroTarget A).HasTotal (ComplexShape.down ℤ)]
    (b : ℤ) (hA : ∀ p : ℤ, p < b → IsZero (A.X p)) :
    localizedTotalComparisonIso P P b b hA hA = Iso.refl _ := by
  apply Iso.ext
  exact (P.localizedTotalAugmentationIso b hA).hom_inv_id

/-- Three actual totals satisfy the comparison cocycle at three independent
valid bounds on the original complex. -/
theorem localizedTotalComparisonIso_trans (P Q R : CartanEilenbergResolutionInt A)
    [P.bicomplex.HasTotal (ComplexShape.down ℤ)]
    [Q.bicomplex.HasTotal (ComplexShape.down ℤ)]
    [R.bicomplex.HasTotal (ComplexShape.down ℤ)]
    [(resolutionZeroTarget A).HasTotal (ComplexShape.down ℤ)]
    (bP bQ bR : ℤ)
    (hP : ∀ p : ℤ, p < bP → IsZero (A.X p))
    (hQ : ∀ p : ℤ, p < bQ → IsZero (A.X p))
    (hR : ∀ p : ℤ, p < bR → IsZero (A.X p)) :
    localizedTotalComparisonIso P Q bP bQ hP hQ ≪≫
        localizedTotalComparisonIso Q R bQ bR hQ hR =
      localizedTotalComparisonIso P R bP bR hP hR := by
  apply Iso.ext
  let L := DerivedCategory.Minus.Q C
  let X := L.obj (originalCochainMinus A bP hP)
  let eP : L.obj (P.totalCochainMinus bP hP) ≅ X :=
    P.localizedTotalAugmentationIso bP hP
  let eQ : L.obj (Q.totalCochainMinus bQ hQ) ≅ X :=
    Q.localizedTotalAugmentationIso bQ hQ
  let eR : L.obj (R.totalCochainMinus bR hR) ≅ X :=
    R.localizedTotalAugmentationIso bR hR
  change (eP.hom ≫ eQ.inv) ≫ (eQ.hom ≫ eR.inv) = eP.hom ≫ eR.inv
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

omit [HasDerivedCategory.{w} C] in
private theorem originalCochainMinusMap_id (b b' : ℤ)
    (hA : ∀ p : ℤ, p < b → IsZero (A.X p))
    (hA' : ∀ p : ℤ, p < b' → IsZero (A.X p)) :
    originalCochainMinusMap (𝟙 A) b b' hA hA' =
      𝟙 (originalCochainMinus A b hA) := by
  apply ObjectProperty.hom_ext
  exact (ChainComplex.cochainComplexEquivalence C).functor.map_id A

/-- Every supplied augmentation-compatible bicomplex map represents the
comparison after localization of its actual bounded total map. -/
theorem localizedTotalMap_eq_localizedTotalComparisonIso
    (P Q : CartanEilenbergResolutionInt A)
    [P.bicomplex.HasTotal (ComplexShape.down ℤ)]
    [Q.bicomplex.HasTotal (ComplexShape.down ℤ)]
    [(resolutionZeroTarget A).HasTotal (ComplexShape.down ℤ)]
    (t : P.bicomplex ⟶ Q.bicomplex)
    (ht : colZeroMap t ≫ Q.aug = P.aug) (bP bQ : ℤ)
    (hP : ∀ p : ℤ, p < bP → IsZero (A.X p))
    (hQ : ∀ p : ℤ, p < bQ → IsZero (A.X p)) :
    (DerivedCategory.Minus.Q C).map (P.totalCochainMinusMap Q t bP bQ hP hQ) =
      (localizedTotalComparisonIso P Q bP bQ hP hQ).hom := by
  let L := DerivedCategory.Minus.Q C
  let X := originalCochainMinus A bP hP
  let eP : L.obj (P.totalCochainMinus bP hP) ≅ L.obj X :=
    P.localizedTotalAugmentationIso bP hP
  let eQ : L.obj (Q.totalCochainMinus bQ hQ) ≅ L.obj X :=
    Q.localizedTotalAugmentationIso bQ hQ
  let a : X ⟶ X := originalCochainMinusMap (𝟙 A) bP bQ hP hQ
  let m : L.obj (P.totalCochainMinus bP hP) ⟶ L.obj (Q.totalCochainMinus bQ hQ) :=
    L.map (P.totalCochainMinusMap Q t bP bQ hP hQ)
  have hs : colZeroMap t ≫ Q.aug = P.aug ≫ 𝟙 A :=
    ht.trans (Category.comp_id _).symm
  have ha : a = 𝟙 X := originalCochainMinusMap_id bP bQ hP hQ
  have hmap : L.map a = 𝟙 (L.obj X) := (L.congr_map ha).trans (L.map_id X)
  have h : m ≫ eQ.hom = eP.hom ≫ L.map a :=
    P.localizedTotalAugmentationIso_naturality Q (𝟙 A) t hs bP bQ hP hQ
  have hm : m ≫ eQ.hom = eP.hom :=
    h.trans ((congrArg (fun f => eP.hom ≫ f) hmap).trans (Category.comp_id _))
  change m = (localizedTotalComparisonIso P Q bP bQ hP hQ).hom
  apply (cancel_mono eQ.hom).1
  exact hm.trans (P.localizedTotalComparisonIso_hom_augmentation Q bP bQ hP hQ).symm

/-- Actual original maps and two compatible bicomplex maps give the localized
comparison square, with independent valid bounds for all four CE models. -/
@[reassoc]
theorem localizedTotalComparisonIso_naturality
    (PA QA : CartanEilenbergResolutionInt A)
    (PB QB : CartanEilenbergResolutionInt B)
    [PA.bicomplex.HasTotal (ComplexShape.down ℤ)]
    [QA.bicomplex.HasTotal (ComplexShape.down ℤ)]
    [PB.bicomplex.HasTotal (ComplexShape.down ℤ)]
    [QB.bicomplex.HasTotal (ComplexShape.down ℤ)]
    [(resolutionZeroTarget A).HasTotal (ComplexShape.down ℤ)]
    [(resolutionZeroTarget B).HasTotal (ComplexShape.down ℤ)]
    (f : A ⟶ B) (t : PA.bicomplex ⟶ PB.bicomplex)
    (z : QA.bicomplex ⟶ QB.bicomplex)
    (ht : colZeroMap t ≫ PB.aug = PA.aug ≫ f)
    (hz : colZeroMap z ≫ QB.aug = QA.aug ≫ f)
    (bPA bQA bPB bQB : ℤ)
    (hPA : ∀ p : ℤ, p < bPA → IsZero (A.X p))
    (hQA : ∀ p : ℤ, p < bQA → IsZero (A.X p))
    (hPB : ∀ p : ℤ, p < bPB → IsZero (B.X p))
    (hQB : ∀ p : ℤ, p < bQB → IsZero (B.X p)) :
    (DerivedCategory.Minus.Q C).map
        (PA.totalCochainMinusMap PB t bPA bPB hPA hPB) ≫
        (localizedTotalComparisonIso PB QB bPB bQB hPB hQB).hom =
      (localizedTotalComparisonIso PA QA bPA bQA hPA hQA).hom ≫
        (DerivedCategory.Minus.Q C).map
          (QA.totalCochainMinusMap QB z bQA bQB hQA hQB) := by
  let L := DerivedCategory.Minus.Q C
  let X := L.obj (originalCochainMinus A bPA hPA)
  let Y := L.obj (originalCochainMinus B bPB hPB)
  let ePA : L.obj (PA.totalCochainMinus bPA hPA) ≅ X :=
    PA.localizedTotalAugmentationIso bPA hPA
  let eQA : L.obj (QA.totalCochainMinus bQA hQA) ≅ X :=
    QA.localizedTotalAugmentationIso bQA hQA
  let ePB : L.obj (PB.totalCochainMinus bPB hPB) ≅ Y :=
    PB.localizedTotalAugmentationIso bPB hPB
  let eQB : L.obj (QB.totalCochainMinus bQB hQB) ≅ Y :=
    QB.localizedTotalAugmentationIso bQB hQB
  let a : X ⟶ Y := L.map (originalCochainMinusMap f bPA bPB hPA hPB)
  let u : L.obj (PA.totalCochainMinus bPA hPA) ⟶ L.obj (PB.totalCochainMinus bPB hPB) :=
    L.map (PA.totalCochainMinusMap PB t bPA bPB hPA hPB)
  let v : L.obj (QA.totalCochainMinus bQA hQA) ⟶ L.obj (QB.totalCochainMinus bQB hQB) :=
    L.map (QA.totalCochainMinusMap QB z bQA bQB hQA hQB)
  have hP : u ≫ ePB.hom = ePA.hom ≫ a :=
    PA.localizedTotalAugmentationIso_naturality PB f t ht bPA bPB hPA hPB
  have hQ : v ≫ eQB.hom = eQA.hom ≫ a :=
    QA.localizedTotalAugmentationIso_naturality QB f z hz bQA bQB hQA hQB
  have hInv : eQA.inv ≫ v = a ≫ eQB.inv := by
    simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id,
      Iso.inv_hom_id_assoc] using congrArg (fun k => eQA.inv ≫ k ≫ eQB.inv) hQ
  change u ≫ (ePB.hom ≫ eQB.inv) = (ePA.hom ≫ eQA.inv) ≫ v
  exact (Category.assoc u ePB.hom eQB.inv).symm.trans
    ((congrArg (fun k => k ≫ eQB.inv) hP).trans
      ((Category.assoc ePA.hom a eQB.inv).trans
        ((congrArg (fun k => ePA.hom ≫ k) hInv.symm).trans
          (Category.assoc ePA.hom eQA.inv v).symm)))

end CategoryTheory.CartanEilenbergResolutionInt
