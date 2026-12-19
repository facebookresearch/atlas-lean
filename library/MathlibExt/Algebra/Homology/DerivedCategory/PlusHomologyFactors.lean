/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import Mathlib.Algebra.Homology.DerivedCategory.Plus
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence

/-!
# Original homology readers in the bounded-below derived category

The native bounded-below localization preserves the original homology of a cochain
complex. Its comparison is obtained from the inclusion into the derived category and
the native homology factorization, and commutes with the original cochain maps.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CochainComplex.Plus

variable {E : Type*} [Category* E] [Abelian E] [HasDerivedCategory E]

/-- The homology of the localized original bounded-below complex is its original
cochain homology. -/
def homologyQIso (K : CochainComplex.Plus E) (n : ℤ) :
    (DerivedCategory.Plus.homologyFunctor E n).obj
        ((DerivedCategory.Plus.Q (C := E)).obj K) ≅ K.obj.homology n :=
  (DerivedCategory.homologyFunctor E n).mapIso
    ((DerivedCategory.Plus.QCompιIso E).app K) ≪≫
    (DerivedCategory.homologyFunctorFactors E n).app K.obj

/-- The bounded-below homology comparison preserves the original cochain-map
reader square. -/
theorem homologyQIso_hom_naturality {K L : CochainComplex.Plus E} (φ : K ⟶ L) (n : ℤ) :
    (DerivedCategory.Plus.homologyFunctor E n).map
        ((DerivedCategory.Plus.Q (C := E)).map φ) ≫ (homologyQIso L n).hom =
      (homologyQIso K n).hom ≫ HomologicalComplex.homologyMap φ.hom n := by
  let H := DerivedCategory.homologyFunctor E n
  let e := DerivedCategory.Plus.QCompιIso E
  have h₁ := congrArg H.map (e.hom.naturality φ)
  simp only [H.map_comp] at h₁
  have h₂ := (DerivedCategory.homologyFunctorFactors E n).hom.naturality φ.hom
  change (DerivedCategory.Plus.homologyFunctor E n).map
      ((DerivedCategory.Plus.Q (C := E)).map φ) ≫ H.map (e.hom.app L) =
    H.map (e.hom.app K) ≫ H.map (DerivedCategory.Q.map φ.hom) at h₁
  change H.map (DerivedCategory.Q.map φ.hom) ≫
      (DerivedCategory.homologyFunctorFactors E n).hom.app L.obj =
    (DerivedCategory.homologyFunctorFactors E n).hom.app K.obj ≫
      HomologicalComplex.homologyMap φ.hom n at h₂
  change (DerivedCategory.Plus.homologyFunctor E n).map
      ((DerivedCategory.Plus.Q (C := E)).map φ) ≫
      (H.map (e.hom.app L) ≫
        (DerivedCategory.homologyFunctorFactors E n).hom.app L.obj) =
    (H.map (e.hom.app K) ≫
      (DerivedCategory.homologyFunctorFactors E n).hom.app K.obj) ≫
      HomologicalComplex.homologyMap φ.hom n
  rw [← Category.assoc, h₁, Category.assoc, h₂, Category.assoc]

/-- The inverse homology chart commutes with the original cochain map. -/
theorem homologyQIso_inv_naturality {K L : CochainComplex.Plus E} (φ : K ⟶ L) (n : ℤ) :
    HomologicalComplex.homologyMap φ.hom n ≫ (homologyQIso L n).inv =
      (homologyQIso K n).inv ≫ (DerivedCategory.Plus.homologyFunctor E n).map
        ((DerivedCategory.Plus.Q (C := E)).map φ) := by
  calc
    _ = (homologyQIso K n).inv ≫
        ((homologyQIso K n).hom ≫ HomologicalComplex.homologyMap φ.hom n) ≫
          (homologyQIso L n).inv := by simp [Category.assoc]
    _ = (homologyQIso K n).inv ≫
        ((DerivedCategory.Plus.homologyFunctor E n).map
          ((DerivedCategory.Plus.Q (C := E)).map φ) ≫ (homologyQIso L n).hom) ≫
          (homologyQIso L n).inv := by rw [← homologyQIso_hom_naturality φ n]
    _ = _ := by simp [Category.assoc]

end CochainComplex.Plus
