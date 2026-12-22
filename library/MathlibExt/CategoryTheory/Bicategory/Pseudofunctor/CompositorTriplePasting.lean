/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor
public import Mathlib.CategoryTheory.Bicategory.Strict.Basic

/-!
# Full triple compositor pasting at prescribed source composites

Both full pseudofunctor comparison pastings retain the original target
associator. Explicitly chosen intermediate source arrows are transported
through the same comparison. Strictness is required only in the original
three-arrow equality theorem and its chosen-composite consequence.
-/

@[expose] public section

namespace CategoryTheory.Pseudofunctor

open Category Bicategory

universe w₁ v₁ u₁ w₂ v₂ u₂

variable {D : Type u₁} [Bicategory.{w₁, v₁} D] [Bicategory.Strict D]
  {E : Type u₂} [Bicategory.{w₂, v₂} E] (P : Pseudofunctor D E)

/-- First compare the source pair, then split both factors of that pair. -/
def tripleComparisonLeft {a b c d : D} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d)
    (t : a ⟶ d) (hs : (f ≫ g) ≫ h = t) :
    P.map t ≅ (P.map f ≫ P.map g) ≫ P.map h :=
  P.mapComp' (f ≫ g) h t hs ≪≫ whiskerRightIso (P.mapComp f g) (P.map h)

/-- The other original comparison retains the complete target associator. -/
def tripleComparisonRight {a b c d : D} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d)
    (t : a ⟶ d) (hs : f ≫ (g ≫ h) = t) :
    P.map t ≅ (P.map f ≫ P.map g) ≫ P.map h :=
  P.mapComp' f (g ≫ h) t hs ≪≫ whiskerLeftIso (P.map f) (P.mapComp g h) ≪≫
    (α_ (P.map f) (P.map g) (P.map h)).symm

/-- For a strict source bicategory, `tripleComparisonLeft` equals
`tripleComparisonRight` at the same prescribed three-arrow composite. -/
theorem tripleComparison_eq {a b c d : D} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d)
    (t : a ⟶ d) (hsL : (f ≫ g) ≫ h = t) (hsR : f ≫ (g ≫ h) = t) :
    P.tripleComparisonLeft f g h t hsL = P.tripleComparisonRight f g h t hsR := by
  apply Iso.ext
  have hPF := P.mapComp_assoc_left_hom f g h
  have hFull := congrArg (fun k => P.map₂ (eqToHom hsL.symm) ≫ k) hPF
  simpa only [tripleComparisonLeft, tripleComparisonRight, Pseudofunctor.mapComp',
    Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    PrelaxFunctor.map₂Iso_hom, Bicategory.Strict.associator_eqToIso,
    eqToIso.hom, PrelaxFunctor.map₂_eqToHom, Category.assoc, eqToHom_trans_assoc] using hFull

end CategoryTheory.Pseudofunctor

#print axioms CategoryTheory.Pseudofunctor.tripleComparison_eq

namespace CategoryTheory.Pseudofunctor

open Category Bicategory

universe w₁ v₁ u₁ w₂ v₂ u₂

variable {D : Type u₁} [Bicategory.{w₁, v₁} D]
  {E : Type u₂} [Bicategory.{w₂, v₂} E] (P : Pseudofunctor D E)

/-- If `hm : f ≫ g = m` and `ht : m ≫ h = t`, then
`P.mapComp' m h t ht ≪≫ whiskerRightIso (P.mapComp' f g m hm) (P.map h)`
equals `P.tripleComparisonLeft f g h t ((congrArg (fun k => k ≫ h) hm).trans ht)`. -/
theorem adjustedTripleComparisonLeft_eq {a b c d : D}
    (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d)
    (m : a ⟶ c) (t : a ⟶ d) (hm : f ≫ g = m) (ht : m ≫ h = t) :
    P.mapComp' m h t ht ≪≫ whiskerRightIso (P.mapComp' f g m hm) (P.map h) =
      P.tripleComparisonLeft f g h t ((congrArg (fun k => k ≫ h) hm).trans ht) := by
  cases hm
  simp only [tripleComparisonLeft, Pseudofunctor.mapComp'_eq_mapComp]

/-- If `hm : g ≫ h = m` and `ht : f ≫ m = t`, then
`P.mapComp' f m t ht ≪≫ whiskerLeftIso (P.map f) (P.mapComp' g h m hm) ≪≫
(α_ (P.map f) (P.map g) (P.map h)).symm`
equals `P.tripleComparisonRight f g h t ((congrArg (fun k => f ≫ k) hm).trans ht)`. -/
theorem adjustedTripleComparisonRight_eq {a b c d : D}
    (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d)
    (m : b ⟶ d) (t : a ⟶ d) (hm : g ≫ h = m) (ht : f ≫ m = t) :
    P.mapComp' f m t ht ≪≫ whiskerLeftIso (P.map f) (P.mapComp' g h m hm) ≪≫
        (α_ (P.map f) (P.map g) (P.map h)).symm =
      P.tripleComparisonRight f g h t ((congrArg (fun k => f ≫ k) hm).trans ht) := by
  cases hm
  simp only [tripleComparisonRight, Pseudofunctor.mapComp'_eq_mapComp]

variable [Bicategory.Strict D]

/-- For a strict source bicategory, the left and right comparisons built from
both prescribed pair composites are equal, retaining the target associator. -/
theorem adjustedTripleComparison_eq {a b c d : D}
    (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d)
    (mL : a ⟶ c) (mR : b ⟶ d) (t : a ⟶ d)
    (hmL : f ≫ g = mL) (hmR : g ≫ h = mR)
    (htL : mL ≫ h = t) (htR : f ≫ mR = t) :
    P.mapComp' mL h t htL ≪≫ whiskerRightIso (P.mapComp' f g mL hmL) (P.map h) =
      P.mapComp' f mR t htR ≪≫ whiskerLeftIso (P.map f) (P.mapComp' g h mR hmR) ≪≫
        (α_ (P.map f) (P.map g) (P.map h)).symm := by
  rw [P.adjustedTripleComparisonLeft_eq, P.adjustedTripleComparisonRight_eq]
  exact P.tripleComparison_eq f g h t _ _

end CategoryTheory.Pseudofunctor

#print axioms CategoryTheory.Pseudofunctor.adjustedTripleComparison_eq


universe uB vB wB uC vC wC

open CategoryTheory Bicategory
open scoped Bicategory

namespace CategoryTheory.Pseudofunctor

variable {B : Type uB} [Bicategory.{wB, vB} B]
  {C : Type uC} [Bicategory.{wC, vC} C] (Q : B ⥤ᵖ C)
  {a b c d : B} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d)

/-- The triple compositor move retains the SAME actual forward and reverse constraints. -/
@[reassoc]
theorem compositorTripleSwap :
    (Q.mapComp f (g ≫ h)).inv ≫ Q.map₂ (α_ f g h).inv ≫ (Q.mapComp (f ≫ g) h).hom =
      Q.map f ◁ (Q.mapComp g h).hom ≫ (α_ (Q.map f) (Q.map g) (Q.map h)).inv ≫
        (Q.mapComp f g).inv ▷ Q.map h := by
  rw [← cancel_epi (Q.mapComp f (g ≫ h)).hom]
  simp only [Iso.hom_inv_id_assoc, Q.mapComp_assoc_right_hom_assoc]
  simp

end CategoryTheory.Pseudofunctor
