/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Sites.Pullback
public import Mathlib.CategoryTheory.Sites.CartesianMonoidal
public import Mathlib.CategoryTheory.Sites.LeftExact

/-!
# Universal section maps for inverse image

A source sheaf, a target sheaf, and an arrow to the pushforward exhibit an inverse image when
the arrow transposes to an isomorphism. Such presentations are closed under binary products when
inverse image preserves finite products.
-/

open CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory CartesianMonoidalCategory
@[expose] public noncomputable section
namespace SheafOfModules.InverseImage
open SheafOfModules.InverseImage
variable {C D : Type 1} [Category.{0} C] [Category.{1} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D} (F : C ⥤ D) [F.IsContinuous J K]
local notation "L" => F.sheafPullback (Type 1) J K
local notation "R" => F.sheafPushforwardContinuous (Type 1) J K
local notation "A" => F.sheafAdjunctionContinuous (Type 1) J K

/-- A map to a type-sheaf pushforward exhibited as the unit of inverse image up to a specified
isomorphism. -/
structure UnitPair (P : Sheaf J (Type 1)) (Q : Sheaf K (Type 1)) where
  /-- The original map into the pushforward. -/
  unit : P ⟶ (R).obj Q
  /-- The identification of the inverse image with the target. -/
  comparison : (L).obj P ≅ Q
  /-- The identification sends the adjunction unit to the original map. -/
  fac : (A).unit.app P ≫ (R).map comparison.hom = unit

variable {F}
namespace UnitPair
variable {P P' : Sheaf J (Type 1)} {Q Q' T : Sheaf K (Type 1)}

/-- Transpose a morphism out of a presented carrier via the chosen inverse-image adjunction. -/
def equiv (j : UnitPair F P Q) (T : Sheaf K (Type 1)) :
    (Q ⟶ T) ≃ (P ⟶ (R).obj T) :=
  (Iso.homCongr j.comparison.symm (Iso.refl T)).trans ((A).homEquiv P T)

/-- Transposition from a presented carrier is composition with its specified unit. -/
theorem equiv_apply (j : UnitPair F P Q) (a : Q ⟶ T) :
    j.equiv T a = j.unit ≫ (R).map a := by
  change (A).homEquiv _ _ ((j.comparison.hom ≫ a) ≫ 𝟙 T) = _
  rw [Category.comp_id, (A).homEquiv_unit, (R).map_comp, ← Category.assoc, j.fac]

/-- Maps out of the presentation are determined by their values on the original generators. -/
theorem hom_ext (j : UnitPair F P Q) (f g : Q ⟶ T)
    (h : ∀ U (x : P.obj.obj U), f.hom.app (F.op.obj U) (j.unit.hom.app U x) =
      g.hom.app (F.op.obj U) (j.unit.hom.app U x)) : f = g := by
  apply (j.equiv T).injective
  rw [equiv_apply, equiv_apply]
  exact ObjectProperty.hom_ext _ (NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ (h U)))

/-- Extend an arrow to a pushforward uniquely across the specified unit. -/
def extend (j : UnitPair F P Q) (a : P ⟶ (R).obj T) : Q ⟶ T := (j.equiv T).symm a

/-- The extension recovers the original arrow on each section in the image of the unit. -/
theorem extend_unit (j : UnitPair F P Q) (a : P ⟶ (R).obj T) (U : Cᵒᵖ) (x : P.obj.obj U) :
    (j.extend a).hom.app (F.op.obj U) (j.unit.hom.app U x) = a.hom.app U x :=
  congrArg (fun k : P ⟶ (R).obj T => k.hom.app U x)
    ((j.equiv_apply (j.extend a)).symm.trans ((j.equiv T).apply_symm_apply a))

private theorem projected {X : Sheaf J (Type 1)} {Y : Sheaf K (Type 1)}
    (j : UnitPair F P Q) (m : (L).obj X ⟶ Y) (p : X ⟶ P) (q : Y ⟶ Q)
    (h : m ≫ q = (L).map p ≫ j.comparison.hom) :
    ((A).unit.app X ≫ (R).map m) ≫ (R).map q = p ≫ j.unit := by
  rw [Category.assoc, ← (R).map_comp, h, (R).map_comp, ← Category.assoc]
  exact (congrArg (· ≫ (R).map j.comparison.hom) ((A).unit.naturality p).symm).trans
    ((Category.assoc _ _ _).trans (congrArg (p ≫ ·) j.fac))

variable [PreservesFiniteProducts (F.sheafPullback (Type 1) J K)]

/-- The product of two presented type sheaves is presented by the pair of their units. -/
def prod (j : UnitPair F P Q) (k : UnitPair F P' Q') : UnitPair F (P ⊗ P') (Q ⊗ Q') where
  unit := j.unit ⊗ₘ k.unit
  comparison := prodComparisonIso L P P' ≪≫ (j.comparison ⊗ᵢ k.comparison)
  fac := by
    apply CartesianMonoidalCategory.hom_ext (X := (R).obj Q) (Y := (R).obj Q')
    · refine (projected j _ (fst P P') (fst Q Q') ?_).trans (tensorHom_fst j.unit k.unit).symm
      simp only [Iso.trans_hom, tensorIso_hom, Category.assoc, prodComparisonIso_hom]
      exact (congrArg (_ ≫ ·) (tensorHom_fst j.comparison.hom k.comparison.hom)).trans
        (CartesianMonoidalCategory.prodComparison_fst_assoc L P P' j.comparison.hom)
    · refine (projected k _ (snd P P') (snd Q Q') ?_).trans (tensorHom_snd j.unit k.unit).symm
      simp only [Iso.trans_hom, tensorIso_hom, Category.assoc, prodComparisonIso_hom]
      exact (congrArg (_ ≫ ·) (tensorHom_snd j.comparison.hom k.comparison.hom)).trans
        (CartesianMonoidalCategory.prodComparison_snd_assoc L P P' k.comparison.hom)

end UnitPair
end SheafOfModules.InverseImage
