/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryFanDescent
import Mathlib.CategoryTheory.Types.Basic

/-!
# Clients of morphisms of binary fans and colimit descent

The fan of types `Bool ← Bool × Bool → Bool` has different projections. Swapping the factors is an
isomorphism of points that exchanges the projections, so it is an isomorphism onto the fan with
exchanged projections and not an automorphism. Complementing both coordinates is a map of fans
over the nonidentity base map `not`, built with `BinaryFan.homMk` on a postcomposed fan, and it
carries the diagonal section to the diagonal section. Functor images may change universes, and
the colimit descent clients keep independent universes for the indexing category.
-/

set_option autoImplicit false
noncomputable section

open CategoryTheory Limits

universe w t v u

namespace MathlibExtTest.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryFanDescentTests

/-- The fan `Bool ← Bool × Bool → Bool` by the two projections. -/
abbrev pairFan : BinaryFan (Bool : Type) Bool :=
  BinaryFan.mk (↾Prod.fst) (↾Prod.snd)

/-- The fan `Bool ← Bool × Bool → Bool` with the two projections exchanged. -/
abbrev flipFan : BinaryFan (Bool : Type) Bool :=
  BinaryFan.mk (↾Prod.snd) (↾Prod.fst)

/-- The fan `Bool ← Bool → Bool` with both projections `𝟙 Bool`. -/
abbrev diagFan : BinaryFan (Bool : Type) Bool :=
  BinaryFan.mk (𝟙 Bool) (𝟙 Bool)

example : pairFan.fst ≠ pairFan.snd := by
  intro h
  have h' := types_congr_hom h (false, true)
  change false = true at h'
  exact Bool.false_ne_true h'

/-- The swap of the two factors of `Bool × Bool`. -/
def swapIso : (Bool × Bool : Type) ≅ (Bool × Bool : Type) where
  hom := ↾Prod.swap
  inv := ↾Prod.swap

-- Swapping the factors breaks the first projection equation of `pairFan`.
example : swapIso.hom ≫ pairFan.fst ≠ pairFan.fst := by
  intro h
  have h' := types_congr_hom h (false, true)
  change true = false at h'
  exact Bool.false_ne_true h'.symm

/-- The swap as Mathlib's isomorphism of fans `pairFan ≅ flipFan`. -/
def pairFlipIso : pairFan ≅ flipFan :=
  BinaryFan.ext swapIso rfl rfl

example : pairFlipIso.inv.hom = ↾Prod.swap := rfl

example : pairFlipIso.hom ≫ pairFlipIso.inv = 𝟙 pairFan := pairFlipIso.hom_inv_id

/-- The diagonal `Bool ⟶ Bool × Bool` as a morphism of fans `diagFan ⟶ pairFan`, a section of
both projections of `pairFan`. -/
def diagHom : diagFan ⟶ pairFan :=
  BinaryFan.homMk (↾(fun b => (b, b))) rfl rfl

example : diagHom.hom true = (true, true) := rfl

-- Composition of morphisms of fans is composition of underlying maps.
example : (diagHom ≫ pairFlipIso.hom).hom false = (false, false) := rfl

example : diagHom ≫ 𝟙 pairFan = diagHom := Category.comp_id _

-- There is no morphism of fans from `diagFan` to `pairFan` other than `diagHom`.
example (f : diagFan ⟶ pairFan) : f = diagHom := by
  ext b
  have h₁ := types_congr_hom (f.w ⟨WalkingPair.left⟩) b
  have h₂ := types_congr_hom (f.w ⟨WalkingPair.right⟩) b
  exact Prod.ext h₁ h₂

/-- Complementing both coordinates: a map of fans over `not`, that is a morphism from the fan
postcomposed with `not` to `pairFan`. -/
def complementMap :
    (Cone.postcompose (mapPair (↾not : (Bool : Type) ⟶ Bool) (↾not))).obj pairFan ⟶ pairFan :=
  BinaryFan.homMk (↾(fun p => (!p.1, !p.2))) rfl rfl

-- It carries the diagonal section to the diagonal section.
example : diagHom.hom ≫ complementMap.hom = ↾not ≫ diagHom.hom := rfl

-- Maps over `not` compose to a map over `not ≫ not` with underlying map the composite.
example : (BinaryFan.homMk (c := (Cone.postcompose (mapPair (↾not ≫ ↾not : (Bool : Type) ⟶ Bool)
    (↾not ≫ ↾not))).obj pairFan) (complementMap.hom ≫ complementMap.hom) rfl rfl).hom
      (false, true) = (false, true) :=
  rfl

-- Functor images may change universes; Mathlib's cone functoriality carries isomorphisms of fans
-- with their inverse components.
example : (pairFan.map uliftFunctor.{1}).pt = ULift.{1} (Bool × Bool) := rfl

example : ((Cone.functoriality (pair (Bool : Type) Bool) uliftFunctor.{1} ⋙
    Cone.postcompose (pairComp (Bool : Type) Bool uliftFunctor.{1}).hom).mapIso
      pairFlipIso).inv.hom = uliftFunctor.{1}.map (↾Prod.swap) :=
  rfl

section General

variable {C : Type u} [Category.{v} C] {A B : C}

example {c c' : BinaryFan A B} (h : c.pt ⟶ c'.pt) (h₁ : h ≫ c'.fst = c.fst)
    (h₂ : h ≫ c'.snd = c.snd) : (BinaryFan.homMk h h₁ h₂).hom = h :=
  BinaryFan.homMk_hom h h₁ h₂

example {c c' : BinaryFan A B} (e : c.pt ≅ c'.pt) (h₁ : c.fst = e.hom ≫ c'.fst)
    (h₂ : c.snd = e.hom ≫ c'.snd) : (BinaryFan.ext e h₁ h₂).inv.hom ≫ c.fst = c'.fst := by
  rw [BinaryFan.ext_inv_hom, h₁, Iso.inv_hom_id_assoc]

end General

section Colimits

variable {C : Type u} [Category.{v} C] {J : Type w} [Category.{t} J] {X : C}
variable (P : ColimitPresentation J X)

example (E : J ⥤ C) [HasColimit E] (source target : E ⟶ P.diag) (j : J) :
    colimit.ι E j ≫ (BinaryFan.ofColimitPresentation P E source target).fst =
        source.app j ≫ P.ι.app j ∧
      colimit.ι E j ≫ (BinaryFan.ofColimitPresentation P E source target).snd =
        target.app j ≫ P.ι.app j :=
  ⟨by simp, by simp⟩

example (E : J ⥤ C) [HasColimit E] (source target : E ⟶ P.diag) (diagonal : P.diag ⟶ E)
    (hs : diagonal ≫ source = 𝟙 P.diag) (ht : diagonal ≫ target = 𝟙 P.diag) (j : J) :
    P.ι.app j ≫ (BinaryFan.ofColimitPresentationReflexive P E source target diagonal hs ht).hom =
      diagonal.app j ≫ colimit.ι E j := by
  simp

example (E : J ⥤ C) [HasColimit E] (source target : E ⟶ P.diag) (diagonal : P.diag ⟶ E)
    (hs : diagonal ≫ source = 𝟙 P.diag) (ht : diagonal ≫ target = 𝟙 P.diag) :
    (BinaryFan.ofColimitPresentationReflexive P E source target diagonal hs ht).hom =
      BinaryFan.ofColimitPresentationDiagonal P E diagonal :=
  BinaryFan.ofColimitPresentationReflexive_hom P E source target diagonal hs ht

example {E F : J ⥤ C} [HasColimit E] [HasColimit F] {sE tE : E ⟶ P.diag} {sF tF : F ⟶ P.diag}
    (α : E ⟶ F) (hs : α ≫ sF = sE) (ht : α ≫ tF = tE) :
    (BinaryFan.ofColimitPresentationHom P α hs ht).hom = colimMap α :=
  BinaryFan.ofColimitPresentationHom_hom P α hs ht

example (E : J ⥤ C) [HasColimit E] (source target : E ⟶ P.diag) (diagonal : P.diag ⟶ E)
    (hs : diagonal ≫ source = 𝟙 P.diag) :
    BinaryFan.ofColimitPresentationDiagonal P E diagonal ≫
      (BinaryFan.ofColimitPresentation P E source target).fst = 𝟙 X :=
  BinaryFan.ofColimitPresentationDiagonal_fst P E source target diagonal hs

example {E F G : J ⥤ C} [HasColimit E] [HasColimit F] [HasColimit G]
    {sE tE : E ⟶ P.diag} {sF tF : F ⟶ P.diag} {sG tG : G ⟶ P.diag}
    (α : E ⟶ F) (β : F ⟶ G) (hsα : α ≫ sF = sE) (htα : α ≫ tF = tE) (hsβ : β ≫ sG = sF)
    (htβ : β ≫ tG = tF) :
    (BinaryFan.ofColimitPresentationHom P α hsα htα ≫
        BinaryFan.ofColimitPresentationHom P β hsβ htβ).hom = colimMap (α ≫ β) := by
  rw [← BinaryFan.ofColimitPresentationHom_comp]
  rfl

-- A natural isomorphism of local diagrams compatible with both anchors descends to an
-- isomorphism, with the inverse descended from the inverse.
example {E F : J ⥤ C} [HasColimit E] [HasColimit F] {sE tE : E ⟶ P.diag} {sF tF : F ⟶ P.diag}
    (α : E ≅ F) (hs : α.hom ≫ sF = sE) (ht : α.hom ≫ tF = tE) :
    BinaryFan.ofColimitPresentationHom P α.hom hs ht ≫
        BinaryFan.ofColimitPresentationHom P α.inv
          (by rw [← hs, Iso.inv_hom_id_assoc]) (by rw [← ht, Iso.inv_hom_id_assoc]) =
      𝟙 _ := by
  rw [← BinaryFan.ofColimitPresentationHom_comp]
  simp only [Iso.hom_inv_id]
  exact BinaryFan.ofColimitPresentationHom_id P E sE tE

end Colimits

end MathlibExtTest.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryFanDescentTests
