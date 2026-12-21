/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.GlueData.Presheaf
import MathlibExt.CategoryTheory.GlueData.Sheaf
import MathlibExt.CategoryTheory.GlueData.SheafCover
import MathlibExtTest.CategoryTheory.GlueData.Examples
import Mathlib.CategoryTheory.Sites.Spaces
import Mathlib.CategoryTheory.Sites.SheafOfTypes
import Mathlib.CategoryTheory.Sites.LeftExact

/-!
# Gluing on the opens of a discrete two-point space

This site has four objects and nonidentity restriction maps. Its empty open is covered
by the empty sieve. The underlying presheaf gluing of the empty chart family has no
section there and is not a sheaf; its sheaf gluing has a section there. Thus the
reconstruction genuinely changes the presheaf. Proper overlapping charts on the same
nontrivial topology exercise both reconstruction directions, the sheaf and presheaf chart
monicity and the sheaf and presheaf overlap pullbacks.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open MathlibExtTest.CategoryTheory.GlueData.Examples

namespace MathlibExtTest.CategoryTheory.GlueData.NontrivialSiteTests

private instance : TopologicalSpace Bool := ⊥
private abbrev Site := Opens Bool
private abbrev J : GrothendieckTopology Site := Opens.grothendieckTopology Bool

private abbrev S : Type 0 ⥤ Sheaf J (Type 0) :=
  (Functor.const Siteᵒᵖ) ⋙ presheafToSheaf J (Type 0)
private abbrev D : GlueData (Sheaf J (Type 0)) := twoCharts.{0}.mapGlueData S
private abbrev E : GlueData (Sheaf J (Type 0)) := emptyCharts.{0}.mapGlueData S
private abbrev P : GlueData (Siteᵒᵖ ⥤ Type 0) := E.mapGlueData (sheafToPresheaf J (Type 0))
private abbrev Q : GlueData (Siteᵒᵖ ⥤ Type 0) := D.mapGlueData (sheafToPresheaf J (Type 0))

private theorem empty_cover : (⊥ : Sieve (⊥ : Site)) ∈ J (⊥ : Site) := by
  intro x hx
  exact hx.elim

private theorem empty_section (F : Sheaf J (Type 0)) : Nonempty (F.obj.obj (op (⊥ : Site))) := by
  let hf := (isSheaf_iff_isSheaf_of_type J F.obj).1 F.property
  let family : Presieve.FamilyOfElements F.obj (⊥ : Presieve (⊥ : Site)) :=
    fun _ _ h ↦ h.elim
  have hcompat : family.Compatible := by
    intro Y₁ Y₂ Z f₁ f₂ g₁ g₂ h₁ h₂ _
    exact h₁.elim
  obtain ⟨x, _, _⟩ := hf (⊥ : Sieve (⊥ : Site)) empty_cover family hcompat
  exact ⟨x⟩

private theorem no_presheaf_section (U : Site) (x : P.glued.obj (op U)) : False := by
  let F := (evaluation Siteᵒᵖ (Type 0)).obj (op U)
  obtain ⟨i, y, _⟩ := (P.mapGlueData F).types_ι_jointly_surjective ((P.gluedIso F).hom x)
  exact i.elim

example : ¬ Presheaf.IsSheaf J P.glued := by
  intro h
  obtain ⟨x⟩ := empty_section ⟨P.glued, h⟩
  exact no_presheaf_section ⊥ x

example : Nonempty (E.glued.obj.obj (op (⊥ : Site))) := empty_section E.glued

-- The unit into sheafification cannot be surjective at the empty open.
example : ¬ Function.Surjective
    ((toSheafify J P.glued).app (op (⊥ : Site))) := by
  intro h
  obtain ⟨x⟩ := empty_section ((presheafToSheaf J (Type 0)).obj P.glued)
  obtain ⟨y, _⟩ := h x
  exact no_presheaf_section ⊥ y

example : Mono (D.ι left) := GlueData.sheaf_ι_mono J D left

example : IsPullback (D.f left right) (D.t left right ≫ D.f right left)
    (D.ι left) (D.ι right) := D.sheaf_overlap_isPullback J left right

example (i : D.J) : D.ι i ≫ (D.sheafGluedIso J).inv =
    (sheafificationNatIso J (Type 0)).hom.app (D.U i) ≫
      (presheafToSheaf J (Type 0)).map
        ((D.mapGlueData (sheafToPresheaf J (Type 0))).ι i) :=
  D.ι_sheafGluedIso_inv J i

example (i : D.J) :
    (presheafToSheaf J (Type 0)).map
        ((D.mapGlueData (sheafToPresheaf J (Type 0))).ι i) ≫ (D.sheafGluedIso J).hom =
      (sheafificationNatIso J (Type 0)).inv.app (D.U i) ≫ D.ι i :=
  D.map_ι_sheafGluedIso_hom J i

example : EffectiveEpiFamily D.U D.ι := D.sheaf_ι_effectiveEpiFamily J

-- The underlying presheaf results also apply on this four-object site.
example : Mono (Q.ι left) := GlueData.presheaf_ι_mono.{0} Q left

example : IsPullback (Q.f left right) (Q.t left right ≫ Q.f right left)
    (Q.ι left) (Q.ι right) :=
  Q.presheaf_overlap_isPullback.{0} left right

-- A nonidentity site restriction commutes with the presheaf chart map.
example (i : D.J) (x : ((D.mapGlueData (sheafToPresheaf J (Type 0))).U i).obj (op (⊤ : Site))) :
    (D.mapGlueData (sheafToPresheaf J (Type 0))).glued.map (homOfLE (bot_le : (⊥ : Site) ≤ ⊤)).op
        (((D.mapGlueData (sheafToPresheaf J (Type 0))).ι i).app (op ⊤) x) =
      ((D.mapGlueData (sheafToPresheaf J (Type 0))).ι i).app (op ⊥)
        (((D.mapGlueData (sheafToPresheaf J (Type 0))).U i).map
          (homOfLE (bot_le : (⊥ : Site) ≤ ⊤)).op x) :=
  (ConcreteCategory.congr_hom
    (((D.mapGlueData (sheafToPresheaf J (Type 0))).ι i).naturality
      (homOfLE (bot_le : (⊥ : Site) ≤ ⊤)).op) x).symm

end MathlibExtTest.CategoryTheory.GlueData.NontrivialSiteTests
