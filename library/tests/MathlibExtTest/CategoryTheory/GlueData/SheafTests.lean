/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Mathlib.CategoryTheory.Category.ULift
import Mathlib.CategoryTheory.Discrete.Basic
import Mathlib.CategoryTheory.Sites.Limits
import MathlibExt.CategoryTheory.GlueData.Basic
import MathlibExt.CategoryTheory.GlueData.Sheaf
import MathlibExt.CategoryTheory.GlueData.SheafCover
import MathlibExt.CategoryTheory.Sites.EffectiveEpiFamily
import MathlibExtTest.CategoryTheory.GlueData.Examples

/-!
Two proper overlapping charts on the bottom site, actual reconstruction maps in both directions,
and effective/canonical covers. Base change uses the prescribed overlap objects, with a cover
index in universe 2 and values in universe 1. The empty chart family is included.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits MathlibExtTest.CategoryTheory.GlueData.Examples

namespace MathlibExtTest.CategoryTheory.GlueData.SheafTests

attribute [local instance] uliftCategory

private abbrev Site : Type 1 := ULift.{1} (Discrete PUnit.{1})

private abbrev J : GrothendieckTopology Site := ⊥

private instance : J.Subcanonical where
  le_canonical := bot_le

private abbrev S : Type 1 ⥤ Sheaf J (Type 1) :=
  (Functor.const Siteᵒᵖ) ⋙ presheafToSheaf J (Type 1)

private abbrev D : GlueData (Sheaf J (Type 1)) := twoCharts.{1}.mapGlueData S

private abbrev E : GlueData (Sheaf J (Type 1)) := emptyCharts.{1}.mapGlueData S

example : Mono (D.ι left) := GlueData.sheaf_ι_mono.{0} J D left

example : IsPullback (D.f left right) (D.t left right ≫ D.f right left)
    (D.ι left) (D.ι right) :=
  D.sheaf_overlap_isPullback.{0} J left right

example : (presheafToSheaf J (Type 1)).map
      ((D.mapGlueData (sheafToPresheaf J (Type 1))).ι left) ≫
        (D.sheafGluedIso J).hom =
    (sheafificationNatIso J (Type 1)).inv.app (D.U left) ≫ D.ι left :=
  D.map_ι_sheafGluedIso_hom J left

example : D.ι right ≫ (D.sheafGluedIso J).inv =
    (sheafificationNatIso J (Type 1)).hom.app (D.U right) ≫
      (presheafToSheaf J (Type 1)).map
        ((D.mapGlueData (sheafToPresheaf J (Type 1))).ι right) :=
  D.ι_sheafGluedIso_inv J right

example : EffectiveEpiFamily D.U D.ι := D.sheaf_ι_effectiveEpiFamily J

example : Sieve.ofArrows D.U D.ι ∈ Sheaf.canonicalTopology (Sheaf J (Type 1)) D.glued :=
  D.sheaf_ι_canonicalCover.{0} J

-- The cover index is independently raised, rather than identified with the value universe.
private def raisedU : ULift.{2} D.J → Sheaf J (Type 1) := fun i ↦ D.U i.down

private def raisedP : ∀ i, raisedU i ⟶ D.glued := fun i ↦ D.ι i.down

private theorem raised_effective : EffectiveEpiFamily raisedU raisedP :=
  EffectiveEpiFamily.reindex raisedU raisedP Equiv.ulift.symm
    (D.sheaf_ι_effectiveEpiFamily J)

-- These are the original overlap objects and transition maps, not newly chosen pullbacks.
example : EffectiveEpiFamily
    (fun i : ULift.{2} D.J ↦ D.V (i.down, left))
    (fun i ↦ D.t i.down left ≫ D.f left i.down) := by
  apply GrothendieckTopology.effectiveEpiFamily_pullback_of_isPullback.{2, 0}
    J raisedU D.glued raisedP raised_effective (D.ι left)
    (fun i ↦ D.V (i.down, left)) (fun i ↦ D.f i.down left)
    (fun i ↦ D.t i.down left ≫ D.f left i.down)
  intro i
  exact D.sheaf_overlap_isPullback.{0} J i.down left

example : Epi (Sigma.desc E.ι) := inferInstance

-- Both diagram-comparison directions identify actual chart and overlap objects.
example (i : D.J) : (D.sheafDiagramIso J).hom.app (.right i) =
    (sheafificationNatIso J (Type 1)).inv.app (D.U i) := by
  change ((presheafToSheaf J (Type 1)).map
      (𝟙 ((sheafToPresheaf J (Type 1)).obj (D.U i))) ≫
        (sheafificationNatIso J (Type 1)).inv.app (D.U i)) ≫ 𝟙 (D.U i) = _
  rw [(presheafToSheaf J (Type 1)).map_id]
  exact (congrArg (fun f ↦ f ≫ 𝟙 (D.U i))
    (Category.id_comp ((sheafificationNatIso J (Type 1)).inv.app (D.U i)))).trans
      (Category.comp_id ((sheafificationNatIso J (Type 1)).inv.app (D.U i)))

example (i : D.J) : (D.sheafDiagramIso J).inv.app (.right i) =
    (sheafificationNatIso J (Type 1)).hom.app (D.U i) := by
  change (𝟙 (D.U i) ≫ (sheafificationNatIso J (Type 1)).hom.app (D.U i)) ≫
    (presheafToSheaf J (Type 1)).map
      (𝟙 ((sheafToPresheaf J (Type 1)).obj (D.U i))) = _
  rw [(presheafToSheaf J (Type 1)).map_id]
  exact (congrArg (fun f ↦ f ≫ 𝟙 _)
    (Category.id_comp ((sheafificationNatIso J (Type 1)).hom.app (D.U i)))).trans
      (Category.comp_id ((sheafificationNatIso J (Type 1)).hom.app (D.U i)))

example (i j : D.J) : (D.sheafDiagramIso J).hom.app (.left (i, j)) =
    (sheafificationNatIso J (Type 1)).inv.app (D.V (i, j)) := by
  change ((presheafToSheaf J (Type 1)).map
      (𝟙 ((sheafToPresheaf J (Type 1)).obj (D.V (i, j)))) ≫
        (sheafificationNatIso J (Type 1)).inv.app (D.V (i, j))) ≫ 𝟙 (D.V (i, j)) = _
  rw [(presheafToSheaf J (Type 1)).map_id]
  exact (congrArg (fun f ↦ f ≫ 𝟙 (D.V (i, j)))
    (Category.id_comp ((sheafificationNatIso J (Type 1)).inv.app (D.V (i, j))))).trans
      (Category.comp_id ((sheafificationNatIso J (Type 1)).inv.app (D.V (i, j))))

example (i j : D.J) : (D.sheafDiagramIso J).inv.app (.left (i, j)) =
    (sheafificationNatIso J (Type 1)).hom.app (D.V (i, j)) := by
  change (𝟙 (D.V (i, j)) ≫ (sheafificationNatIso J (Type 1)).hom.app (D.V (i, j))) ≫
    (presheafToSheaf J (Type 1)).map
      (𝟙 ((sheafToPresheaf J (Type 1)).obj (D.V (i, j)))) = _
  rw [(presheafToSheaf J (Type 1)).map_id]
  exact (congrArg (fun f ↦ f ≫ 𝟙 _)
    (Category.id_comp ((sheafificationNatIso J (Type 1)).hom.app (D.V (i, j))))).trans
      (Category.comp_id ((sheafificationNatIso J (Type 1)).hom.app (D.V (i, j))))

example : (D.sheafGluedIso J).hom ≫ (D.sheafGluedIso J).inv = 𝟙 _ :=
  (D.sheafGluedIso J).hom_inv_id

example : (D.sheafGluedIso J).inv ≫ (D.sheafGluedIso J).hom = 𝟙 _ :=
  (D.sheafGluedIso J).inv_hom_id

example (W : Sheaf J (Type 1)) (f g : D.glued ⟶ W)
    (h : ∀ i, D.ι i ≫ f = D.ι i ≫ g) : f = g := by
  let _ : EffectiveEpiFamily D.U D.ι := D.sheaf_ι_effectiveEpiFamily J
  exact EffectiveEpiFamily.hom_ext D.U D.ι f g h

example : EffectiveEpiFamily E.U E.ι := E.sheaf_ι_effectiveEpiFamily J

example : Sieve.ofArrows E.U E.ι ∈ Sheaf.canonicalTopology (Sheaf J (Type 1)) E.glued :=
  E.sheaf_ι_canonicalCover.{0} J

end MathlibExtTest.CategoryTheory.GlueData.SheafTests

-- Effectiveness uses only the selected gluing, with arbitrary site and value universes.
namespace MathlibExtTest.CategoryTheory.GlueData.GeneralEffectiveFamilyTests

universe u v a b

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  {A : Type a} [Category.{b} A] (D : GlueData (Sheaf J A))
  [HasMulticoequalizer D.diagram]

-- No sheafification, subcanonicity, coproduct or small index instance is supplied.
example : EffectiveEpiFamily D.U D.ι := D.sheaf_ι_effectiveEpiFamily J

end MathlibExtTest.CategoryTheory.GlueData.GeneralEffectiveFamilyTests

-- Reconstruction uses weak sheafification and the two selected colimits, not exactness.
open CategoryTheory CategoryTheory.Limits

namespace MathlibExtTest.CategoryTheory.GlueData.WeakReconstructionTests

universe u v a b

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  {A : Type a} [Category.{b} A] (D : GlueData (Sheaf J A)) [HasWeakSheafify J A]
  [HasMulticoequalizer (D.mapGlueData (sheafToPresheaf J A)).diagram]

example : HasMulticoequalizer D.diagram := D.hasMulticoequalizer_sheaf J

example (i : D.J) : D.ι i ≫ (D.sheafGluedIso J).inv =
    (sheafificationNatIso J A).hom.app (D.U i) ≫
      (presheafToSheaf J A).map ((D.mapGlueData (sheafToPresheaf J A)).ι i) :=
  D.ι_sheafGluedIso_inv J i

example (i : D.J) :
    (presheafToSheaf J A).map ((D.mapGlueData (sheafToPresheaf J A)).ι i) ≫
      (D.sheafGluedIso J).hom = (sheafificationNatIso J A).inv.app (D.U i) ≫ D.ι i :=
  D.map_ι_sheafGluedIso_hom J i

end MathlibExtTest.CategoryTheory.GlueData.WeakReconstructionTests
