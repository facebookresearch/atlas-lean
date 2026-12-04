/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module
public import Mathlib.AlgebraicTopology.SimplicialSet.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Limits.HasLimits
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.Adhesive.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
universe u v
open CategoryTheory CategoryTheory.Limits
namespace SSet.RezkProperSubset
variable {α : Type v} [DecidableEq α]

/-- The original category of proper subsets, with its actual inclusion morphisms. -/
abbrev Proper (S : Finset α) := {T : Finset α // T ⊂ S}

/-- Proper subsets of the original finite S form a finite index even in an infinite ambient type. -/
instance properFintype (S : Finset α) : Fintype (Proper S) :=
  Fintype.ofFinset (p := {T : Finset α | T ⊂ S}) S.ssubsets
    (by intro T; exact Finset.mem_ssubsets)

/-- The actual inclusion of the proper subsets of S without s into the original index. -/
def leftIndex (S : Finset α) (s : α) (hs : s ∈ S) : Proper (S.erase s) ⥤ Proper S where
  obj T := ⟨T.1, Finset.ssubset_of_subset_of_ssubset T.2.1 (Finset.erase_ssubset hs)⟩
  map f := homOfLE (leOfHom f)
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- Adding s to a proper subset of S without s still gives an original proper subset. -/
theorem insert_proper (S : Finset α) (s : α) (hs : s ∈ S)
    (T : Proper (S.erase s)) : insert s T.1 ⊂ S := by
  have hT : T.1 ⊆ S.erase s := T.2.1
  have hnot : s ∉ T.1 := fun h => (Finset.mem_erase.mp (hT h)).1 rfl
  refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.insert_subset_iff.mpr
    ⟨hs, fun a ha => (Finset.mem_erase.mp (hT ha)).2⟩, ?_⟩
  intro h
  have eq : T.1 = S.erase s := by
    simpa only [Finset.erase_insert hnot] using congrArg (fun t => t.erase s) h
  exact (Finset.ssubset_iff_subset_ne.mp T.2).2 eq

/-- The actual shifted index T↦T∪{s}; every morphism is the original inclusion. -/
def upperIndex (S : Finset α) (s : α) (hs : s ∈ S) : Proper (S.erase s) ⥤ Proper S where
  obj T := ⟨insert s T.1, insert_proper S s hs T⟩
  map {T U} f := homOfLE (show insert s T.1 ⊆ insert s U.1 from
    Finset.insert_subset_insert s (leOfHom f))
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- The SAME restriction of the original diagram to proper subsets of S without s. -/
def leftDiagram {S : Finset α} (F : Proper S ⥤ SSet.{u}) (s : α) (hs : s ∈ S) :
    Proper (S.erase s) ⥤ SSet.{u} := leftIndex S s hs ⋙ F

/-- The SAME shifted original diagram T↦F(T∪{s}). -/
def upperDiagram {S : Finset α} (F : Proper S ⥤ SSet.{u}) (s : α) (hs : s ∈ S) :
    Proper (S.erase s) ⥤ SSet.{u} := upperIndex S s hs ⋙ F

private def shiftMap {S : Finset α} (F : Proper S ⥤ SSet.{u}) (s : α) (hs : s ∈ S) :
    leftDiagram F s hs ⟶ upperDiagram F s hs where
  app T := F.map (homOfLE (by
    change T.1 ⊆ insert s T.1
    exact Finset.subset_insert s T.1))
  naturality := by
    intro T U f
    change F.map _ ≫ F.map _ = F.map _ ≫ F.map _
    simp only [← F.map_comp]
    exact congrArg F.map (Subsingleton.elim _ _)

private def vertexCocone {S : Finset α} (F : Proper S ⥤ SSet.{u}) (s : α) (hs : s ∈ S) :
    Cocone (leftDiagram F s hs) where
  pt := F.obj ⟨S.erase s, Finset.erase_ssubset hs⟩
  ι :=
    { app := fun T => F.map (homOfLE T.2.1)
      naturality := by
        intro T U f
        change F.map _ ≫ F.map _ = F.map _
        rw [← F.map_comp]
        exact congrArg F.map (Subsingleton.elim _ _) }

/-- The original latching map A→F(S without s). It need not be a monomorphism without further
assumptions, such as `Cofibred`. -/
def latchingMap {S : Finset α} (F : Proper S ⥤ SSet.{u}) (s : α) (hs : s ∈ S) :
    colimit (leftDiagram F s hs) ⟶ F.obj ⟨S.erase s, Finset.erase_ssubset hs⟩ :=
  colimit.desc (leftDiagram F s hs) {
    pt := F.obj ⟨S.erase s, Finset.erase_ssubset hs⟩
    ι := {
      app := fun (T : Proper (S.erase s)) => F.map (homOfLE T.2.1)
      naturality := by
        intro T U f
        change F.map _ ≫ F.map _ = F.map _
        rw [← F.map_comp]
        exact congrArg F.map (Subsingleton.elim _ _) } }

/-- The original upper map A→B, induced by T↪T∪{s} before taking colimits. -/
def cutMap {S : Finset α} (F : Proper S ⥤ SSet.{u}) (s : α) (hs : s ∈ S) :
    colimit (leftDiagram F s hs) ⟶ colimit (upperDiagram F s hs) :=
        colimMap (show leftDiagram F s hs ⟶ upperDiagram F s hs from {
    app := fun T => F.map (homOfLE (by
      change T.1 ⊆ insert s T.1
      exact Finset.subset_insert s T.1))
    naturality := by
      intro T U f
      change F.map _ ≫ F.map _ = F.map _ ≫ F.map _
      simp only [← F.map_comp]
      exact congrArg F.map (Subsingleton.elim _ _) })

/-- The canonical map B→colim F from the upper colimit, with its original indices. It need not be a
monomorphism without further assumptions. -/
def upperToFull {S : Finset α} (F : Proper S ⥤ SSet.{u}) (s : α) (hs : s ∈ S) :
    colimit (upperDiagram F s hs) ⟶ colimit F := colimit.pre F (upperIndex S s hs)

/-- The colimit leg F(S without s)→colim F at the remaining vertex. It need not be a monomorphism
without further assumptions. -/
def vertexToFull {S : Finset α} (F : Proper S ⥤ SSet.{u}) (s : α) (hs : s ∈ S) :
    F.obj ⟨S.erase s, Finset.erase_ssubset hs⟩ ⟶ colimit F :=
  colimit.ι F ⟨S.erase s, Finset.erase_ssubset hs⟩

theorem latchingMap_ι {S : Finset α} (F : Proper S ⥤ SSet.{u}) (s : α) (hs : s ∈ S)
    (T : Proper (S.erase s)) :
    colimit.ι (leftDiagram F s hs) T ≫ latchingMap F s hs =
      F.map (homOfLE T.2.1) := by
  exact colimit.ι_desc (vertexCocone F s hs) T

theorem cutMap_ι {S : Finset α} (F : Proper S ⥤ SSet.{u}) (s : α) (hs : s ∈ S)
    (T : Proper (S.erase s)) :
    colimit.ι (leftDiagram F s hs) T ≫ cutMap F s hs =
      F.map (homOfLE (by
    change T.1 ⊆ insert s T.1
    exact Finset.subset_insert s T.1)) ≫ colimit.ι (upperDiagram F s hs) T := by
  exact ι_colimMap (shiftMap F s hs) T

theorem upperToFull_ι {S : Finset α} (F : Proper S ⥤ SSet.{u}) (s : α) (hs : s ∈ S)
    (T : Proper (S.erase s)) :
    colimit.ι (upperDiagram F s hs) T ≫ upperToFull F s hs =
      colimit.ι F ((upperIndex S s hs).obj T) := by
  exact colimit.ι_pre F (upperIndex S s hs) T

theorem cut_square {S : Finset α} (F : Proper S ⥤ SSet.{u}) (s : α) (hs : s ∈ S) :
    cutMap F s hs ≫ upperToFull F s hs = latchingMap F s hs ≫ vertexToFull F s hs := by
  apply colimit.hom_ext
  intro T
  let inc : (leftIndex S s hs).obj T ⟶ (upperIndex S s hs).obj T :=
    homOfLE (by
      change T.1 ⊆ insert s T.1
      exact Finset.subset_insert s T.1)
  let toEnd : (leftIndex S s hs).obj T ⟶ ⟨S.erase s, Finset.erase_ssubset hs⟩ :=
    homOfLE T.2.1
  have hcut : (colimit.ι (leftDiagram F s hs) T ≫ cutMap F s hs) ≫ upperToFull F s hs =
      (F.map inc ≫ colimit.ι (upperDiagram F s hs) T) ≫ upperToFull F s hs :=
    congrArg (fun z => z ≫ upperToFull F s hs) (cutMap_ι F s hs T)
  have hupper := congrArg (fun z => F.map inc ≫ z) (upperToFull_ι F s hs T)
  have hlatch : (colimit.ι (leftDiagram F s hs) T ≫ latchingMap F s hs) ≫
      vertexToFull F s hs = F.map toEnd ≫ vertexToFull F s hs :=
    congrArg (fun z => z ≫ vertexToFull F s hs) (latchingMap_ι F s hs T)
  have hleft : F.map inc ≫ colimit.ι F ((upperIndex S s hs).obj T) =
      F.map toEnd ≫ vertexToFull F s hs := by
    have hU := colimit.w F inc
    have hV := colimit.w F toEnd
    exact hU.trans (by simpa only [vertexToFull] using hV.symm)
  exact (Category.assoc (colimit.ι (leftDiagram F s hs) T)
    (cutMap F s hs) (upperToFull F s hs)).symm.trans
      (hcut.trans ((Category.assoc (F.map inc) (colimit.ι (upperDiagram F s hs) T)
        (upperToFull F s hs)).trans
          (hupper.trans (hleft.trans (hlatch.symm.trans
            (Category.assoc (colimit.ι (leftDiagram F s hs) T) (latchingMap F s hs)
              (vertexToFull F s hs)))))))

/-- The original diagram of proper subsets below the original vertex T. -/
def latchingDiagram {S : Finset α} (F : Proper S ⥤ SSet.{u}) (T : Proper S) :
    Proper T.1 ⥤ SSet.{u} where
  obj U := F.obj ⟨U.1, Finset.ssubset_of_ssubset_of_subset U.2 T.2.1⟩
  map f := F.map (homOfLE (leOfHom f))
  map_id U := by
    convert F.map_id _ using 1
  map_comp f g := by
    rw [← F.map_comp]
    exact congrArg F.map (Subsingleton.elim _ _)

/-- The actual original latching cocone, with every proper-subset inclusion into T. -/
def latchingCocone {S : Finset α} (F : Proper S ⥤ SSet.{u}) (T : Proper S) :
    Cocone (latchingDiagram F T) where
  pt := F.obj T
  ι :=
    { app := fun U => F.map (homOfLE U.2.1)
      naturality := by
        intro U V f
        change F.map _ ≫ F.map _ = F.map _
        rw [← F.map_comp]
        exact congrArg F.map (Subsingleton.elim _ _) }

/-- The original latching map, the map out of the colimit given by the latching cocone. That it is a
monomorphism for every proper subset is the assumption `Cofibred`. -/
def latchingInjection {S : Finset α} (F : Proper S ⥤ SSet.{u}) (T : Proper S) :
    colimit (latchingDiagram F T) ⟶ F.obj T := colimit.desc _ (latchingCocone F T)

/-- Cofibredness means mono of these ACTUAL latching maps for every original proper subset. -/
def Cofibred {S : Finset α} (F : Proper S ⥤ SSet.{u}) : Prop :=
  ∀ (T : Proper S), Mono (latchingInjection F T)

theorem latchingMap_mono_of_cofibred {S : Finset α}
    (F : Proper S ⥤ SSet.{u}) (hF : Cofibred F) (s : α) (hs : s ∈ S) :
    Mono (latchingMap F s hs) := by
  simpa only [latchingMap, latchingInjection, leftDiagram, leftIndex,
    latchingDiagram, vertexCocone, latchingCocone, Functor.comp] using
    hF ⟨S.erase s, Finset.erase_ssubset hs⟩

omit [DecidableEq α] in
theorem proper_empty : IsEmpty (Proper (∅ : Finset α)) := by
  refine ⟨fun T => ?_⟩
  exact (Finset.ssubset_iff_subset_ne.mp T.2).2 (Finset.subset_empty.mp T.2.1)

end SSet.RezkProperSubset
