/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.WittFramedTorsorRestriction.Slice
import Mathlib.CategoryTheory.Sites.PreservesLocallyBijective
import Mathlib.CategoryTheory.Sites.EpiMono

/-!
# Restriction of torsors on the coefficient site

Restriction preserves local inhabitation by cocontinuity of the functor between slice sites.
Simple transitivity is checked on the very same sections as before restriction.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.WittFramedTorsorRestriction

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry
open WittDiscTorsorModels
open MathlibExt.CategoryTheory.SheafTorsorGroupoids

variable {B : Type} [CommRing B] {X Y : Over (Spec (.of B))}
  (G : Over (Spec (.of B))) [GrpObj G] (f : Y ⟶ X)

/-- Restricting the action of an fpqc torsor along a map of coefficient schemes gives a torsor. -/
theorem isTorsor_pullback (P : Action (topology B X) (groupSheaf B G X))
    (h : IsTorsor _ _ P) : IsTorsor _ _ ((actionPullback G f).obj P) := by
  let F := (baseTopology B).overMapPullback (Type 1) f
  have hl : Presheaf.IsLocallySurjective (topology B X) (terminal.from P.sheaf).hom :=
    (Sheaf.isLocallySurjective_iff_epi _).2 h.1
  have hm : Epi (F.map (terminal.from P.sheaf)) := by
    exact (Sheaf.isLocallySurjective_iff_epi _).1
      (Presheaf.isLocallySurjective_whisker (topology B Y) (topology B X) (Over.map f)
        (terminal.from P.sheaf).hom)
  refine ⟨?_, ?_⟩
  · change Epi (terminal.from (F.obj P.sheaf))
    rw [Subsingleton.elim (terminal.from (F.obj P.sheaf))
      (F.map (terminal.from P.sheaf) ≫ terminalComparison F)]
    infer_instance
  · have hp : IsIso (actionPair _ _ P) := h.2
    exact (Functor.whiskeringLeft _ _ _ |>.obj (Over.map f).op).map_isIso (actionPair _ _ P)

/-- The induced functor on the cores of the full subcategories of torsor actions. -/
def restrictTorsor (r : yoneda.obj Y ⟶ yoneda.obj X) : Torsors B G X ⥤ Torsors B G Y :=
  (ObjectProperty.lift (IsTorsor (topology B Y) (groupSheaf B G Y))
    (ObjectProperty.ι (IsTorsor (topology B X) (groupSheaf B G X)) ⋙ restrictAction G r) (by
      obtain ⟨a, rfl⟩ := yoneda.map_surjective r
      exact fun P ↦ isTorsor_pullback G a P.obj P.property)).core

end MathlibExt.AlgebraicGeometry.WittFramedTorsorRestriction
