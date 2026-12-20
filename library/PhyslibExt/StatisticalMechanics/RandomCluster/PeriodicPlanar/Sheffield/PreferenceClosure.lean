/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.StatisticalMechanics.RandomCluster.PeriodicPlanar.Sheffield.PreferenceInterface

/-!
# A common boundary point of two grid colorings

Two colorings of a rectangular grid, one separating bottom from top and one separating left
from right, have a common true vertex that is king-adjacent to a false vertex of each.

## i. Overview

This combines the grid-boundary preference witness of the interface file in both directions:
the vertical coloring has opposite colors on the bottom and top rows, so its true/false
interface links the left and right sides; the horizontal coloring is true on the left column and
false on the right column. The set of true vertices of the horizontal coloring separates the
left end of the vertical coloring's boundary walk from its right end, which yields the common
witness.

## ii. Key results

- `exists_common_preference_grid_witness` : unconditional (for `0 < n` and bottom and top colors
  of the vertical coloring that differ).

## iii. Table of contents

- A. The common witness

## iv. References

- S. Sheffield, *Random Surfaces*, Astérisque 304 (2005), Ch. 9.
-/

@[expose] public section

open Set SimpleGraph

namespace StatMech.FK.PeriodicPlanar

open StatMech.Lattice

/-! ## A. The common witness -/

/-- Two grid colorings, the vertical one with different bottom and top colors and the horizontal one
true on the left column and false on the right column, have a common true vertex that is
king-adjacent to a false vertex of each coloring. -/
lemma exists_common_preference_grid_witness
    {n m : Nat} (hn : 0 < n)
    (vertical horizontal : PreferenceGridVertex n m -> Bool)
    (bottomColor topColor : Bool)
    (hbottom : forall i : Fin (n + 1), vertical (i, 0) = bottomColor)
    (htop : forall i : Fin (n + 1),
      vertical (i, Fin.last m) = topColor)
    (hverticalEnds : bottomColor ≠ topColor)
    (hleft : forall j : Fin (m + 1), horizontal (0, j) = true)
    (hright : forall j : Fin (m + 1),
      horizontal (Fin.last n, j) = false) :
    exists x : PreferenceGridVertex n m,
      vertical x = true /\ horizontal x = true /\
      (exists xVertical : PreferenceGridVertex n m,
        KingAdj (preferenceGridSite x) (preferenceGridSite xVertical) /\
          vertical xVertical = false) /\
      (exists xHorizontal : PreferenceGridVertex n m,
        KingAdj (preferenceGridSite x) (preferenceGridSite xHorizontal) /\
          horizontal xHorizontal = false) := by
  classical
  have hreach := preferenceInterface_left_reachable_right vertical hn
    bottomColor topColor hbottom htop hverticalEnds
  have hbottomDegree :=
    preferenceInterface_bottom_degree_zero vertical bottomColor hbottom
  have htopDegree :=
    preferenceInterface_top_degree_zero vertical topColor htop
  have hflag := preferenceFlagCrossing_of_reachable vertical
    hbottomDegree htopDegree hreach
  obtain ⟨leftPoint, rightPoint, hleftCol, hrightCol, hboundary⟩ :=
    preferenceGridBoundary_reachable_left_right_of_flagCrossing vertical hflag
  have hsiteReach := hboundary.map (preferenceGridBoundaryGraphHom vertical)
  obtain ⟨p⟩ := hsiteReach
  let leftSite := preferenceGridBoundaryToSite vertical leftPoint
  let rightSite := preferenceGridBoundaryToSite vertical rightPoint
  have hleftMem : (leftSite : Site 2) ∈ preferenceGridTrueSet horizontal := by
    have hi : leftPoint.val.1 = 0 := Fin.ext hleftCol
    have hp : leftPoint.val = (0, leftPoint.val.2) := Prod.ext hi rfl
    change preferenceGridSite leftPoint.val ∈ preferenceGridTrueSet horizontal
    rw [preferenceGridTrueSet, preferenceGridSite_injective.mem_set_image, Set.mem_ofPred_eq, hp]
    exact hleft leftPoint.val.2
  have hrightNot : (rightSite : Site 2) ∉ preferenceGridTrueSet horizontal := by
    have hi : rightPoint.val.1 = Fin.last n := Fin.ext hrightCol
    have hp : rightPoint.val = (Fin.last n, rightPoint.val.2) := Prod.ext hi rfl
    change preferenceGridSite rightPoint.val ∉ preferenceGridTrueSet horizontal
    rw [preferenceGridTrueSet, preferenceGridSite_injective.mem_set_image, Set.mem_ofPred_eq, hp]
    simp [hright]
  have hwitness := exists_preference_witness_of_boundary_walk
    (preferenceGridRectangle n m) (preferenceGridTrueSet vertical)
    (preferenceGridTrueSet horizontal) p hleftMem hrightNot
  obtain ⟨xSite, ⟨x, _hxuniv, rfl⟩, hxVertical, hxHorizontal,
      ⟨xVerticalSite, ⟨xVertical, _hxVerticalUniv, rfl⟩, hxVerticalAdj, hxVerticalNot⟩,
      ⟨xHorizontalSite, ⟨xHorizontal, _hxHorizontalUniv, rfl⟩, hxHorizontalAdj,
        hxHorizontalNot⟩⟩ := hwitness
  simp only [preferenceGridTrueSet, preferenceGridSite_injective.mem_set_image, Set.mem_ofPred_eq,
    Bool.not_eq_true] at hxVertical hxHorizontal hxVerticalNot hxHorizontalNot
  exact ⟨x, hxVertical, hxHorizontal, ⟨xVertical, hxVerticalAdj, hxVerticalNot⟩,
    ⟨xHorizontal, hxHorizontalAdj, hxHorizontalNot⟩⟩

end StatMech.FK.PeriodicPlanar
