/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.StatisticalMechanics.RandomCluster.PeriodicPlanar.Sheffield.TemplateCrossings

/-!
# Common squares with connectors at all four sides

Squares `[-M, M]²` carrying four translated boxes, one near each side, each connected to its own
side with probability tending to one, with room for a buffered connector around every box.

## i. Overview

`E.UniformConnectorCrossingRadius mu radius` is the uniform local-to-global crossing bound: for
every placement of a buffered connector inside a rectangle, if the box at `x` prefers the bottom
and the left side while one king-move neighbor prefers the top and another the right side, then
`max (vertical crossing) (horizontal crossing) → 1`.

`E.ConnectorReadyCommonSquareData mu radius` packages a sequence of squares `[-M n, M n]²` and
four sites `baseLeft`, `baseRight`, `baseBottom`, `baseTop` such that the buffered connector of
radius `radius n` around each site lies in the square and the box `P.orbitBox n` at each site is
connected inside the square to the matching side with probability tending to `1`.

Such data exist for every connector radius under FKG, translation invariance and almost sure
uniqueness of the infinite cluster; they are obtained from the four-sided placements of
`CommonRectangle` by shifting each site inward by `commonRect*Shift`. Given primal and dual
data, the last result chooses horizontal and vertical extents so that the preference grids
spanned by the four sites, on both lattices, fit in a common enlarged rectangle.

## ii. Key results

- `PeriodicPlaneEmbedding.exists_connectorReadyCommonSquareData` : connector-ready common squares
  exist for every radius. Conditional on `mu` a probability measure that is FKG (`hFKG`),
  translation invariant (`hTI`) and has an almost surely unique infinite cluster (`hunique`).
- `PeriodicPlaneEmbedding.exists_uniformConnectorRadius_with_commonSquare` : a radius for which
  the uniform crossing bound holds together with connector-ready common squares. Same
  hypotheses.
- `exists_matchedPreferenceGrid_connectorContainment` : matched primal and dual preference grids
  inside a common rectangle. Unconditional given the two data packages.

## iii. Table of contents

- A. Uniform crossing radius and connector-ready squares
- B. Existence of connector-ready squares
- C. Matched primal and dual preference grids

## iv. References

- S. Sheffield, *Random Surfaces*, Astérisque 304 (2005), Ch. 9.
-/

@[expose] public section

open Filter MeasureTheory Set Topology

namespace StatMech.FK.PeriodicPlanar

open StatMech.Lattice

variable {V : Type*} [DecidableEq V] [Countable V]
  {P : PeriodicGraph V}

/-! ## A. Uniform crossing radius and connector-ready squares -/

/-- Uniform local-to-global crossing bound at connector radius `radius`: whenever the buffered
connector around `x n` lies in the rectangle, the box at `x n` prefers bottom and left, and two
king-move neighbors of `x n` prefer top and right respectively, the larger of the vertical and
horizontal crossing probabilities of the rectangle tends to `1`. -/
def PeriodicPlaneEmbedding.UniformConnectorCrossingRadius
    (E : PeriodicPlaneEmbedding P)
    (mu : Measure (ConfigSpace (Sym2 V))) (radius : Nat -> Nat) : Prop :=
  forall (x : Nat -> Site 2)
    (ijVertical ijHorizontal : Nat -> Fin 3 × Fin 3)
    (a b c d : Nat -> Real),
    (forall n, (P.shift (x n) ''
      (P.orbitBox (P.bufferedRadius (radius n)) : Set V)) ⊆
        E.rectVertices (a n) (b n) (c n) (d n)) ->
    (forall n,
      mu.real (E.rectSideConnectionEvent (a n) (b n) (c n) (d n)
        ((P.orbitBox n).image (P.shift (x n)) : Set V)
        (E.rectTopBoundaryVertices (a n) (b n) (c n) (d n))) <=
      mu.real (E.rectSideConnectionEvent (a n) (b n) (c n) (d n)
        ((P.orbitBox n).image (P.shift (x n)) : Set V)
        (E.rectBottomBoundaryVertices (a n) (b n) (c n) (d n)))) ->
    (forall n,
      mu.real (E.rectSideConnectionEvent (a n) (b n) (c n) (d n)
        ((P.orbitBox n).image (P.shift (x n)) : Set V)
        (E.rectRightBoundaryVertices (a n) (b n) (c n) (d n))) <=
      mu.real (E.rectSideConnectionEvent (a n) (b n) (c n) (d n)
        ((P.orbitBox n).image (P.shift (x n)) : Set V)
        (E.rectLeftBoundaryVertices (a n) (b n) (c n) (d n)))) ->
    (forall n,
      mu.real (E.rectSideConnectionEvent (a n) (b n) (c n) (d n)
        ((P.orbitBox n).image
          (P.shift (x n + preferenceKingOffset (ijVertical n))) : Set V)
        (E.rectBottomBoundaryVertices (a n) (b n) (c n) (d n))) <=
      mu.real (E.rectSideConnectionEvent (a n) (b n) (c n) (d n)
        ((P.orbitBox n).image
          (P.shift (x n + preferenceKingOffset (ijVertical n))) : Set V)
        (E.rectTopBoundaryVertices (a n) (b n) (c n) (d n)))) ->
    (forall n,
      mu.real (E.rectSideConnectionEvent (a n) (b n) (c n) (d n)
        ((P.orbitBox n).image
          (P.shift (x n + preferenceKingOffset (ijHorizontal n))) : Set V)
        (E.rectLeftBoundaryVertices (a n) (b n) (c n) (d n))) <=
      mu.real (E.rectSideConnectionEvent (a n) (b n) (c n) (d n)
        ((P.orbitBox n).image
          (P.shift (x n + preferenceKingOffset (ijHorizontal n))) : Set V)
        (E.rectRightBoundaryVertices (a n) (b n) (c n) (d n)))) ->
    Tendsto (fun n => max
      (mu.real (E.verticalCrossingEvent (a n) (b n) (c n) (d n)))
      (mu.real (E.horizontalCrossingEvent (a n) (b n) (c n) (d n))))
      atTop (nhds 1)

/-- A sequence of squares `[-M n, M n]²` with four sites, one for each side, such that the buffered
connector of radius `radius n` around each site lies in the square and the box `P.orbitBox n` at
each site is connected inside the square to its own side with probability tending to `1`. -/
structure PeriodicPlaneEmbedding.ConnectorReadyCommonSquareData
    (E : PeriodicPlaneEmbedding P)
    (mu : Measure (ConfigSpace (Sym2 V))) (radius : Nat -> Nat) where
  M : Nat -> Nat
  baseLeft : Nat -> Site 2
  baseRight : Nat -> Site 2
  baseBottom : Nat -> Site 2
  baseTop : Nat -> Site 2
  connectorLeft : forall n,
    P.shift (baseLeft n) ''
        (P.orbitBox (P.bufferedRadius (radius n)) : Set V) ⊆
      E.rectVertices (-(M n : Real)) (M n : Real)
        (-(M n : Real)) (M n : Real)
  connectorRight : forall n,
    P.shift (baseRight n) ''
        (P.orbitBox (P.bufferedRadius (radius n)) : Set V) ⊆
      E.rectVertices (-(M n : Real)) (M n : Real)
        (-(M n : Real)) (M n : Real)
  connectorBottom : forall n,
    P.shift (baseBottom n) ''
        (P.orbitBox (P.bufferedRadius (radius n)) : Set V) ⊆
      E.rectVertices (-(M n : Real)) (M n : Real)
        (-(M n : Real)) (M n : Real)
  connectorTop : forall n,
    P.shift (baseTop n) ''
        (P.orbitBox (P.bufferedRadius (radius n)) : Set V) ⊆
      E.rectVertices (-(M n : Real)) (M n : Real)
        (-(M n : Real)) (M n : Real)
  leftLimit : Tendsto (fun n => mu.real
    (E.rectSideConnectionEvent (-(M n : Real)) (M n : Real)
      (-(M n : Real)) (M n : Real)
      (P.shift (baseLeft n) '' (P.orbitBox n : Set V))
      (E.rectLeftBoundaryVertices (-(M n : Real)) (M n : Real)
        (-(M n : Real)) (M n : Real)))) atTop (nhds 1)
  rightLimit : Tendsto (fun n => mu.real
    (E.rectSideConnectionEvent (-(M n : Real)) (M n : Real)
      (-(M n : Real)) (M n : Real)
      (P.shift (baseRight n) '' (P.orbitBox n : Set V))
      (E.rectRightBoundaryVertices (-(M n : Real)) (M n : Real)
        (-(M n : Real)) (M n : Real)))) atTop (nhds 1)
  bottomLimit : Tendsto (fun n => mu.real
    (E.rectSideConnectionEvent (-(M n : Real)) (M n : Real)
      (-(M n : Real)) (M n : Real)
      (P.shift (baseBottom n) '' (P.orbitBox n : Set V))
      (E.rectBottomBoundaryVertices (-(M n : Real)) (M n : Real)
        (-(M n : Real)) (M n : Real)))) atTop (nhds 1)
  topLimit : Tendsto (fun n => mu.real
    (E.rectSideConnectionEvent (-(M n : Real)) (M n : Real)
      (-(M n : Real)) (M n : Real)
      (P.shift (baseTop n) '' (P.orbitBox n : Set V))
      (E.rectTopBoundaryVertices (-(M n : Real)) (M n : Real)
        (-(M n : Real)) (M n : Real)))) atTop (nhds 1)

/-! ## B. Existence of connector-ready squares -/

/-- Connector-ready common squares exist for every connector radius, for an FKG, translation
invariant probability measure with an almost surely unique infinite cluster. -/
lemma PeriodicPlaneEmbedding.exists_connectorReadyCommonSquareData
    (E : PeriodicPlaneEmbedding P)
    (mu : Measure (ConfigSpace (Sym2 V))) [IsProbabilityMeasure mu]
    (hFKG : Universality.PositivelyAssociated mu) (hTI : P.IsTranslationInvariant mu)
    (hunique : mu {omega | P.HasUniqueInfiniteCluster omega} = 1)
    (radius : Nat -> Nat) :
    Nonempty (E.ConnectorReadyCommonSquareData mu radius) := by
  let buffer : Nat -> Nat := fun n =>
    max n (P.bufferedRadius (radius n))
  have hbuffer (n : Nat) : n <= buffer n := Nat.le_max_left _ _
  obtain ⟨M, baseL, baseR, baseB, baseT,
      hleft, hright, hbottom, htop,
      hleftLimit, hrightLimit, hbottomLimit, htopLimit⟩ :=
    E.exists_commonSquare_fourBoundaryPlacements
      mu hFKG hTI hunique buffer hbuffer
  let zLeft : Nat -> Site 2 := fun n => baseL n + commonRectLeftShift M n
  let zRight : Nat -> Site 2 := fun n => baseR n + commonRectRightShift M n
  let zBottom : Nat -> Site 2 := fun n => baseB n + commonRectBottomShift M n
  let zTop : Nat -> Site 2 := fun n => baseT n + commonRectTopShift M n
  have hshiftSet (z b : Site 2) (S : Set V) :
      P.shift z '' (P.shift b '' S) = P.shift (b + z) '' S := by
    rw [Set.image_image]
    apply congrArg (fun f : V -> V => f '' S)
    funext x
    exact (P.shift_add b z x).symm
  have hconnector (b z : Site 2) (n : Nat) {R : Set V}
      (h : P.shift z '' (P.shift b '' (P.orbitBox (buffer n) : Set V)) ⊆ R) :
      P.shift (b + z) '' (P.orbitBox (P.bufferedRadius (radius n)) : Set V) ⊆ R := by
    rw [← hshiftSet]
    exact (Set.image_mono (Set.image_mono (fun v hv =>
      P.orbitBox_mono (Nat.le_max_right _ _) hv))).trans h
  refine ⟨{
    M := M
    baseLeft := zLeft
    baseRight := zRight
    baseBottom := zBottom
    baseTop := zTop
    connectorLeft := fun n =>
      hconnector (baseL n) (commonRectLeftShift M n) n (hleft n)
    connectorRight := fun n =>
      hconnector (baseR n) (commonRectRightShift M n) n (hright n)
    connectorBottom := fun n =>
      hconnector (baseB n) (commonRectBottomShift M n) n (hbottom n)
    connectorTop := fun n =>
      hconnector (baseT n) (commonRectTopShift M n) n (htop n)
    leftLimit := ?_
    rightLimit := ?_
    bottomLimit := ?_
    topLimit := ?_ }⟩
  · simpa only [zLeft, ← hshiftSet] using hleftLimit
  · simpa only [zRight, ← hshiftSet] using hrightLimit
  · simpa only [zBottom, ← hshiftSet] using hbottomLimit
  · simpa only [zTop, ← hshiftSet] using htopLimit

/-- There is a connector radius for which the uniform crossing bound holds and connector-ready
common squares exist, for an FKG, translation invariant probability measure with an almost surely
unique infinite cluster. -/
lemma PeriodicPlaneEmbedding.exists_uniformConnectorRadius_with_commonSquare
    (E : PeriodicPlaneEmbedding P)
    (mu : Measure (ConfigSpace (Sym2 V))) [IsProbabilityMeasure mu]
    (hFKG : Universality.PositivelyAssociated mu) (hTI : P.IsTranslationInvariant mu)
    (hunique : mu {omega | P.HasUniqueInfiniteCluster omega} = 1) :
    exists radius : Nat -> Nat,
      E.UniformConnectorCrossingRadius mu radius ∧
        Nonempty (E.ConnectorReadyCommonSquareData mu radius) := by
  obtain ⟨radius, hradius⟩ :=
    E.exists_uniform_connectorRadius_crossing_max_tendsto_one
      mu hFKG hTI hunique
  exact ⟨radius, hradius,
    E.exists_connectorReadyCommonSquareData
      mu hFKG hTI hunique radius⟩

/-! ## C. Matched primal and dual preference grids -/

variable {W : Type*} [DecidableEq W] [Countable W]
  {Pdual : PeriodicGraph W}

omit [Countable V] in
/-- Let `D` be connector-ready common square data, `n` an index and `M` a size with
`D.M n ≤ M`, and let `extentX`, `extentY` make the boundary preference grid spanned by the four
sites of `D` at `n` nondegenerate (`0 < baseRight 0 + extentX - baseLeft 0` and
`0 < baseTop 1 + extentY - baseBottom 1`). Then the buffered connector of radius `radius n`
around every vertex of that grid lies in `[-M, M + extentX] × [-M, M + extentY]`. -/
private lemma PeriodicPlaneEmbedding.ConnectorReadyCommonSquareData.gridConnector_subset_rect
    {E : PeriodicPlaneEmbedding P} {mu : Measure (ConfigSpace (Sym2 V))} {radius : Nat -> Nat}
    (D : E.ConnectorReadyCommonSquareData mu radius) (n M extentX extentY : Nat)
    (hM : D.M n <= M)
    (hX : 0 < D.baseRight n 0 + (extentX : Int) - D.baseLeft n 0)
    (hY : 0 < D.baseTop n 1 + (extentY : Int) - D.baseBottom n 1)
    (v : PreferenceGridVertex
      (boundaryGridWidth extentX (D.baseLeft n) (D.baseRight n))
      (boundaryGridHeight extentY (D.baseBottom n) (D.baseTop n))) :
    P.shift (boundaryGridBase (D.baseLeft n) (D.baseBottom n) + preferenceGridSite v) ''
        (P.orbitBox (P.bufferedRadius (radius n)) : Set V) ⊆
      E.rectVertices (-(M : Real)) (M + extentX : Real) (-(M : Real)) (M + extentY : Real) := by
  have hMR : (D.M n : Real) <= M := by exact_mod_cast hM
  have henlarge : E.rectVertices (-(D.M n : Real))
      (D.M n : Real) (-(D.M n : Real)) (D.M n : Real) ⊆
    E.rectVertices (-(M : Real)) (M : Real) (-(M : Real)) (M : Real) := by
    apply E.rectVertices_mono <;> linarith
  exact E.preferenceGrid_translatedSet_subset_rect_of_commonSquare M extentX extentY
    (D.baseLeft n) (D.baseRight n) (D.baseBottom n) (D.baseTop n) hX hY
    (P.orbitBox (P.bufferedRadius (radius n)) : Set V)
    ((D.connectorLeft n).trans henlarge)
    ((D.connectorRight n).trans henlarge)
    ((D.connectorBottom n).trans henlarge)
    ((D.connectorTop n).trans henlarge) v

omit [Countable V] [Countable W] in
/-- Given connector-ready common squares for a primal and a dual lattice, there are horizontal and
vertical extents for which the boundary preference grids of both lattices are nondegenerate and all
their buffered connectors fit in the common rectangle `[-M, M + extentX] × [-M, M + extentY]`, `M`
the larger of the two square sizes. -/
lemma exists_matchedPreferenceGrid_connectorContainment
    (E : PeriodicPlaneEmbedding P)
    (Edual : PeriodicPlaneEmbedding Pdual)
    {mu : Measure (ConfigSpace (Sym2 V))}
    {muDual : Measure (ConfigSpace (Sym2 W))}
    {radius radiusDual : Nat -> Nat}
    (primal : E.ConnectorReadyCommonSquareData mu radius)
    (dual : Edual.ConnectorReadyCommonSquareData muDual radiusDual) :
    let commonM : Nat -> Nat := fun n => max (primal.M n) (dual.M n)
    exists extentX extentY : Nat -> Nat,
      (forall n, 0 < primal.baseRight n 0 + (extentX n : Int) -
        primal.baseLeft n 0) ∧
      (forall n, 0 < dual.baseRight n 0 + (extentX n : Int) -
        dual.baseLeft n 0) ∧
      (forall n, 0 < primal.baseTop n 1 + (extentY n : Int) -
        primal.baseBottom n 1) ∧
      (forall n, 0 < dual.baseTop n 1 + (extentY n : Int) -
        dual.baseBottom n 1) ∧
      (forall n (v : PreferenceGridVertex
          (boundaryGridWidth (extentX n) (primal.baseLeft n)
            (primal.baseRight n))
          (boundaryGridHeight (extentY n) (primal.baseBottom n)
            (primal.baseTop n))),
        P.shift (boundaryGridBase (primal.baseLeft n) (primal.baseBottom n) +
            preferenceGridSite v) ''
            (P.orbitBox (P.bufferedRadius (radius n)) : Set V) ⊆
          E.rectVertices (-(commonM n : Real))
            (commonM n + extentX n : Real) (-(commonM n : Real))
            (commonM n + extentY n : Real)) ∧
      (forall n (v : PreferenceGridVertex
          (boundaryGridWidth (extentX n) (dual.baseLeft n)
            (dual.baseRight n))
          (boundaryGridHeight (extentY n) (dual.baseBottom n)
            (dual.baseTop n))),
        Pdual.shift (boundaryGridBase (dual.baseLeft n) (dual.baseBottom n) +
            preferenceGridSite v) ''
            (Pdual.orbitBox
              (Pdual.bufferedRadius (radiusDual n)) : Set W) ⊆
          Edual.rectVertices (-(commonM n : Real))
            (commonM n + extentX n : Real) (-(commonM n : Real))
            (commonM n + extentY n : Real)) := by
  dsimp only
  choose extentX extentY _hminX _hminY hpX hdX hpY hdY using fun n =>
    exists_commonPreferenceExtents_ge
      (primal.baseLeft n) (primal.baseRight n)
      (primal.baseBottom n) (primal.baseTop n)
      (dual.baseLeft n) (dual.baseRight n)
      (dual.baseBottom n) (dual.baseTop n) 0 0
  refine ⟨extentX, extentY, hpX, hdX, hpY, hdY, ?_, ?_⟩
  · intro n
    exact primal.gridConnector_subset_rect n (max (primal.M n) (dual.M n))
      (extentX n) (extentY n) (Nat.le_max_left _ _) (hpX n) (hpY n)
  · intro n
    exact dual.gridConnector_subset_rect n (max (primal.M n) (dual.M n))
      (extentX n) (extentY n) (Nat.le_max_right _ _) (hdX n) (hdY n)

end StatMech.FK.PeriodicPlanar
