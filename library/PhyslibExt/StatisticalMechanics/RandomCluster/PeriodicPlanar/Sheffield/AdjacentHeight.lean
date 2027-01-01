/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.StatisticalMechanics.RandomCluster.PeriodicPlanar.Sheffield.BoundaryBandAssembly

/-!
# Crossings of rectangles at adjacent heights and outward padding

Preference scores on the boundary of a grid of translated templates force, in the limit, a
crossing of a rectangle or of its translate raised by one step (adjacent heights), or of the
rectangle enlarged outward by a padding.

## i. Overview

The file starts with bookkeeping: the axis swap exchanges bottom/top boundaries with left/right
boundaries; any dual pair of periodic plane drawings has one natural number `B > 0` bounding all
edge-arc displacements; and `sheffieldMacroArrayCoordinates` lays out a vertical array of
rectangles of increasing height (step `T`) that grow outward by `4B` at each level.

The probabilistic part extends the preferred-side transfer of `RectanglePreference` in two ways.
Adjacent heights: if `L` reaches the bottom of `[a, b] × [c, d]` and the translate `U` of `R`
by `t` reaches the top of the rectangle raised by `t`, and the two are merged, then
`[a, b] × [c, d + t]` is crossed vertically; with an approximate preference of `R` for the top
side (error `ε`), this gives `A (H A - M_transfer - ε) - M_join ≤ μ(vertical crossing)`.
Outward padding: the same with the sources shifted down and up by `pad`, giving a vertical
crossing of `[a, b] × [c - pad, d + pad]` (and horizontally of `[a - pad, b + pad] × [c, d]`).
A discrete argument on the boundary of a preference grid (`PreferenceGridVertex`) finds a site
and king neighbours at which one of the two transfer bounds applies. With a uniform radius (merge
errors tend to zero under uniqueness), the larger of the two crossing probabilities tends to one.

`macroArray_contradiction_of_crossing_limits` closes the argument for the macro array: primal
start/end crossing limits, adjacent-height limits and dual limits on every rectangle of the array
are incompatible (it reduces to
`PeriodicPlanarDualPair.adjacent_rectangles_contradiction_of_max_limits`).

Headline fidelity: the crossing-limit results are proved conditionally on FKG, translation
invariance, almost sure uniqueness of the infinite cluster, a template hitting the infinite
cluster with probability tending to one, and the boundary preference inequalities (or boundary
score lower bounds `p n → 1`) given as hypotheses. `macroArray_contradiction_of_crossing_limits`
concludes `False` from its limit hypotheses (it states that they are jointly impossible). The
bookkeeping results are unconditional.

## ii. Key results

- `PeriodicPlanarDualPair.exists_common_nat_edgeArc_displacement_bound`
- `PeriodicPlaneEmbedding.adjacentHeightVerticalCrossing_ge_approxPreferredSide_transfer`
- `PeriodicPlaneEmbedding.outwardVerticalCrossing_ge_approxPreferredSide_transfer`
- `PeriodicPlaneEmbedding.exists_uniformTemplate_outwardBoundaryScores_crossing_max_tendsto_one`
- `PeriodicPlaneEmbedding.`
  `exists_uniformTemplate_adjacentHeightBoundaryScores_crossing_max_tendsto_one`
- `PeriodicPlanarDualPair.macroArray_contradiction_of_crossing_limits`

## iii. Table of contents

- A. Axis swap of boundary sets
- B. A common edge-arc bound and the macro array
- C. Crossings at adjacent heights
- D. Outward padding and its crossing limits
- E. Adjacent-height crossing limits
- F. The macro-array contradiction

## iv. References

- S. Sheffield, *Random Surfaces*, Astérisque 304 (2005), Ch. 9.
- G. Grimmett, *The Random-Cluster Model*, Springer (2006), Ch. 3 (FKG inequality).
-/

@[expose] public section

open Filter MeasureTheory Set SimpleGraph Topology

namespace StatMech.FK.PeriodicPlanar

open StatMech.Lattice

variable {V : Type*} [DecidableEq V] [Countable V]
  {P : PeriodicGraph V}

variable {W : Type*} [DecidableEq W] [Countable W]
  {Pdual : PeriodicGraph W}

/-! ## A. Axis swap of boundary sets -/

omit [Countable V] in
/-- After swapping the two axes, the bottom boundary of `[a, b] × [c, d]` is the left boundary of
`[c, d] × [a, b]`. -/
lemma PeriodicPlaneEmbedding.axisSwap_bottomBoundaryVertices
    (E : PeriodicPlaneEmbedding P) (a b c d : Real) :
    E.axisSwap.rectBottomBoundaryVertices a b c d =
      E.rectLeftBoundaryVertices c d a b := by
  simp only [PeriodicPlaneEmbedding.rectBottomBoundaryVertices, E.axisSwap_rectVertices]
  rfl

omit [Countable V] in
/-- After swapping the two axes, the top boundary of `[a, b] × [c, d]` is the right boundary of `[c,
d] × [a, b]`. -/
lemma PeriodicPlaneEmbedding.axisSwap_topBoundaryVertices
    (E : PeriodicPlaneEmbedding P) (a b c d : Real) :
    E.axisSwap.rectTopBoundaryVertices a b c d =
      E.rectRightBoundaryVertices c d a b := by
  simp only [PeriodicPlaneEmbedding.rectTopBoundaryVertices, E.axisSwap_rectVertices]
  rfl

omit [Countable V] in
/-- After swapping the axes, bottom-side connection events become left-side connection events of the
swapped rectangle. -/
lemma PeriodicPlaneEmbedding.axisSwap_bottomBoundaryEvent
    (E : PeriodicPlaneEmbedding P) (a b c d : Real) (S : Set V) :
    E.axisSwap.rectSideConnectionEvent a b c d S
        (E.axisSwap.rectBottomBoundaryVertices a b c d) =
      E.rectSideConnectionEvent c d a b S
        (E.rectLeftBoundaryVertices c d a b) := by
  rw [PeriodicPlaneEmbedding.rectSideConnectionEvent, E.axisSwap_rectVertices,
    E.axisSwap_bottomBoundaryVertices]
  rfl

omit [Countable V] in
/-- After swapping the axes, top-side connection events become right-side connection events of the
swapped rectangle. -/
lemma PeriodicPlaneEmbedding.axisSwap_topBoundaryEvent
    (E : PeriodicPlaneEmbedding P) (a b c d : Real) (S : Set V) :
    E.axisSwap.rectSideConnectionEvent a b c d S
        (E.axisSwap.rectTopBoundaryVertices a b c d) =
      E.rectSideConnectionEvent c d a b S
        (E.rectRightBoundaryVertices c d a b) := by
  rw [PeriodicPlaneEmbedding.rectSideConnectionEvent, E.axisSwap_rectVertices,
    E.axisSwap_topBoundaryVertices]
  rfl

/-! ## B. A common edge-arc bound and the macro array -/

/-- A dual pair of periodic plane drawings has a common bound `B : ℕ`, `B > 0`, on the coordinate
displacement of every primal and every dual edge arc from its starting vertex. -/
lemma PeriodicPlanarDualPair.exists_common_nat_edgeArc_displacement_bound
    (D : PeriodicPlanarDualPair P Pdual) :
    ∃ B : Nat, 0 < B ∧
      (∀ {x y : V} (hxy : P.graph.Adj x y) (t) (i : Fin 2),
        |D.primalEmbedding.coordinates
          (D.primalEmbedding.edgeArc hxy t -
            D.primalEmbedding.vertex x) i| ≤ (B : Real)) ∧
      (∀ {x y : W} (hxy : Pdual.graph.Adj x y) (t) (i : Fin 2),
        |D.dualEmbedding.coordinates
          (D.dualEmbedding.edgeArc hxy t -
            D.dualEmbedding.vertex x) i| ≤ (B : Real)) := by
  obtain ⟨R, hRpos, hRp, hRd⟩ :=
    D.exists_common_edgeArc_displacement_bound
  obtain ⟨B, hBR⟩ := exists_nat_gt R
  exact ⟨B, by exact_mod_cast hRpos.trans hBR, fun hxy t i => (hRp hxy t i).trans hBR.le,
    fun hxy t i => (hRd hxy t i).trans hBR.le⟩

/-- The height increment `8B + 1` of the macro array, slightly more than eight edge-arc lengths. -/
def sheffieldMacroIncrement (B : Nat) : Nat := 8 * B + 1

/-- The macro increment exceeds `8B`. -/
lemma sheffieldMacroIncrement_gt_eight_mul (B : Nat) :
    (8 : Real) * B < sheffieldMacroIncrement B := by
  simp [sheffieldMacroIncrement]

/-- Coordinates `(a, b, c, d)` of the `k`-th rectangle of the `n`-th macro array: the base rectangle
widened by `4Bk` on each side, raised by `4Bk` at the bottom and by `Tk` at the top. -/
def sheffieldMacroArrayCoordinates (B T : Nat)
    (a0 b0 c0 d0 : Nat → Real) (n k : Nat) : Real × Real × Real × Real :=
  (a0 n - 4 * B * k,
    b0 n + 4 * B * k,
    c0 n + 4 * B * k,
    d0 n + T * k)

/-- Consecutive macro-array rectangles differ by `4B` in the horizontal bounds and the bottom, and
by `T` in the top. -/
lemma sheffieldMacroArrayCoordinates_adjacent
    (B T : Nat) (a0 b0 c0 d0 : Nat → Real) (n k : Nat) :
    let q := sheffieldMacroArrayCoordinates B T a0 b0 c0 d0
    (q n (k + 1)).1 + 4 * B = (q n k).1 ∧
    (q n (k + 1)).2.1 - 4 * B = (q n k).2.1 ∧
    (q n (k + 1)).2.2.1 = (q n k).2.2.1 + 4 * B ∧
    (q n (k + 1)).2.2.2 =
      (q n k).2.2.2 - 4 * B + (T + 4 * B : Nat) := by
  dsimp only [sheffieldMacroArrayCoordinates]
  push_cast
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

/-- If the base rectangles are wider and taller than `10B` and `T > 8B`, every macro-array rectangle
is wider and taller than `10B`. -/
lemma sheffieldMacroArrayCoordinates_spans
    (B T : Nat) (hT : 8 * B < T)
    (a0 b0 c0 d0 : Nat → Real)
    (hspanX0 : ∀ n, a0 n + 5 * B < b0 n - 5 * B)
    (hspanY0 : ∀ n, c0 n + 5 * B < d0 n - 5 * B) :
    let q := sheffieldMacroArrayCoordinates B T a0 b0 c0 d0
    (∀ n k, (q n k).1 + 5 * B < (q n k).2.1 - 5 * B) ∧
    ∀ n k, (q n k).2.2.1 + 5 * B < (q n k).2.2.2 - 5 * B := by
  dsimp only [sheffieldMacroArrayCoordinates]
  have hTR : (8 : Real) * B < T := by exact_mod_cast hT
  have hB : (0 : Real) ≤ B := B.cast_nonneg
  refine ⟨fun n k => ?_, fun n k => ?_⟩
  · linarith [hspanX0 n, mul_nonneg hB (k.cast_nonneg (α := Real))]
  · nlinarith [hspanY0 n, k.cast_nonneg (α := Real)]

/-! ## C. Crossings at adjacent heights -/

/-- `L` reaches the bottom of `[a, b] × [c, d]`, `U` reaches the top of the rectangle raised by `t`,
and `L` and `U` are merged inside `[a, b] × [c, d + t]`. -/
def PeriodicPlaneEmbedding.finiteAdjacentHeightJoinedVerticalEvent
    (E : PeriodicPlaneEmbedding P) (a b c d : Real) (t : Int)
    (L U : Finset V) : Set (ConfigSpace (Sym2 V)) :=
  (E.rectSideConnectionEvent a b c d (L : Set V)
      (E.rectBottomBoundaryVertices a b c d) ∩
    E.rectSideConnectionEvent a b (c + t) (d + t) (U : Set V)
      (E.rectTopBoundaryVertices a b (c + t) (d + t))) \
    E.rectanglePairMergeErrorUnion a b c (d + t) L U

/-- The adjacent-height joined event is measurable. -/
lemma PeriodicPlaneEmbedding.finiteAdjacentHeightJoinedVerticalEvent_measurableSet
    (E : PeriodicPlaneEmbedding P) (a b c d : Real) (t : Int)
    (L U : Finset V) :
    MeasurableSet
      (E.finiteAdjacentHeightJoinedVerticalEvent a b c d t L U) :=
  ((E.rectSideConnectionEvent_measurableSet a b c d (L : Set V)
      (E.rectBottomBoundaryVertices a b c d)).inter
    (E.rectSideConnectionEvent_measurableSet a b (c + t) (d + t)
      (U : Set V) (E.rectTopBoundaryVertices a b (c + t) (d + t)))).diff
    (E.rectanglePairMergeErrorUnion_measurableSet a b c (d + t) L U)

omit [Countable V] in
/-- For `t ≥ 0`, the adjacent-height joined event implies a vertical crossing of `[a, b] × [c, d +
t]`. -/
lemma PeriodicPlaneEmbedding.finiteAdjacentHeightJoinedVerticalEvent_subset_verticalCrossing
    (E : PeriodicPlaneEmbedding P) (a b c d : Real) (t : Int)
    (ht : 0 ≤ t) (L U : Finset V) :
    E.finiteAdjacentHeightJoinedVerticalEvent a b c d t L U ⊆
      E.verticalCrossingEvent a b c (d + t) := by
  have htR : (0 : Real) ≤ t := by exact_mod_cast ht
  exact (Set.sdiff_subset_sdiff_left (Set.inter_subset_inter
    (E.rectBottomConnectionEvent_mono_otherBounds _ le_rfl le_rfl (le_add_of_nonneg_right htR))
    (E.rectTopConnectionEvent_mono_otherBounds _ le_rfl le_rfl
      (le_add_of_nonneg_right htR)))).trans
    (E.finiteRectangleJoinedVerticalEvent_subset_verticalCrossing a b c (d + t) L U)

/-- FKG bound at adjacent heights: `μ(L → bottom) μ(U → top of raised rectangle) - μ(merge error) ≤
μ(vertical crossing of [a, b] × [c, d + t])`. -/
lemma PeriodicPlaneEmbedding.adjacentHeightVerticalCrossing_measureReal_ge_side_mul_sub_mergeError
    (E : PeriodicPlaneEmbedding P)
    (mu : Measure (ConfigSpace (Sym2 V))) [IsProbabilityMeasure mu]
    (hFKG : Universality.PositivelyAssociated mu) (a b c d : Real) (t : Int) (ht : 0 ≤ t)
    (L U : Finset V) :
    mu.real (E.rectSideConnectionEvent a b c d (L : Set V)
        (E.rectBottomBoundaryVertices a b c d)) *
      mu.real (E.rectSideConnectionEvent a b (c + t) (d + t) (U : Set V)
        (E.rectTopBoundaryVertices a b (c + t) (d + t))) -
      mu.real (E.rectanglePairMergeErrorUnion a b c (d + t) L U) ≤
        mu.real (E.verticalCrossingEvent a b c (d + t)) := by
  refine (sub_le_sub_right (hFKG.probability _ _
    (E.rectSideConnectionEvent_measurableSet a b c d _ _)
    (E.rectSideConnectionEvent_measurableSet a b (c + t) (d + t) _ _)
    (E.rectSideConnectionEvent_isIncreasing a b c d _ _)
    (E.rectSideConnectionEvent_isIncreasing a b (c + t) (d + t) _ _)) _).trans ?_
  exact le_trans le_measureReal_sdiff (measureReal_mono
    (E.finiteAdjacentHeightJoinedVerticalEvent_subset_verticalCrossing a b c d t ht L U))

/-- Approximate preferred-side transfer at adjacent heights: if `R` prefers the top side up to `ε`,
then `A (H A - M_transfer - ε) - M_join ≤ μ(vertical crossing of [a, b] × [c, d + t])`, where `U` is
`R` raised by `t`. Assumes positive association (FKG) and translation invariance for `mu`. -/
lemma PeriodicPlaneEmbedding.adjacentHeightVerticalCrossing_ge_approxPreferredSide_transfer
    (E : PeriodicPlaneEmbedding P)
    (mu : Measure (ConfigSpace (Sym2 V))) [IsProbabilityMeasure mu]
    (hFKG : Universality.PositivelyAssociated mu) (hTI : P.IsTranslationInvariant mu)
    (a b c d : Real) (t : Int) (ht : 0 ≤ t)
    (L R : Finset V) (epsilon : Real)
    (hOpposite :
      mu.real (E.rectSideConnectionEvent a b c d (R : Set V)
        (E.rectBottomBoundaryVertices a b c d)) ≤
      mu.real (E.rectSideConnectionEvent a b c d (R : Set V)
        (E.rectTopBoundaryVertices a b c d)) + epsilon) :
    let U := R.image (P.shift (verticalShift t))
    let A := mu.real (E.rectSideConnectionEvent a b c d (L : Set V)
      (E.rectBottomBoundaryVertices a b c d))
    let H := mu.real (P.setHitsInfinite (R : Set V))
    let Mtransfer := mu.real (E.rectanglePairMergeErrorUnion a b c d L R)
    let Mjoin := mu.real
      (E.rectanglePairMergeErrorUnion a b c (d + t) L U)
    A * (H * A - Mtransfer - epsilon) - Mjoin ≤
      mu.real (E.verticalCrossingEvent a b c (d + t)) := by
  dsimp only
  have htransfer := E.rectSide_measureReal_ge_hits_mul_side_sub_mergeError
    mu hFKG a b c d L R (E.rectBottomBoundaryVertices a b c d)
  have htranslate := E.rectTopConnection_translate_measureReal_eq
    mu hTI (verticalShift t) a b c d (R : Set V)
  have hcross := E.adjacentHeightVerticalCrossing_measureReal_ge_side_mul_sub_mergeError
    mu hFKG a b c d t ht L (R.image (P.shift (verticalShift t)))
  simp only [verticalShift_zero_apply, verticalShift_one_apply, Int.cast_zero, add_zero]
    at htranslate
  rw [Finset.coe_image, htranslate] at hcross
  refine le_trans (sub_le_sub_right (mul_le_mul_of_nonneg_left ?_ measureReal_nonneg) _) hcross
  linarith

/-! ## D. Outward padding and its crossing limits -/

/-- Approximate preferred-side transfer with outward padding: the bound of
`adjacentHeightVerticalCrossing_ge_approxPreferredSide_transfer` for the vertical crossing of
`[a, b] × [c - pad, d + pad]`, using sources shifted down and up by `pad`. Assumes positive
association (FKG) and translation invariance for `mu`. -/
lemma PeriodicPlaneEmbedding.outwardVerticalCrossing_ge_approxPreferredSide_transfer
    (E : PeriodicPlaneEmbedding P)
    (mu : Measure (ConfigSpace (Sym2 V))) [IsProbabilityMeasure mu]
    (hFKG : Universality.PositivelyAssociated mu) (hTI : P.IsTranslationInvariant mu)
    (a b c d : Real) (pad : Int) (hpad : 0 ≤ pad)
    (L R : Finset V) (epsilon : Real)
    (hOpposite :
      mu.real (E.rectSideConnectionEvent a b c d (R : Set V)
        (E.rectBottomBoundaryVertices a b c d)) ≤
      mu.real (E.rectSideConnectionEvent a b c d (R : Set V)
        (E.rectTopBoundaryVertices a b c d)) + epsilon) :
    let Ldown := L.image (P.shift (verticalShift (-pad)))
    let Rdown := R.image (P.shift (verticalShift (-pad)))
    let Rup := R.image (P.shift (verticalShift pad))
    let A := mu.real (E.rectSideConnectionEvent a b c d (L : Set V)
      (E.rectBottomBoundaryVertices a b c d))
    let H := mu.real (P.setHitsInfinite (R : Set V))
    let Mtransfer := mu.real
      (E.rectanglePairMergeErrorUnion a b (c - pad) (d - pad) Ldown Rdown)
    let Mjoin := mu.real
      (E.rectanglePairMergeErrorUnion a b (c - pad) (d + pad) Ldown Rup)
    A * (H * A - Mtransfer - epsilon) - Mjoin ≤
      mu.real (E.verticalCrossingEvent a b (c - pad) (d + pad)) := by
  dsimp only
  have hbottom (S : Finset V) := E.rectBottomConnection_translate_measureReal_eq
    mu hTI (verticalShift (-pad)) a b c d (S : Set V)
  have htop := E.rectTopConnection_translate_measureReal_eq
    mu hTI (verticalShift (-pad)) a b c d (R : Set V)
  simp only [verticalShift_zero_apply, verticalShift_one_apply, Int.cast_zero, add_zero,
    Int.cast_neg, ← sub_eq_add_neg, ← Finset.coe_image] at hbottom htop
  have hRup : (R.image (P.shift (verticalShift (-pad)))).image (P.shift (verticalShift (2 * pad))) =
      R.image (P.shift (verticalShift pad)) := by
    apply Finset.coe_injective
    simp only [Finset.coe_image, P.shift_image_vertical_add]
    rw [show -pad + 2 * pad = pad by ring]
  have hraw := E.adjacentHeightVerticalCrossing_ge_approxPreferredSide_transfer
    mu hFKG hTI a b (c - pad) (d - pad) (2 * pad) (mul_nonneg (by norm_num) hpad)
    (L.image (P.shift (verticalShift (-pad)))) (R.image (P.shift (verticalShift (-pad)))) epsilon
    (by rwa [hbottom, htop])
  have hHits := P.setHitsInfinite_translate_measureReal_eq
    mu hTI (verticalShift (-pad)) (R : Set V)
  dsimp only at hraw
  rwa [hRup, hbottom, Finset.coe_image, hHits,
    show d - pad + ((2 * pad : Int) : Real) = d + pad by push_cast; ring] at hraw

/-- Horizontal version of `outwardVerticalCrossing_ge_approxPreferredSide_transfer`, for
`[a - pad, b + pad] × [c, d]`. Assumes positive association (FKG) and translation invariance for
`mu`. -/
lemma PeriodicPlaneEmbedding.outwardHorizontalCrossing_ge_approxPreferredSide_transfer
    (E : PeriodicPlaneEmbedding P)
    (mu : Measure (ConfigSpace (Sym2 V))) [IsProbabilityMeasure mu]
    (hFKG : Universality.PositivelyAssociated mu) (hTI : P.IsTranslationInvariant mu)
    (a b c d : Real) (pad : Int) (hpad : 0 ≤ pad)
    (L R : Finset V) (epsilon : Real)
    (hOpposite :
      mu.real (E.rectSideConnectionEvent a b c d (R : Set V)
        (E.rectLeftBoundaryVertices a b c d)) ≤
      mu.real (E.rectSideConnectionEvent a b c d (R : Set V)
        (E.rectRightBoundaryVertices a b c d)) + epsilon) :
    let Lleft := L.image (P.shift (horizontalShift (-pad)))
    let Rleft := R.image (P.shift (horizontalShift (-pad)))
    let Rright := R.image (P.shift (horizontalShift pad))
    let A := mu.real (E.rectSideConnectionEvent a b c d (L : Set V)
      (E.rectLeftBoundaryVertices a b c d))
    let H := mu.real (P.setHitsInfinite (R : Set V))
    let Mtransfer := mu.real
      (E.rectanglePairMergeErrorUnion (a - pad) (b - pad) c d Lleft Rleft)
    let Mjoin := mu.real
      (E.rectanglePairMergeErrorUnion (a - pad) (b + pad) c d Lleft Rright)
    A * (H * A - Mtransfer - epsilon) - Mjoin ≤
      mu.real (E.horizontalCrossingEvent (a - pad) (b + pad) c d) := by
  dsimp only
  have haxis := E.axisSwap.outwardVerticalCrossing_ge_approxPreferredSide_transfer
    mu hFKG (P.axisSwap_isTranslationInvariant mu hTI) c d a b pad hpad L R epsilon
    (by simpa only [E.axisSwap_bottomBoundaryEvent, E.axisSwap_topBoundaryEvent] using hOpposite)
  have hshift (t : Int) : P.axisSwap.shift (verticalShift t) = P.shift (horizontalShift t) := by
    change P.shift (siteAxisSwap (verticalShift t)) = _
    congr 1
    ext i
    fin_cases i <;> simp [siteAxisSwap]
  have hmerge (x y : Real) (S T : Finset V) :
      E.axisSwap.rectanglePairMergeErrorUnion c d x y S T =
        E.rectanglePairMergeErrorUnion x y c d S T := by
    rw [PeriodicPlaneEmbedding.rectanglePairMergeErrorUnion, E.axisSwap_rectVertices]
    rfl
  simp only [E.axisSwap_bottomBoundaryEvent, hshift, hmerge] at haxis
  exact haxis.trans (measureReal_mono
    (E.axisSwap_verticalCrossingEvent_subset_horizontalCrossingEvent c d (a - pad) (b + pad)))

/-- On a preference grid whose boundary scores prefer the outer sides up to `ε`, some site and king
neighbours satisfy the fourth-root bound and one of the two outward transfer bounds. See also
`PeriodicPlaneEmbedding.exists_outward_mixed_approxPreferredSide_crossing_branch` (stronger: two
rectangles). Assumes positive association (FKG) and translation invariance for `mu`. -/
lemma PeriodicPlaneEmbedding.exists_outward_approxPreferredSide_crossing_branch
    (E : PeriodicPlaneEmbedding P)
    (mu : Measure (ConfigSpace (Sym2 V))) [IsProbabilityMeasure mu]
    (hFKG : Universality.PositivelyAssociated mu) (hTI : P.IsTranslationInvariant mu)
    (a b c d : Real) (pad : Int) (hpad : 0 ≤ pad)
    {width height : Nat} (hwidth : 0 < width) (hheight : 0 < height)
    (epsilon : Real) (hepsilon : 0 ≤ epsilon)
    (source : PreferenceGridVertex width height → Finset V)
    (bottom top left right : PreferenceGridVertex width height → Real)
    (hsource : ∀ x, (source x : Set V) ⊆ E.rectVertices a b c d)
    (hbottomScore : ∀ x, bottom x = mu.real
      (E.rectSideConnectionEvent a b c d (source x : Set V)
        (E.rectBottomBoundaryVertices a b c d)))
    (htopScore : ∀ x, top x = mu.real
      (E.rectSideConnectionEvent a b c d (source x : Set V)
        (E.rectTopBoundaryVertices a b c d)))
    (hleftScore : ∀ x, left x = mu.real
      (E.rectSideConnectionEvent a b c d (source x : Set V)
        (E.rectLeftBoundaryVertices a b c d)))
    (hrightScore : ∀ x, right x = mu.real
      (E.rectSideConnectionEvent a b c d (source x : Set V)
        (E.rectRightBoundaryVertices a b c d)))
    (hbottom : ∀ i : Fin (width + 1),
      top (i, 0) ≤ bottom (i, 0) + epsilon)
    (htop : ∀ i : Fin (width + 1),
      bottom (i, Fin.last height) ≤ top (i, Fin.last height) + epsilon)
    (hleft : ∀ j : Fin (height + 1),
      right (0, j) ≤ left (0, j) + epsilon)
    (hright : ∀ j : Fin (height + 1),
      left (Fin.last width, j) ≤ right (Fin.last width, j) + epsilon) :
    ∃ x xVertical xHorizontal : PreferenceGridVertex width height,
      KingAdj (preferenceGridSite x) (preferenceGridSite xVertical) ∧
      KingAdj (preferenceGridSite x) (preferenceGridSite xHorizontal) ∧
      ((1 - Real.sqrt (Real.sqrt
            (1 - mu.real (P.setHitsInfinite (source x : Set V)))) ≤
          bottom x + epsilon ∧
        let Ldown := (source x).image (P.shift (verticalShift (-pad)))
        let Rdown :=
          (source xVertical).image (P.shift (verticalShift (-pad)))
        let Rup := (source xVertical).image (P.shift (verticalShift pad))
        let Mtransfer := mu.real
          (E.rectanglePairMergeErrorUnion a b (c - pad) (d - pad)
            Ldown Rdown)
        let Mjoin := mu.real
          (E.rectanglePairMergeErrorUnion a b (c - pad) (d + pad)
            Ldown Rup)
        bottom x *
            (mu.real (P.setHitsInfinite (source xVertical : Set V)) *
              bottom x - Mtransfer - epsilon) - Mjoin ≤
          mu.real (E.verticalCrossingEvent a b (c - pad) (d + pad))) ∨
       (1 - Real.sqrt (Real.sqrt
            (1 - mu.real (P.setHitsInfinite (source x : Set V)))) ≤
          left x + epsilon ∧
        let Lleft := (source x).image (P.shift (horizontalShift (-pad)))
        let Rleft :=
          (source xHorizontal).image (P.shift (horizontalShift (-pad)))
        let Rright :=
          (source xHorizontal).image (P.shift (horizontalShift pad))
        let Mtransfer := mu.real
          (E.rectanglePairMergeErrorUnion (a - pad) (b - pad) c d
            Lleft Rleft)
        let Mjoin := mu.real
          (E.rectanglePairMergeErrorUnion (a - pad) (b + pad) c d
            Lleft Rright)
        left x *
            (mu.real (P.setHitsInfinite (source xHorizontal : Set V)) *
              left x - Mtransfer - epsilon) - Mjoin ≤
          mu.real (E.horizontalCrossingEvent (a - pad) (b + pad) c d))) := by
  obtain ⟨x, xVertical, xHorizontal, hxBottom, hxLeft,
      hxVertical, hxVerticalOpposite, hxHorizontal, hxHorizontalOpposite⟩ :=
    exists_common_weak_approximate_preference_grid_witness
      hwidth hheight epsilon hepsilon bottom top left right
      hbottom htop hleft hright
  simp only [hbottomScore, htopScore, hleftScore, hrightScore]
    at hxBottom hxLeft hxVerticalOpposite hxHorizontalOpposite ⊢
  have hpref := E.preference_max_bottom_left_add_epsilon_ge_fourthRoot
    mu hFKG a b c d (source x : Set V) epsilon hepsilon (hsource x) hxBottom hxLeft
  rw [← max_add_add_right, le_max_iff] at hpref
  exact ⟨x, xVertical, xHorizontal, hxVertical, hxHorizontal, hpref.imp
    (⟨·, E.outwardVerticalCrossing_ge_approxPreferredSide_transfer
      mu hFKG hTI a b c d pad hpad _ _ epsilon hxVerticalOpposite⟩)
    (⟨·, E.outwardHorizontalCrossing_ge_approxPreferredSide_transfer
      mu hFKG hTI a b c d pad hpad _ _ epsilon hxHorizontalOpposite⟩)⟩

/-- Let `source n v` be `template n` translated by `base n + preferenceGridSite v`, where
`template n` hits the infinite cluster with probability tending to one, let `bottom n v` and
`left n v` be the bottom and left side-connection probabilities of `source n v` in
`[a n, b n] × [c n, d n]`, and let `x`, `xVertical`, `xHorizontal` choose grid sites. Suppose
that `ε n → 0`, that the events `Mv0 n`, `Mv1 n`, `Mh0 n`, `Mh1 n` have probabilities tending to
zero, and that for every `n`, writing `root n = 1 - √√(1 - μ(source n (x n) hits ∞))`, either
`root n ≤ bottom n (x n) + ε n` and
`B (μ(source n (xVertical n) hits ∞) B - μ(Mv0 n) - ε n) - μ(Mv1 n) ≤ μ(Cv n)` with
`B = bottom n (x n)`, or `root n ≤ left n (x n) + ε n` and
`L (μ(source n (xHorizontal n) hits ∞) L - μ(Mh0 n) - ε n) - μ(Mh1 n) ≤ μ(Ch n)` with
`L = left n (x n)`. Then `max (μ(Cv n)) (μ(Ch n))` tends to one. Assume `mu` is a
translation-invariant probability measure for `P`. -/
private lemma PeriodicPlaneEmbedding.crossing_max_tendsto_one_of_preferenceGrid_branches
    (E : PeriodicPlaneEmbedding P)
    (mu : Measure (ConfigSpace (Sym2 V))) [IsProbabilityMeasure mu]
    (hTI : P.IsTranslationInvariant mu)
    (template : Nat → Finset V)
    (htemplateHit : Tendsto (fun n =>
      mu.real (P.setHitsInfinite (template n : Set V))) atTop (nhds 1))
    {width height : Nat → Nat} (base : Nat → Site 2) (a b c d epsilon : Nat → Real)
    (hepsilon : Tendsto epsilon atTop (nhds 0))
    (source : (n : Nat) → PreferenceGridVertex (width n) (height n) → Finset V)
    (hsource : ∀ n v,
      source n v = (template n).image (P.shift (base n + preferenceGridSite v)))
    (bottom left : (n : Nat) → PreferenceGridVertex (width n) (height n) → Real)
    (hbottomScore : ∀ n v, bottom n v = mu.real
      (E.rectSideConnectionEvent (a n) (b n) (c n) (d n) (source n v : Set V)
        (E.rectBottomBoundaryVertices (a n) (b n) (c n) (d n))))
    (hleftScore : ∀ n v, left n v = mu.real
      (E.rectSideConnectionEvent (a n) (b n) (c n) (d n) (source n v : Set V)
        (E.rectLeftBoundaryVertices (a n) (b n) (c n) (d n))))
    (x xVertical xHorizontal : (n : Nat) → PreferenceGridVertex (width n) (height n))
    (Mv0 Mv1 Mh0 Mh1 Cv Ch : Nat → Set (ConfigSpace (Sym2 V)))
    (hMv0 : Tendsto (fun n => mu.real (Mv0 n)) atTop (nhds 0))
    (hMv1 : Tendsto (fun n => mu.real (Mv1 n)) atTop (nhds 0))
    (hMh0 : Tendsto (fun n => mu.real (Mh0 n)) atTop (nhds 0))
    (hMh1 : Tendsto (fun n => mu.real (Mh1 n)) atTop (nhds 0))
    (hbranch : ∀ n,
      (1 - Real.sqrt (Real.sqrt
            (1 - mu.real (P.setHitsInfinite (source n (x n) : Set V)))) ≤
          bottom n (x n) + epsilon n ∧
        bottom n (x n) *
            (mu.real (P.setHitsInfinite (source n (xVertical n) : Set V)) *
              bottom n (x n) - mu.real (Mv0 n) - epsilon n) - mu.real (Mv1 n) ≤
          mu.real (Cv n)) ∨
      (1 - Real.sqrt (Real.sqrt
            (1 - mu.real (P.setHitsInfinite (source n (x n) : Set V)))) ≤
          left n (x n) + epsilon n ∧
        left n (x n) *
            (mu.real (P.setHitsInfinite (source n (xHorizontal n) : Set V)) *
              left n (x n) - mu.real (Mh0 n) - epsilon n) - mu.real (Mh1 n) ≤
          mu.real (Ch n))) :
    Tendsto (fun n => max (mu.real (Cv n)) (mu.real (Ch n))) atTop (nhds 1) := by
  have hhit (y : (n : Nat) → PreferenceGridVertex (width n) (height n)) :
      Tendsto (fun n => mu.real (P.setHitsInfinite (source n (y n) : Set V))) atTop (nhds 1) := by
    simpa only [hsource, Finset.coe_image, P.setHitsInfinite_translate_measureReal_eq mu hTI]
      using htemplateHit
  have hroot := (((hhit x).const_sub 1).sqrt.sqrt).const_sub 1
  simp only [sub_self, Real.sqrt_zero, sub_zero] at hroot
  simp only [hbottomScore, hleftScore] at hbranch
  have hsum {A H M0 M1 e C : Real} (hA : 0 ≤ A) (hM0 : 0 ≤ M0) (hM1 : 0 ≤ M1)
      (h : A * (H * A - M0 - e) - M1 ≤ C) :
      A * (H * A - (M0 + M1) - e) - (M0 + M1) ≤ C := by
    linarith [mul_nonneg hA hM1]
  have hcase (n : Nat) : ∃ A : Real,
      1 - √√(1 - mu.real (P.setHitsInfinite (source n (x n) : Set V))) ≤ A + epsilon n ∧ A ≤ 1 ∧
      (A * (mu.real (P.setHitsInfinite (source n (xVertical n) : Set V)) * A -
          (mu.real (Mv0 n) + mu.real (Mv1 n)) - epsilon n) -
            (mu.real (Mv0 n) + mu.real (Mv1 n)) ≤ mu.real (Cv n) ∨
        A * (mu.real (P.setHitsInfinite (source n (xHorizontal n) : Set V)) * A -
          (mu.real (Mh0 n) + mu.real (Mh1 n)) - epsilon n) -
            (mu.real (Mh0 n) + mu.real (Mh1 n)) ≤ mu.real (Ch n)) :=
    (hbranch n).elim
      (fun h => ⟨_, h.1, measureReal_le_one, .inl <|
        hsum measureReal_nonneg measureReal_nonneg measureReal_nonneg h.2⟩)
      (fun h => ⟨_, h.1, measureReal_le_one, .inr <|
        hsum measureReal_nonneg measureReal_nonneg measureReal_nonneg h.2⟩)
  choose A hrootA hAupper hcross using hcase
  exact crossing_max_tendsto_one_of_approxPreferredSide_root_branches _ A _ _ _ _ epsilon _ _
    hroot hrootA hAupper (hhit xVertical) (hhit xHorizontal) (by simpa using hMv0.add hMv1)
    (by simpa using hMh0.add hMh1) hepsilon hcross
    (fun _ => measureReal_le_one) (fun _ => measureReal_le_one)

omit [Countable V] in
private lemma PeriodicGraph.exists_shifted_king_neighbor
    (P : PeriodicGraph V) (template : Finset V) (base : Site 2)
    {x y : Site 2} (hxy : KingAdj x y) :
    ∃ ij : Fin 3 × Fin 3, ∀ s t : Site 2,
      (template.image (P.shift (preferenceKingOffset ij + t))).image (P.shift (base + x + s)) =
        (template.image (P.shift (base + y))).image (P.shift (s + t)) := by
  obtain ⟨ij, rfl⟩ := exists_preferenceKingOffset_of_kingAdj hxy
  refine ⟨ij, fun s t => ?_⟩
  apply Finset.coe_injective
  simp only [Finset.coe_image, P.shift_image_shift]
  rw [show preferenceKingOffset ij + t + (base + x + s) =
    base + (x + preferenceKingOffset ij) + (s + t) by abel]

/-- Under FKG, translation invariance and a.s. existence and uniqueness of the infinite cluster, a
uniform radius makes the larger of the padded vertical and horizontal crossing probabilities tend to
one, for all preference grids of translated templates with approximate boundary preferences. See
also `PeriodicPlaneEmbedding.exists_uniformTemplate_outwardMixedPreference_crossing_max_tendsto_one`
(stronger: two rectangles, branch selection). -/
lemma PeriodicPlaneEmbedding.exists_uniformTemplate_outwardPreference_crossing_max_tendsto_one
    (E : PeriodicPlaneEmbedding P)
    (mu : Measure (ConfigSpace (Sym2 V))) [IsProbabilityMeasure mu]
    (hFKG : Universality.PositivelyAssociated mu) (hTI : P.IsTranslationInvariant mu)
    (hunique : mu {omega | P.HasUniqueInfiniteCluster omega} = 1)
    (template : Nat → Finset V)
    (htemplateHit : Tendsto (fun n =>
      mu.real (P.setHitsInfinite (template n : Set V))) atTop (nhds 1))
    (pad : Nat → Int) (hpad : ∀ n, 0 ≤ pad n) :
    ∃ radius : Nat → Nat, ∀
      (width height : Nat → Nat)
      (_hwidth : ∀ n, 0 < width n) (_hheight : ∀ n, 0 < height n)
      (base : Nat → Site 2) (a b c d epsilon : Nat → Real)
      (bottom top left right : (n : Nat) →
        PreferenceGridVertex (width n) (height n) → Real),
      Tendsto epsilon atTop (nhds 0) → (∀ n, 0 ≤ epsilon n) →
      (∀ n (v : PreferenceGridVertex (width n) (height n)),
        ((template n).image
          (P.shift (base n + preferenceGridSite v)) : Set V) ⊆
            E.rectVertices (a n) (b n) (c n) (d n)) →
      (∀ n (v : PreferenceGridVertex (width n) (height n)),
        (P.shift (base n + preferenceGridSite v +
            verticalShift (-(pad n))) ''
          (P.orbitBox (P.bufferedRadius (radius n)) : Set V)) ⊆
            E.rectVertices (a n) (b n)
              (c n - pad n) (d n - pad n)) →
      (∀ n (v : PreferenceGridVertex (width n) (height n)),
        (P.shift (base n + preferenceGridSite v +
            verticalShift (-(pad n))) ''
          (P.orbitBox (P.bufferedRadius (radius n)) : Set V)) ⊆
            E.rectVertices (a n) (b n)
              (c n - pad n) (d n + pad n)) →
      (∀ n (v : PreferenceGridVertex (width n) (height n)),
        (P.shift (base n + preferenceGridSite v +
            horizontalShift (-(pad n))) ''
          (P.orbitBox (P.bufferedRadius (radius n)) : Set V)) ⊆
            E.rectVertices (a n - pad n) (b n - pad n) (c n) (d n)) →
      (∀ n (v : PreferenceGridVertex (width n) (height n)),
        (P.shift (base n + preferenceGridSite v +
            horizontalShift (-(pad n))) ''
          (P.orbitBox (P.bufferedRadius (radius n)) : Set V)) ⊆
            E.rectVertices (a n - pad n) (b n + pad n) (c n) (d n)) →
      (∀ n v, bottom n v = mu.real
        (E.rectSideConnectionEvent (a n) (b n) (c n) (d n)
          ((template n).image
            (P.shift (base n + preferenceGridSite v)) : Set V)
          (E.rectBottomBoundaryVertices (a n) (b n) (c n) (d n)))) →
      (∀ n v, top n v = mu.real
        (E.rectSideConnectionEvent (a n) (b n) (c n) (d n)
          ((template n).image
            (P.shift (base n + preferenceGridSite v)) : Set V)
          (E.rectTopBoundaryVertices (a n) (b n) (c n) (d n)))) →
      (∀ n v, left n v = mu.real
        (E.rectSideConnectionEvent (a n) (b n) (c n) (d n)
          ((template n).image
            (P.shift (base n + preferenceGridSite v)) : Set V)
          (E.rectLeftBoundaryVertices (a n) (b n) (c n) (d n)))) →
      (∀ n v, right n v = mu.real
        (E.rectSideConnectionEvent (a n) (b n) (c n) (d n)
          ((template n).image
            (P.shift (base n + preferenceGridSite v)) : Set V)
          (E.rectRightBoundaryVertices (a n) (b n) (c n) (d n)))) →
      (∀ n i, top n (i, 0) ≤ bottom n (i, 0) + epsilon n) →
      (∀ n i, bottom n (i, Fin.last (height n)) ≤
        top n (i, Fin.last (height n)) + epsilon n) →
      (∀ n j, right n (0, j) ≤ left n (0, j) + epsilon n) →
      (∀ n j, left n (Fin.last (width n), j) ≤
        right n (Fin.last (width n), j) + epsilon n) →
      Tendsto (fun n => max
        (mu.real (E.verticalCrossingEvent (a n) (b n)
          (c n - pad n) (d n + pad n)))
        (mu.real (E.horizontalCrossingEvent
          (a n - pad n) (b n + pad n) (c n) (d n))))
        atTop (nhds 1) := by
  classical
  let neighbor : Nat → (Fin 3 × (Fin 3 × Fin 3)) → Finset V := fun n q =>
    (template n).image (P.shift (preferenceKingOffset q.2 +
      if q.1.val = 0 then 0 else if q.1.val = 1 then
        verticalShift (2 * pad n) else horizontalShift (2 * pad n)))
  obtain ⟨radius, _hradius, hmerge⟩ :=
    E.exists_uniform_translatedTemplate_mergeError_tendsto_zero
      mu hTI hunique template neighbor
  refine ⟨radius, ?_⟩
  intro width height hwidth hheight base a b c d epsilon
    bottom top left right hepsilon hepsilon0 hsource
    hconnectorV0 hconnectorV1 hconnectorH0 hconnectorH1
    hbottomScore htopScore hleftScore hrightScore
    hbottom htop hleft hright
  have hwitness (n : Nat) :=
    E.exists_outward_approxPreferredSide_crossing_branch
      mu hFKG hTI (a n) (b n) (c n) (d n) (pad n) (hpad n)
      (hwidth n) (hheight n) (epsilon n) (hepsilon0 n)
      (fun v => (template n).image
        (P.shift (base n + preferenceGridSite v)))
      (bottom n) (top n) (left n) (right n)
      (hsource n) (hbottomScore n) (htopScore n)
      (hleftScore n) (hrightScore n)
      (hbottom n) (htop n) (hleft n) (hright n)
  choose x xVertical xHorizontal hxVadj hxHadj hbranch using hwitness
  choose ijV hijV using fun n =>
    P.exists_shifted_king_neighbor (template n) (base n) (hxVadj n)
  choose ijH hijH using fun n =>
    P.exists_shifted_king_neighbor (template n) (base n) (hxHadj n)
  have hV (n : Nat) : verticalShift (-(pad n)) + verticalShift (2 * pad n) =
      verticalShift (pad n) := by
    rw [← verticalShift_add, show -(pad n) + 2 * pad n = pad n by ring]
  have hH (n : Nat) : horizontalShift (-(pad n)) + horizontalShift (2 * pad n) =
      horizontalShift (pad n) := by
    ext i
    fin_cases i <;> simp; ring
  have hsource' (n : Nat) (s : Site 2) :
      (template n).image (P.shift (base n + preferenceGridSite (x n) + s)) =
        ((template n).image (P.shift (base n + preferenceGridSite (x n)))).image (P.shift s) := by
    apply Finset.coe_injective
    simp only [Finset.coe_image, P.shift_image_shift]
  have hijV0 (n : Nat) (s : Site 2) := hijV n s 0
  have hijH0 (n : Nat) (s : Site 2) := hijH n s 0
  simp only [add_zero] at hijV0 hijH0
  refine E.crossing_max_tendsto_one_of_preferenceGrid_branches mu hTI
    template htemplateHit base a b c d epsilon hepsilon _ (fun _ _ => rfl)
    bottom left hbottomScore hleftScore x xVertical xHorizontal _ _ _ _
    (fun n => E.verticalCrossingEvent (a n) (b n) (c n - pad n) (d n + pad n))
    (fun n => E.horizontalCrossingEvent (a n - pad n) (b n + pad n) (c n) (d n))
    ?_ ?_ ?_ ?_ hbranch
  · simpa [neighbor, hijV0, hsource'] using hmerge _ (fun n => ((0 : Fin 3), ijV n))
      a b (fun n => c n - pad n) (fun n => d n - pad n) (fun n => hconnectorV0 n (x n))
  · simpa [neighbor, hijV, hsource', hV] using hmerge _ (fun n => ((1 : Fin 3), ijV n))
      a b (fun n => c n - pad n) (fun n => d n + pad n) (fun n => hconnectorV1 n (x n))
  · simpa [neighbor, hijH0, hsource'] using hmerge _ (fun n => ((0 : Fin 3), ijH n))
      (fun n => a n - pad n) (fun n => b n - pad n) c d (fun n => hconnectorH0 n (x n))
  · simpa [neighbor, hijH, hsource', hH] using hmerge _ (fun n => ((2 : Fin 3), ijH n))
      (fun n => a n - pad n) (fun n => b n + pad n) c d (fun n => hconnectorH1 n (x n))

private lemma measureReal_le_add_one_sub_of_le {Ω : Type*} [m : MeasurableSpace Ω]
    {mu : Measure Ω} [hmu : IsZeroOrProbabilityMeasure mu] {S T : Set Ω} {p : Real}
    (hp : p ≤ mu.real T) : mu.real S ≤ mu.real T + (1 - p) :=
  measureReal_le_one.trans (by linarith only [hp])

/-- Variant of `exists_uniformTemplate_outwardPreference_crossing_max_tendsto_one` with boundary
side-connection scores bounded below by `p n → 1` instead of preference inequalities. Assumes
positive association (FKG), translation invariance and almost surely exactly one infinite cluster
for `mu`. -/
lemma PeriodicPlaneEmbedding.exists_uniformTemplate_outwardBoundaryScores_crossing_max_tendsto_one
    (E : PeriodicPlaneEmbedding P)
    (mu : Measure (ConfigSpace (Sym2 V))) [IsProbabilityMeasure mu]
    (hFKG : Universality.PositivelyAssociated mu) (hTI : P.IsTranslationInvariant mu)
    (hunique : mu {omega | P.HasUniqueInfiniteCluster omega} = 1)
    (template : Nat → Finset V)
    (htemplateHit : Tendsto (fun n ↦
      mu.real (P.setHitsInfinite (template n : Set V))) atTop (nhds 1))
    (pad : Nat → Int) (hpad : ∀ n, 0 ≤ pad n) :
    ∃ radius : Nat → Nat, ∀
      (width height : Nat → Nat)
      (_hwidth : ∀ n, 0 < width n) (_hheight : ∀ n, 0 < height n)
      (base : Nat → Site 2) (a b c d p : Nat → Real),
      Tendsto p atTop (nhds 1) → (∀ n, p n ≤ 1) →
      (∀ n (v : PreferenceGridVertex (width n) (height n)),
        ((template n).image
          (P.shift (base n + preferenceGridSite v)) : Set V) ⊆
            E.rectVertices (a n) (b n) (c n) (d n)) →
      (∀ n (v : PreferenceGridVertex (width n) (height n)),
        (P.shift (base n + preferenceGridSite v +
            verticalShift (-(pad n))) ''
          (P.orbitBox (P.bufferedRadius (radius n)) : Set V)) ⊆
            E.rectVertices (a n) (b n)
              (c n - pad n) (d n - pad n)) →
      (∀ n (v : PreferenceGridVertex (width n) (height n)),
        (P.shift (base n + preferenceGridSite v +
            verticalShift (-(pad n))) ''
          (P.orbitBox (P.bufferedRadius (radius n)) : Set V)) ⊆
            E.rectVertices (a n) (b n)
              (c n - pad n) (d n + pad n)) →
      (∀ n (v : PreferenceGridVertex (width n) (height n)),
        (P.shift (base n + preferenceGridSite v +
            horizontalShift (-(pad n))) ''
          (P.orbitBox (P.bufferedRadius (radius n)) : Set V)) ⊆
            E.rectVertices (a n - pad n) (b n - pad n) (c n) (d n)) →
      (∀ n (v : PreferenceGridVertex (width n) (height n)),
        (P.shift (base n + preferenceGridSite v +
            horizontalShift (-(pad n))) ''
          (P.orbitBox (P.bufferedRadius (radius n)) : Set V)) ⊆
            E.rectVertices (a n - pad n) (b n + pad n) (c n) (d n)) →
      (∀ n (i : Fin (width n + 1)), p n ≤ mu.real
        (E.rectSideConnectionEvent (a n) (b n) (c n) (d n)
          ((template n).image (P.shift (base n + preferenceGridSite
            (i, (0 : Fin (height n + 1))))) : Set V)
          (E.rectBottomBoundaryVertices (a n) (b n) (c n) (d n)))) →
      (∀ n (i : Fin (width n + 1)), p n ≤ mu.real
        (E.rectSideConnectionEvent (a n) (b n) (c n) (d n)
          ((template n).image (P.shift (base n + preferenceGridSite
            (i, Fin.last (height n)))) : Set V)
          (E.rectTopBoundaryVertices (a n) (b n) (c n) (d n)))) →
      (∀ n (j : Fin (height n + 1)), p n ≤ mu.real
        (E.rectSideConnectionEvent (a n) (b n) (c n) (d n)
          ((template n).image (P.shift (base n + preferenceGridSite
            ((0 : Fin (width n + 1)), j))) : Set V)
          (E.rectLeftBoundaryVertices (a n) (b n) (c n) (d n)))) →
      (∀ n (j : Fin (height n + 1)), p n ≤ mu.real
        (E.rectSideConnectionEvent (a n) (b n) (c n) (d n)
          ((template n).image (P.shift (base n + preferenceGridSite
            (Fin.last (width n), j))) : Set V)
          (E.rectRightBoundaryVertices (a n) (b n) (c n) (d n)))) →
      Tendsto (fun n ↦ max
        (mu.real (E.verticalCrossingEvent (a n) (b n)
          (c n - pad n) (d n + pad n)))
        (mu.real (E.horizontalCrossingEvent
          (a n - pad n) (b n + pad n) (c n) (d n))))
        atTop (nhds 1) := by
  obtain ⟨radius, hcross⟩ :=
    E.exists_uniformTemplate_outwardPreference_crossing_max_tendsto_one
      mu hFKG hTI hunique template htemplateHit pad hpad
  refine ⟨radius, ?_⟩
  intro width height hwidth hheight base a b c d p
    hplim hp hsource hconnectorV0 hconnectorV1 hconnectorH0 hconnectorH1
    hbottom htop hleft hright
  refine hcross width height hwidth hheight base a b c d (fun n => 1 - p n)
    _ _ _ _ ?_ (fun n => sub_nonneg.mpr (hp n)) hsource
    hconnectorV0 hconnectorV1 hconnectorH0 hconnectorH1
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun n i => measureReal_le_add_one_sub_of_le (hbottom n i))
    (fun n i => measureReal_le_add_one_sub_of_le (htop n i))
    (fun n j => measureReal_le_add_one_sub_of_le (hleft n j))
    (fun n j => measureReal_le_add_one_sub_of_le (hright n j))
  simpa using (tendsto_const_nhds (x := (1 : Real))).sub hplim

/-! ## E. Adjacent-height crossing limits -/

/-- On a preference grid with approximate boundary preferences, some site and king neighbours
satisfy the fourth-root bound and either the adjacent-height vertical transfer bound or the
horizontal transfer bound. See also
`PeriodicPlaneEmbedding.exists_mixedAdjacentHeight_approxPreferredSide_crossing_branch` (stronger:
two rectangles). Assumes positive association (FKG) and translation invariance for `mu`. -/
lemma PeriodicPlaneEmbedding.exists_adjacentHeight_approxPreferredSide_crossing_branch
    (E : PeriodicPlaneEmbedding P)
    (mu : Measure (ConfigSpace (Sym2 V))) [IsProbabilityMeasure mu]
    (hFKG : Universality.PositivelyAssociated mu) (hTI : P.IsTranslationInvariant mu)
    (a b c d : Real) (t : Int) (ht : 0 ≤ t) {width height : Nat}
    (hwidth : 0 < width) (hheight : 0 < height)
    (epsilon : Real) (hepsilon : 0 ≤ epsilon)
    (source : PreferenceGridVertex width height → Finset V)
    (bottom top left right : PreferenceGridVertex width height → Real)
    (hsource : ∀ x, (source x : Set V) ⊆ E.rectVertices a b c d)
    (hbottomScore : ∀ x, bottom x = mu.real
      (E.rectSideConnectionEvent a b c d (source x : Set V)
        (E.rectBottomBoundaryVertices a b c d)))
    (htopScore : ∀ x, top x = mu.real
      (E.rectSideConnectionEvent a b c d (source x : Set V)
        (E.rectTopBoundaryVertices a b c d)))
    (hleftScore : ∀ x, left x = mu.real
      (E.rectSideConnectionEvent a b c d (source x : Set V)
        (E.rectLeftBoundaryVertices a b c d)))
    (hrightScore : ∀ x, right x = mu.real
      (E.rectSideConnectionEvent a b c d (source x : Set V)
        (E.rectRightBoundaryVertices a b c d)))
    (hbottom : ∀ i : Fin (width + 1),
      top (i, 0) ≤ bottom (i, 0) + epsilon)
    (htop : ∀ i : Fin (width + 1),
      bottom (i, Fin.last height) ≤ top (i, Fin.last height) + epsilon)
    (hleft : ∀ j : Fin (height + 1),
      right (0, j) ≤ left (0, j) + epsilon)
    (hright : ∀ j : Fin (height + 1),
      left (Fin.last width, j) ≤ right (Fin.last width, j) + epsilon) :
    ∃ x xVertical xHorizontal : PreferenceGridVertex width height,
      KingAdj (preferenceGridSite x) (preferenceGridSite xVertical) ∧
      KingAdj (preferenceGridSite x) (preferenceGridSite xHorizontal) ∧
      ((1 - Real.sqrt (Real.sqrt
            (1 - mu.real (P.setHitsInfinite (source x : Set V)))) ≤
          bottom x + epsilon ∧
        let U := (source xVertical).image (P.shift (verticalShift t))
        let Mtransfer := mu.real
          (E.rectanglePairMergeErrorUnion a b c d
            (source x) (source xVertical))
        let Mjoin := mu.real
          (E.rectanglePairMergeErrorUnion a b c (d + t) (source x) U)
        bottom x *
            (mu.real (P.setHitsInfinite (source xVertical : Set V)) *
              bottom x - Mtransfer - epsilon) - Mjoin ≤
          mu.real (E.verticalCrossingEvent a b c (d + t))) ∨
       (1 - Real.sqrt (Real.sqrt
            (1 - mu.real (P.setHitsInfinite (source x : Set V)))) ≤
          left x + epsilon ∧
        left x *
            (mu.real (P.setHitsInfinite (source xHorizontal : Set V)) *
              left x -
              mu.real (E.rectanglePairMergeErrorUnion a b c d
                (source x) (source xHorizontal)) - epsilon) -
            mu.real (E.rectanglePairMergeErrorUnion a b c d
              (source x) (source xHorizontal)) ≤
          mu.real (E.horizontalCrossingEvent a b c d))) := by
  obtain ⟨x, xVertical, xHorizontal, hxBottom, hxLeft,
      hxVertical, hxVerticalOpposite, hxHorizontal, hxHorizontalOpposite⟩ :=
    exists_common_weak_approximate_preference_grid_witness
      hwidth hheight epsilon hepsilon bottom top left right
      hbottom htop hleft hright
  simp only [hbottomScore, htopScore, hleftScore, hrightScore]
    at hxBottom hxLeft hxVerticalOpposite hxHorizontalOpposite ⊢
  have hpref := E.preference_max_bottom_left_add_epsilon_ge_fourthRoot
    mu hFKG a b c d (source x : Set V) epsilon hepsilon (hsource x) hxBottom hxLeft
  rw [← max_add_add_right, le_max_iff] at hpref
  exact ⟨x, xVertical, xHorizontal, hxVertical, hxHorizontal, hpref.imp
    (⟨·, E.adjacentHeightVerticalCrossing_ge_approxPreferredSide_transfer
      mu hFKG hTI a b c d t ht _ _ epsilon hxVerticalOpposite⟩)
    (⟨·, E.horizontalCrossing_ge_approxPreferredSide_transfer
      mu hFKG a b c d _ _ epsilon hxHorizontalOpposite⟩)⟩

/-- Under FKG, translation invariance and a.s. existence and uniqueness of the infinite cluster, a
uniform radius makes
`max (horizontal crossing of [a, b] × [c, d]) (vertical crossing of [a, b] × [c, d + step])` tend to
one for preference grids of translated templates. -/
lemma
PeriodicPlaneEmbedding.exists_uniformTemplate_adjacentHeightPreference_crossing_max_tendsto_one
    (E : PeriodicPlaneEmbedding P)
    (mu : Measure (ConfigSpace (Sym2 V))) [IsProbabilityMeasure mu]
    (hFKG : Universality.PositivelyAssociated mu) (hTI : P.IsTranslationInvariant mu)
    (hunique : mu {omega | P.HasUniqueInfiniteCluster omega} = 1)
    (template : Nat → Finset V)
    (htemplateHit : Tendsto (fun n =>
      mu.real (P.setHitsInfinite (template n : Set V))) atTop (nhds 1))
    (step : Nat → Int) (hstep : ∀ n, 0 ≤ step n) :
    ∃ radius : Nat → Nat, ∀
      (width height : Nat → Nat)
      (_hwidth : ∀ n, 0 < width n) (_hheight : ∀ n, 0 < height n)
      (base : Nat → Site 2) (a b c d epsilon : Nat → Real)
      (bottom top left right : (n : Nat) →
        PreferenceGridVertex (width n) (height n) → Real),
      Tendsto epsilon atTop (nhds 0) → (∀ n, 0 ≤ epsilon n) →
      (∀ n (v : PreferenceGridVertex (width n) (height n)),
        ((template n).image
          (P.shift (base n + preferenceGridSite v)) : Set V) ⊆
            E.rectVertices (a n) (b n) (c n) (d n)) →
      (∀ n (v : PreferenceGridVertex (width n) (height n)),
        (P.shift (base n + preferenceGridSite v) ''
          (P.orbitBox (P.bufferedRadius (radius n)) : Set V)) ⊆
            E.rectVertices (a n) (b n) (c n) (d n)) →
      (∀ n v, bottom n v = mu.real
        (E.rectSideConnectionEvent (a n) (b n) (c n) (d n)
          ((template n).image
            (P.shift (base n + preferenceGridSite v)) : Set V)
          (E.rectBottomBoundaryVertices (a n) (b n) (c n) (d n)))) →
      (∀ n v, top n v = mu.real
        (E.rectSideConnectionEvent (a n) (b n) (c n) (d n)
          ((template n).image
            (P.shift (base n + preferenceGridSite v)) : Set V)
          (E.rectTopBoundaryVertices (a n) (b n) (c n) (d n)))) →
      (∀ n v, left n v = mu.real
        (E.rectSideConnectionEvent (a n) (b n) (c n) (d n)
          ((template n).image
            (P.shift (base n + preferenceGridSite v)) : Set V)
          (E.rectLeftBoundaryVertices (a n) (b n) (c n) (d n)))) →
      (∀ n v, right n v = mu.real
        (E.rectSideConnectionEvent (a n) (b n) (c n) (d n)
          ((template n).image
            (P.shift (base n + preferenceGridSite v)) : Set V)
          (E.rectRightBoundaryVertices (a n) (b n) (c n) (d n)))) →
      (∀ n i, top n (i, 0) ≤ bottom n (i, 0) + epsilon n) →
      (∀ n i, bottom n (i, Fin.last (height n)) ≤
        top n (i, Fin.last (height n)) + epsilon n) →
      (∀ n j, right n (0, j) ≤ left n (0, j) + epsilon n) →
      (∀ n j, left n (Fin.last (width n), j) ≤
        right n (Fin.last (width n), j) + epsilon n) →
      Tendsto (fun n => max
        (mu.real (E.horizontalCrossingEvent
          (a n) (b n) (c n) (d n)))
        (mu.real (E.verticalCrossingEvent
          (a n) (b n) (c n) (d n + step n)))) atTop (nhds 1) := by
  classical
  let neighbor : Nat → (Fin 2 × (Fin 3 × Fin 3)) → Finset V := fun n q =>
    (template n).image (P.shift (preferenceKingOffset q.2 +
      if q.1.val = 0 then 0 else verticalShift (step n)))
  obtain ⟨radius, _hradius, hmerge⟩ :=
    E.exists_uniform_translatedTemplate_mergeError_tendsto_zero
      mu hTI hunique template neighbor
  refine ⟨radius, ?_⟩
  intro width height hwidth hheight base a b c d epsilon
    bottom top left right hepsilon hepsilon0 hsource hconnector
    hbottomScore htopScore hleftScore hrightScore
    hbottom htop hleft hright
  have hwitness (n : Nat) :=
    E.exists_adjacentHeight_approxPreferredSide_crossing_branch
      mu hFKG hTI (a n) (b n) (c n) (d n) (step n) (hstep n)
      (hwidth n) (hheight n) (epsilon n) (hepsilon0 n)
      (fun v => (template n).image
        (P.shift (base n + preferenceGridSite v)))
      (bottom n) (top n) (left n) (right n)
      (hsource n) (hbottomScore n) (htopScore n)
      (hleftScore n) (hrightScore n)
      (hbottom n) (htop n) (hleft n) (hright n)
  choose x xVertical xHorizontal hxVadj hxHadj hbranch using hwitness
  choose ijV hijV using fun n =>
    P.exists_shifted_king_neighbor (template n) (base n) (hxVadj n)
  choose ijH hijH using fun n =>
    P.exists_shifted_king_neighbor (template n) (base n) (hxHadj n)
  have hijV0 (n : Nat) := hijV n 0
  have hijV00 (n : Nat) := hijV n 0 0
  have hijH0 (n : Nat) := hijH n 0 0
  have hzero (S : Finset V) : S.image (P.shift 0) = S := by simp [P.shift_zero]
  simp only [add_zero, zero_add, hzero] at hijV0 hijV00 hijH0
  have hMh : Tendsto (fun n => mu.real (E.rectanglePairMergeErrorUnion (a n) (b n) (c n) (d n)
      ((template n).image (P.shift (base n + preferenceGridSite (x n))))
      ((template n).image (P.shift (base n + preferenceGridSite (xHorizontal n))))))
      atTop (nhds 0) := by
    simpa only [neighbor, Fin.val_zero, ↓reduceIte, add_zero, hijH0] using
      hmerge _ (fun n => ((0 : Fin 2), ijH n)) a b c d fun n => hconnector n (x n)
  simp only [max_comm (mu.real (E.horizontalCrossingEvent _ _ _ _))]
  refine E.crossing_max_tendsto_one_of_preferenceGrid_branches mu hTI
    template htemplateHit base a b c d epsilon hepsilon _ (fun _ _ => rfl)
    bottom left hbottomScore hleftScore x xVertical xHorizontal _ _ _ _
    (fun n => E.verticalCrossingEvent (a n) (b n) (c n) (d n + step n))
    (fun n => E.horizontalCrossingEvent (a n) (b n) (c n) (d n)) ?_ ?_ hMh hMh hbranch
  · simpa only [neighbor, Fin.val_zero, ↓reduceIte, add_zero, hijV00] using
      hmerge _ (fun n => ((0 : Fin 2), ijV n)) a b c d fun n => hconnector n (x n)
  · simpa [neighbor, hijV0] using hmerge _ (fun n => ((1 : Fin 2), ijV n))
      a b c (fun n => d n + step n) fun n => (hconnector n (x n)).trans
        (E.rectVertices_mono le_rfl le_rfl le_rfl
          (le_add_of_nonneg_right (by exact_mod_cast hstep n)))

/-- Variant of `exists_uniformTemplate_adjacentHeightPreference_crossing_max_tendsto_one` with
boundary scores bounded below by `p n → 1`. Assumes positive association (FKG), translation
invariance and almost surely exactly one infinite cluster for `mu`. -/
lemma
PeriodicPlaneEmbedding.exists_uniformTemplate_adjacentHeightBoundaryScores_crossing_max_tendsto_one
    (E : PeriodicPlaneEmbedding P)
    (mu : Measure (ConfigSpace (Sym2 V))) [IsProbabilityMeasure mu]
    (hFKG : Universality.PositivelyAssociated mu) (hTI : P.IsTranslationInvariant mu)
    (hunique : mu {omega | P.HasUniqueInfiniteCluster omega} = 1)
    (template : Nat → Finset V)
    (htemplateHit : Tendsto (fun n =>
      mu.real (P.setHitsInfinite (template n : Set V))) atTop (nhds 1))
    (step : Nat → Int) (hstep : ∀ n, 0 ≤ step n) :
    ∃ radius : Nat → Nat, ∀
      (width height : Nat → Nat)
      (_hwidth : ∀ n, 0 < width n) (_hheight : ∀ n, 0 < height n)
      (base : Nat → Site 2) (a b c d p : Nat → Real),
      Tendsto p atTop (nhds 1) → (∀ n, p n ≤ 1) →
      (∀ n (v : PreferenceGridVertex (width n) (height n)),
        ((template n).image
          (P.shift (base n + preferenceGridSite v)) : Set V) ⊆
            E.rectVertices (a n) (b n) (c n) (d n)) →
      (∀ n (v : PreferenceGridVertex (width n) (height n)),
        (P.shift (base n + preferenceGridSite v) ''
          (P.orbitBox (P.bufferedRadius (radius n)) : Set V)) ⊆
            E.rectVertices (a n) (b n) (c n) (d n)) →
      (∀ n (i : Fin (width n + 1)), p n ≤ mu.real
        (E.rectSideConnectionEvent (a n) (b n) (c n) (d n)
          ((template n).image (P.shift (base n + preferenceGridSite
            (i, (0 : Fin (height n + 1))))) : Set V)
          (E.rectBottomBoundaryVertices (a n) (b n) (c n) (d n)))) →
      (∀ n (i : Fin (width n + 1)), p n ≤ mu.real
        (E.rectSideConnectionEvent (a n) (b n) (c n) (d n)
          ((template n).image (P.shift (base n + preferenceGridSite
            (i, Fin.last (height n)))) : Set V)
          (E.rectTopBoundaryVertices (a n) (b n) (c n) (d n)))) →
      (∀ n (j : Fin (height n + 1)), p n ≤ mu.real
        (E.rectSideConnectionEvent (a n) (b n) (c n) (d n)
          ((template n).image (P.shift (base n + preferenceGridSite
            ((0 : Fin (width n + 1)), j))) : Set V)
          (E.rectLeftBoundaryVertices (a n) (b n) (c n) (d n)))) →
      (∀ n (j : Fin (height n + 1)), p n ≤ mu.real
        (E.rectSideConnectionEvent (a n) (b n) (c n) (d n)
          ((template n).image (P.shift (base n + preferenceGridSite
            (Fin.last (width n), j))) : Set V)
          (E.rectRightBoundaryVertices (a n) (b n) (c n) (d n)))) →
      Tendsto (fun n => max
        (mu.real (E.horizontalCrossingEvent
          (a n) (b n) (c n) (d n)))
        (mu.real (E.verticalCrossingEvent
          (a n) (b n) (c n) (d n + step n)))) atTop (nhds 1) := by
  obtain ⟨radius, hcross⟩ :=
    E.exists_uniformTemplate_adjacentHeightPreference_crossing_max_tendsto_one
      mu hFKG hTI hunique template htemplateHit step hstep
  refine ⟨radius, ?_⟩
  intro width height hwidth hheight base a b c d p
    hplim hp hsource hconnector hbottom htop hleft hright
  refine hcross width height hwidth hheight base a b c d (fun n => 1 - p n)
    _ _ _ _ ?_ (fun n => sub_nonneg.mpr (hp n)) hsource hconnector
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun n i => measureReal_le_add_one_sub_of_le (hbottom n i))
    (fun n i => measureReal_le_add_one_sub_of_le (htop n i))
    (fun n j => measureReal_le_add_one_sub_of_le (hleft n j))
    (fun n j => measureReal_le_add_one_sub_of_le (hright n j))
  simpa using (tendsto_const_nhds (x := (1 : Real))).sub hplim

/-! ## F. The macro-array contradiction -/

/-- For the macro array of rectangles, a primal vertical start crossing and horizontal end crossing
tending to one, adjacent-height primal limits along the array and dual crossing limits on every
rectangle are incompatible. -/
lemma PeriodicPlanarDualPair.macroArray_contradiction_of_crossing_limits
    (D : PeriodicPlanarDualPair P Pdual)
    (mu : Measure (ConfigSpace (Sym2 V))) [IsProbabilityMeasure mu]
    (B T : Nat) (hBpos : 0 < B) (hT : 8 * B < T)
    (hBp : ∀ {x y : V} (hxy : P.graph.Adj x y) (t) (i : Fin 2),
      |D.primalEmbedding.coordinates
        (D.primalEmbedding.edgeArc hxy t -
          D.primalEmbedding.vertex x) i| ≤ (B : Real))
    (hBd : ∀ {x y : W} (hxy : Pdual.graph.Adj x y) (t) (i : Fin 2),
      |D.dualEmbedding.coordinates
        (D.dualEmbedding.edgeArc hxy t -
          D.dualEmbedding.vertex x) i| ≤ (B : Real))
    (a0 b0 c0 d0 : Nat → Real) (K : Nat → Nat)
    (hspanX0 : ∀ n, a0 n + 5 * B < b0 n - 5 * B)
    (hspanY0 : ∀ n, c0 n + 5 * B < d0 n - 5 * B)
    (hverticalStart : Tendsto (fun n => mu.real
      (D.primalEmbedding.verticalCrossingEvent
        (a0 n + 4 * B) (b0 n - 4 * B) (c0 n) (d0 n)))
      atTop (nhds 1))
    (hhorizontalEnd :
      let q := sheffieldMacroArrayCoordinates B T a0 b0 c0 d0
      Tendsto (fun n => mu.real
        (D.primalEmbedding.horizontalCrossingEvent
          (q n (K n + 1)).1 (q n (K n + 1)).2.1
          ((q n (K n + 1)).2.2.1 + 4 * B)
          ((q n (K n + 1)).2.2.2 - 4 * B))) atTop (nhds 1))
    (hprimalAdjacent :
      let q := sheffieldMacroArrayCoordinates B T a0 b0 c0 d0
      ∀ k : Nat → Nat, (∀ n, k n < K n + 1) →
        Tendsto (fun n => max
          (mu.real (D.primalEmbedding.horizontalCrossingEvent
            (q n (k n)).1 (q n (k n)).2.1
            ((q n (k n)).2.2.1 + 4 * B)
            ((q n (k n)).2.2.2 - 4 * B)))
          (mu.real (D.primalEmbedding.verticalCrossingEvent
            (q n (k n)).1 (q n (k n)).2.1
            ((q n (k n)).2.2.1 + 4 * B)
            ((q n (k n)).2.2.2 - 4 * B + (T + 4 * B : Nat)))))
          atTop (nhds 1))
    (hdual :
      let q := sheffieldMacroArrayCoordinates B T a0 b0 c0 d0
      ∀ k : Nat → Nat, Tendsto (fun n => max
        (mu.real ((dualConfigEquiv D.edgeDual) ⁻¹'
          D.dualEmbedding.verticalCrossingEvent
            ((q n (k n)).1 + 4 * B) ((q n (k n)).2.1 - 4 * B)
            ((q n (k n)).2.2.1) ((q n (k n)).2.2.2)))
        (mu.real ((dualConfigEquiv D.edgeDual) ⁻¹'
          D.dualEmbedding.horizontalCrossingEvent
            ((q n (k n)).1) ((q n (k n)).2.1)
            ((q n (k n)).2.2.1 + 4 * B)
            ((q n (k n)).2.2.2 - 4 * B)))) atTop (nhds 1)) : False := by
  let q := sheffieldMacroArrayCoordinates B T a0 b0 c0 d0
  have hspans := sheffieldMacroArrayCoordinates_spans B T hT
    a0 b0 c0 d0 hspanX0 hspanY0
  refine D.adjacent_rectangles_contradiction_of_max_limits mu
    (B := (B : Real)) (by exact_mod_cast hBpos) hBp hBd (fun n k => (q n k).1)
    (fun n k => (q n k).2.1) (fun n k => (q n k).2.2.1) (fun n k => (q n k).2.2.2) K
    hspans.1 hspans.2 ?_ hhorizontalEnd
    (fun k hk => (hprimalAdjacent k hk).congr fun n => ?_) hdual
  · simpa only [q, sheffieldMacroArrayCoordinates,
      Nat.cast_zero, mul_zero, sub_zero, add_zero] using hverticalStart
  · congr 3 <;> simp only [q, sheffieldMacroArrayCoordinates] <;> push_cast <;> ring

end StatMech.FK.PeriodicPlanar
