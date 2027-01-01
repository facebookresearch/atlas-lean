/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.StatisticalMechanics.RandomCluster.PeriodicPlanar.Sheffield.BoundaryEnlargement
public import PhyslibExt.StatisticalMechanics.RandomCluster.PeriodicPlanar.Sheffield.RectangleTranslation

/-!
# Four boundary placements in one common square

One sequence of squares `[-M, M]²` in which, near each of the four sides, a translated box is
connected to that side with probability tending to one.

## i. Overview

`Sheffield.BoundaryEnlargement` gives, separately for each side, a base point and a radius such
that the buffered translated box lies in any rectangle having that side fixed and far enough
from the other three, and is connected to the chosen side with probability tending to `1`. Here
the four radii are combined into their maximum `M N`, and each placement is translated by
`±M N` along the axis normal to its side (`commonRectLeftShift` and its three siblings) so that
the four placements sit in the common square `[-M N, M N]²`. Translation invariance of `mu`
transports the side-connection probabilities.

Headline fidelity. `exists_commonSquare_fourBoundaryPlacements` is proved conditionally on
`PositivelyAssociated mu`, `P.IsTranslationInvariant mu` and almost sure uniqueness of the infinite
cluster; these are satisfiable, so the result is not vacuous.

## ii. Key results

- `commonRectLeftShift`, `commonRectRightShift`, `commonRectBottomShift`, `commonRectTopShift` :
  translation by `∓M N` along the horizontal or vertical axis.
- `PeriodicPlaneEmbedding.exists_commonSquare_fourBoundaryPlacements` : the four placements in a
  common square.

## iii. Table of contents

- A. Axis translations by the square size
- B. Four placements in a common square

## iv. References

- S. Sheffield, *Random Surfaces*, Astérisque 304 (2005), Ch. 9.
-/

@[expose] public section

open Filter MeasureTheory Set Topology

namespace StatMech.FK.PeriodicPlanar

open StatMech.Lattice

variable {V : Type*} [DecidableEq V] [Countable V]
  {P : PeriodicGraph V}

/-! ## A. Axis translations by the square size -/

/-- Translation by `-M N` along the horizontal axis, moving a placement next to the left side of
`[-M N, M N]²`. Definitionally `horizontalShift (-(M N : Int))` (`Sheffield.CommonArray`). -/
def commonRectLeftShift (M : Nat → Nat) (N : Nat) : Site 2 :=
  fun i => if i = 0 then -(M N : Int) else 0

/-- Translation by `M N` along the horizontal axis, moving a placement next to the right side of
`[-M N, M N]²`. Definitionally `horizontalShift (M N : Int)` (`Sheffield.CommonArray`). -/
def commonRectRightShift (M : Nat → Nat) (N : Nat) : Site 2 :=
  fun i => if i = 0 then (M N : Int) else 0

/-- Translation by `-M N` along the vertical axis, moving a placement next to the bottom side of
`[-M N, M N]²`. Definitionally `verticalShift (-(M N : Int))` (`Sheffield.HalfPlaneTranslation`). -/
def commonRectBottomShift (M : Nat → Nat) (N : Nat) : Site 2 :=
  fun i => if i = 1 then -(M N : Int) else 0

/-- Translation by `M N` along the vertical axis, moving a placement next to the top side of
`[-M N, M N]²`. Definitionally `verticalShift (M N : Int)` (`Sheffield.HalfPlaneTranslation`). -/
def commonRectTopShift (M : Nat → Nat) (N : Nat) : Site 2 :=
  fun i => if i = 1 then (M N : Int) else 0

/-! ## B. Four placements in a common square -/

/-- Four boundary placements in a common square: for an FKG, translation invariant probability
measure with an almost surely unique infinite cluster, there are square sizes `M N` and four base
points such that each buffered box, translated next to its side, lies in `[-M N, M N]²` and is
connected inside the square to that side with probability tending to `1`. -/
lemma PeriodicPlaneEmbedding.exists_commonSquare_fourBoundaryPlacements
    (E : PeriodicPlaneEmbedding P)
    (mu : Measure (ConfigSpace (Sym2 V))) [IsProbabilityMeasure mu]
    (hFKG : Universality.PositivelyAssociated mu) (hTI : P.IsTranslationInvariant mu)
    (hunique : mu {omega | P.HasUniqueInfiniteCluster omega} = 1)
    (buffer : Nat → Nat) (hbuffer : ∀ N, N ≤ buffer N) :
    ∃ (M : Nat → Nat)
      (baseL baseR baseB baseT : Nat → Site 2),
      (∀ N, P.shift (commonRectLeftShift M N) ''
          (P.shift (baseL N) '' (P.orbitBox (buffer N) : Set V)) ⊆
        E.rectVertices (-(M N : Real)) (M N : Real)
          (-(M N : Real)) (M N : Real)) ∧
      (∀ N, P.shift (commonRectRightShift M N) ''
          (P.shift (baseR N) '' (P.orbitBox (buffer N) : Set V)) ⊆
        E.rectVertices (-(M N : Real)) (M N : Real)
          (-(M N : Real)) (M N : Real)) ∧
      (∀ N, P.shift (commonRectBottomShift M N) ''
          (P.shift (baseB N) '' (P.orbitBox (buffer N) : Set V)) ⊆
        E.rectVertices (-(M N : Real)) (M N : Real)
          (-(M N : Real)) (M N : Real)) ∧
      (∀ N, P.shift (commonRectTopShift M N) ''
          (P.shift (baseT N) '' (P.orbitBox (buffer N) : Set V)) ⊆
        E.rectVertices (-(M N : Real)) (M N : Real)
          (-(M N : Real)) (M N : Real)) ∧
      Tendsto (fun N => mu.real
        (E.rectSideConnectionEvent (-(M N : Real)) (M N : Real)
          (-(M N : Real)) (M N : Real)
          (P.shift (commonRectLeftShift M N) ''
            (P.shift (baseL N) '' (P.orbitBox N : Set V)))
          (E.rectLeftBoundaryVertices (-(M N : Real)) (M N : Real)
            (-(M N : Real)) (M N : Real)))) atTop (nhds 1) ∧
      Tendsto (fun N => mu.real
        (E.rectSideConnectionEvent (-(M N : Real)) (M N : Real)
          (-(M N : Real)) (M N : Real)
          (P.shift (commonRectRightShift M N) ''
            (P.shift (baseR N) '' (P.orbitBox N : Set V)))
          (E.rectRightBoundaryVertices (-(M N : Real)) (M N : Real)
            (-(M N : Real)) (M N : Real)))) atTop (nhds 1) ∧
      Tendsto (fun N => mu.real
        (E.rectSideConnectionEvent (-(M N : Real)) (M N : Real)
          (-(M N : Real)) (M N : Real)
          (P.shift (commonRectBottomShift M N) ''
            (P.shift (baseB N) '' (P.orbitBox N : Set V)))
          (E.rectBottomBoundaryVertices (-(M N : Real)) (M N : Real)
            (-(M N : Real)) (M N : Real)))) atTop (nhds 1) ∧
      Tendsto (fun N => mu.real
        (E.rectSideConnectionEvent (-(M N : Real)) (M N : Real)
          (-(M N : Real)) (M N : Real)
          (P.shift (commonRectTopShift M N) ''
            (P.shift (baseT N) '' (P.orbitBox N : Set V)))
          (E.rectTopBoundaryVertices (-(M N : Real)) (M N : Real)
            (-(M N : Real)) (M N : Real)))) atTop (nhds 1) := by
  obtain ⟨baseL, radiusL, hleft⟩ :=
    E.exists_buffered_leftBoundaryPlacement_enlargeable
      mu hFKG hTI hunique buffer hbuffer 0
  obtain ⟨baseR, radiusR, hright⟩ :=
    E.exists_buffered_rightBoundaryPlacement_enlargeable
      mu hFKG hTI hunique buffer hbuffer 0
  obtain ⟨baseB, radiusB, hbottom⟩ :=
    E.exists_buffered_bottomBoundaryPlacement_enlargeable
      mu hFKG hTI hunique buffer hbuffer 0
  obtain ⟨baseT, radiusT, htop⟩ :=
    E.exists_buffered_topBoundaryPlacement_enlargeable
      mu hFKG hTI hunique buffer hbuffer 0
  let M : Nat → Nat := fun N =>
    max (max (radiusL N) (radiusR N)) (max (radiusB N) (radiusT N))
  have hL (N : Nat) : (radiusL N : Real) ≤ M N := by simp [M]
  have hR (N : Nat) : (radiusR N : Real) ≤ M N := by simp [M]
  have hB (N : Nat) : (radiusB N : Real) ≤ M N := by simp [M]
  have hT (N : Nat) : (radiusT N : Real) ≤ M N := by simp [M]
  have hdouble {N : Nat} {r : Real} (h : r ≤ M N) : 0 + r ≤ 2 * (M N : Real) := by
    rw [zero_add]
    exact h.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) one_le_two)
  have leftData := hleft
    (fun N => 2 * (M N : Real))
    (fun N => -(M N : Real)) (fun N => (M N : Real))
    (fun N => hdouble (hL N)) (fun N => neg_le_neg (hL N)) hL
  have rightData := hright
    (fun N => -(2 * (M N : Real)))
    (fun N => -(M N : Real)) (fun N => (M N : Real))
    (fun N => neg_le_neg (hdouble (hR N))) (fun N => neg_le_neg (hR N)) hR
  have bottomData := hbottom
    (fun N => -(M N : Real)) (fun N => (M N : Real))
    (fun N => 2 * (M N : Real))
    (fun N => neg_le_neg (hB N)) hB (fun N => hdouble (hB N))
  have topData := htop
    (fun N => -(M N : Real)) (fun N => (M N : Real))
    (fun N => -(2 * (M N : Real)))
    (fun N => neg_le_neg (hT N)) hT (fun N => neg_le_neg (hdouble (hT N)))
  refine ⟨M, baseL, baseR, baseB, baseT, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro N
    refine (Set.image_mono (leftData.1 N)).trans ?_
    simp [E.shift_image_rectVertices, commonRectLeftShift, two_mul]
  · intro N
    refine (Set.image_mono (rightData.1 N)).trans ?_
    simp [E.shift_image_rectVertices, commonRectRightShift, two_mul]
  · intro N
    refine (Set.image_mono (bottomData.1 N)).trans ?_
    simp [E.shift_image_rectVertices, commonRectBottomShift, two_mul]
  · intro N
    refine (Set.image_mono (topData.1 N)).trans ?_
    simp [E.shift_image_rectVertices, commonRectTopShift, two_mul]
  · refine Tendsto.congr (fun N => ?_) leftData.2
    simpa [commonRectLeftShift, two_mul] using
      (E.rectLeftConnection_translate_measureReal_eq mu hTI (commonRectLeftShift M N)
        0 (2 * M N) (-(M N : Real)) (M N)
        (P.shift (baseL N) '' (P.orbitBox N : Set V))).symm
  · refine Tendsto.congr (fun N => ?_) rightData.2
    simpa [commonRectRightShift, two_mul] using
      (E.rectRightConnection_translate_measureReal_eq mu hTI (commonRectRightShift M N)
        (-(2 * (M N : Real))) 0 (-(M N : Real)) (M N)
        (P.shift (baseR N) '' (P.orbitBox N : Set V))).symm
  · refine Tendsto.congr (fun N => ?_) bottomData.2
    simpa [commonRectBottomShift, two_mul] using
      (E.rectBottomConnection_translate_measureReal_eq mu hTI (commonRectBottomShift M N)
        (-(M N : Real)) (M N) 0 (2 * M N)
        (P.shift (baseB N) '' (P.orbitBox N : Set V))).symm
  · refine Tendsto.congr (fun N => ?_) topData.2
    simpa [commonRectTopShift, two_mul] using
      (E.rectTopConnection_translate_measureReal_eq mu hTI (commonRectTopShift M N)
        (-(M N : Real)) (M N) (-(2 * (M N : Real))) 0
        (P.shift (baseT N) '' (P.orbitBox N : Set V))).symm

end StatMech.FK.PeriodicPlanar
