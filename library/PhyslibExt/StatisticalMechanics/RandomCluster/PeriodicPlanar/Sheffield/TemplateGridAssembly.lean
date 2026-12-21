/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.StatisticalMechanics.RandomCluster.PeriodicPlanar.Sheffield.ApproximatePreference
public import PhyslibExt.StatisticalMechanics.RandomCluster.PeriodicPlanar.Sheffield.TemplateMerge

/-!
# Rectangle crossings from approximate preferences of template clusters

Approximate side preferences of translated template sets on a grid inside a rectangle, with
boundary conditions only on the outer rows and columns, force one crossing direction of the
rectangle to have probability tending to one.

## i. Overview

`template n` is a finite set of vertices that meets the infinite cluster with probability
tending to `1`. At each vertex `v` of a `width × height` grid of sites, the translated template
has four side-connection scores `bottom`, `top`, `left`, `right` inside the rectangle
`[a, b] × [c, d]`. The bottom row prefers bottom, the top row prefers top, the left column
prefers left and the right column prefers right, each up to an error `epsilon n → 0`; no
condition is imposed on interior vertices.

The proof labels every grid vertex by its preferred sides, extracts a vertex preferring bottom
and left with king-move neighbors preferring top and right
(`exists_approxPreferredSide_crossing_branch`), and combines the square-root trick
(`preference_max_bottom_left_add_epsilon_ge_fourthRoot`) with the pair-merge bound of
`TemplateMerge` to show that `max (vertical crossing) (horizontal crossing) → 1`.

## ii. Key results

- `PeriodicPlaneEmbedding.exists_uniformTemplate_approxPreference_crossing_max_tendsto_one` :
  the crossing bound for approximate boundary preferences of a template grid. Conditional on:
  `mu` a probability measure that is FKG (`hFKG`), translation invariant (`hTI`), with an
  almost surely unique infinite cluster (`hunique`); templates hitting the infinite cluster with
  probability tending to `1` (`htemplateHit`); and the grid containment, score and boundary
  hypotheses in the conclusion. Not vacuous.

## iii. Table of contents

- A. Crossing bound from approximate boundary preferences

## iv. References

- S. Sheffield, *Random Surfaces*, Astérisque 304 (2005), Ch. 9.
-/

@[expose] public section

open Filter MeasureTheory Set SimpleGraph Topology

namespace StatMech.FK.PeriodicPlanar

open StatMech.Lattice

variable {V : Type*} [DecidableEq V] [Countable V]
  {P : PeriodicGraph V}

/-! ## A. Crossing bound from approximate boundary preferences -/

/-- Crossing bound from approximate boundary preferences of a template grid: under FKG, translation
invariance, an almost surely unique infinite cluster and templates that hit the infinite cluster
with probability tending to `1`, there is a connector radius such that any grid of translated
templates inside the rectangles whose outer rows and columns prefer their own side up to a vanishing
error forces the larger crossing probability to tend to `1` (Sheffield, *Random Surfaces*, Ch. 9).
-/
lemma PeriodicPlaneEmbedding.exists_uniformTemplate_approxPreference_crossing_max_tendsto_one
    (E : PeriodicPlaneEmbedding P)
    (mu : Measure (ConfigSpace (Sym2 V))) [IsProbabilityMeasure mu]
    (hFKG : Universality.PositivelyAssociated mu) (hTI : P.IsTranslationInvariant mu)
    (hunique : mu {omega | P.HasUniqueInfiniteCluster omega} = 1)
    (template : Nat → Finset V)
    (htemplateHit : Tendsto (fun n =>
      mu.real (P.setHitsInfinite (template n : Set V)))
        atTop (nhds 1)) :
    ∃ radius : Nat → Nat, ∀
      (width height : Nat → Nat)
      (_hwidth : ∀ n, 0 < width n) (_hheight : ∀ n, 0 < height n)
      (base : Nat → Site 2)
      (a b c d epsilon : Nat → Real)
      (bottom top left right : (n : Nat) →
        PreferenceGridVertex (width n) (height n) → Real),
      Tendsto epsilon atTop (nhds 0) →
      (∀ n, 0 ≤ epsilon n) →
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
      (∀ n (i : Fin (width n + 1)),
        top n (i, 0) ≤ bottom n (i, 0) + epsilon n) →
      (∀ n (i : Fin (width n + 1)),
        bottom n (i, Fin.last (height n)) ≤
          top n (i, Fin.last (height n)) + epsilon n) →
      (∀ n (j : Fin (height n + 1)),
        right n (0, j) ≤ left n (0, j) + epsilon n) →
      (∀ n (j : Fin (height n + 1)),
        left n (Fin.last (width n), j) ≤
          right n (Fin.last (width n), j) + epsilon n) →
      Tendsto (fun n => max
        (mu.real (E.verticalCrossingEvent (a n) (b n) (c n) (d n)))
        (mu.real (E.horizontalCrossingEvent (a n) (b n) (c n) (d n))))
        atTop (nhds 1) := by
  classical
  let neighbor : Nat → (Fin 3 × Fin 3) → Finset V := fun n ij =>
    (template n).image (P.shift (preferenceKingOffset ij))
  obtain ⟨radius, _hradius, hmerge⟩ :=
    E.exists_uniform_translatedTemplate_mergeError_tendsto_zero
      mu hTI hunique template neighbor
  refine ⟨radius, ?_⟩
  intro width height hwidth hheight base a b c d epsilon
    bottom top left right hepsilon hepsilon0 hsource hrect
    hbottomScore htopScore hleftScore hrightScore
    hbottom htop hleft hright
  let source : (n : Nat) →
      PreferenceGridVertex (width n) (height n) → Finset V := fun n v =>
    (template n).image (P.shift (base n + preferenceGridSite v))
  have hfiniteBranch (n : Nat) :=
    E.exists_approxPreferredSide_crossing_branch mu hFKG
      (a n) (b n) (c n) (d n) (hwidth n) (hheight n)
      (epsilon n) (hepsilon0 n) (source n)
      (bottom n) (top n) (left n) (right n)
      (by simpa only [source] using hsource n)
      (hbottomScore n) (htopScore n) (hleftScore n) (hrightScore n)
      (hbottom n) (htop n) (hleft n) (hright n)
  choose x xVertical xHorizontal hxV hxH hbranch using hfiniteBranch
  choose ijV hijV using fun n =>
    exists_preferenceKingOffset_of_kingAdj (hxV n)
  choose ijH hijH using fun n =>
    exists_preferenceKingOffset_of_kingAdj (hxH n)
  let z : Nat → Site 2 := fun n => base n + preferenceGridSite (x n)
  have hneighbor (n : Nat) (ij : Fin 3 × Fin 3) :
      (neighbor n ij).image (P.shift (z n)) =
        (template n).image
          (P.shift (z n + preferenceKingOffset ij)) := by
    simp only [neighbor, Finset.image_image]
    apply Finset.image_congr
    intro u hu
    simpa [add_comm] using
      (P.shift_add (preferenceKingOffset ij) (z n) u).symm
  have hrectZ (n : Nat) :
      (P.shift (z n) ''
        (P.orbitBox (P.bufferedRadius (radius n)) : Set V)) ⊆
          E.rectVertices (a n) (b n) (c n) (d n) := by
    exact hrect n (x n)
  have neighborMergeError_tendsto_zero
      (y : (n : Nat) → PreferenceGridVertex (width n) (height n))
      (ij : Nat → Fin 3 × Fin 3)
      (hoffset : ∀ n, preferenceGridSite (y n) =
        preferenceGridSite (x n) + preferenceKingOffset (ij n)) :
      Tendsto (fun n => mu.real
        (E.rectanglePairMergeErrorUnion (a n) (b n) (c n) (d n)
          (source n (x n)) (source n (y n)))) atTop (nhds 0) := by
    simpa only [source, z, hneighbor, add_assoc, ← hoffset] using
      hmerge z ij a b c d hrectZ
  let Mv : Nat → Real := fun n => mu.real
    (E.rectanglePairMergeErrorUnion (a n) (b n) (c n) (d n)
      (source n (x n)) (source n (xVertical n)))
  let Mh : Nat → Real := fun n => mu.real
    (E.rectanglePairMergeErrorUnion (a n) (b n) (c n) (d n)
      (source n (x n)) (source n (xHorizontal n)))
  have hMv : Tendsto Mv atTop (nhds 0) :=
    neighborMergeError_tendsto_zero xVertical ijV hijV
  have hMh : Tendsto Mh atTop (nhds 0) :=
    neighborMergeError_tendsto_zero xHorizontal ijH hijH
  let verticalBranch : Nat → Prop := fun n =>
    1 - Real.sqrt (Real.sqrt
        (1 - mu.real (P.setHitsInfinite (source n (x n) : Set V)))) ≤
          bottom n (x n) + epsilon n ∧
      bottom n (x n) *
          (mu.real (P.setHitsInfinite
              (source n (xVertical n) : Set V)) * bottom n (x n) -
            Mv n - epsilon n) - Mv n ≤
        mu.real (E.verticalCrossingEvent (a n) (b n) (c n) (d n))
  let A : Nat → Real := fun n =>
    if verticalBranch n then bottom n (x n) else left n (x n)
  let Hv : Nat → Real := fun n =>
    mu.real (P.setHitsInfinite (source n (xVertical n) : Set V))
  let Hh : Nat → Real := fun n =>
    mu.real (P.setHitsInfinite (source n (xHorizontal n) : Set V))
  let Cv : Nat → Real := fun n =>
    mu.real (E.verticalCrossingEvent (a n) (b n) (c n) (d n))
  let Ch : Nat → Real := fun n =>
    mu.real (E.horizontalCrossingEvent (a n) (b n) (c n) (d n))
  let root : Nat → Real := fun n =>
    1 - Real.sqrt (Real.sqrt
      (1 - mu.real (P.setHitsInfinite (source n (x n) : Set V))))
  have htranslatedHit (y : (n : Nat) →
      PreferenceGridVertex (width n) (height n)) : Tendsto (fun n =>
      mu.real (P.setHitsInfinite (source n (y n) : Set V)))
      atTop (nhds 1) := by
    apply htemplateHit.congr'
    filter_upwards with n
    have hset : ((source n (y n) : Finset V) : Set V) =
        P.shift (base n + preferenceGridSite (y n)) ''
          (template n : Set V) := by
      ext v
      simp [source]
    rw [hset, P.setHitsInfinite_translate_measureReal_eq mu hTI]
  have hroot : Tendsto root atTop (nhds 1) := by
    have hhit := htranslatedHit x
    have hmiss : Tendsto (fun n =>
        1 - mu.real (P.setHitsInfinite (source n (x n) : Set V)))
        atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := (1 : Real))).sub hhit
    simpa [root] using tendsto_const_nhds.sub hmiss.sqrt.sqrt
  have hHv : Tendsto Hv atTop (nhds 1) := by
    simpa [Hv] using htranslatedHit xVertical
  have hHh : Tendsto Hh atTop (nhds 1) := by
    simpa [Hh] using htranslatedHit xHorizontal
  have hrootA (n : Nat) : root n ≤ A n + epsilon n := by
    by_cases hv : verticalBranch n
    · simpa [A, root, hv] using hv.1
    · have hh := (hbranch n).resolve_left hv
      simpa [A, root, hv] using hh.1
  have hAupper (n : Nat) : A n ≤ 1 := by
    by_cases hv : verticalBranch n
    · simp only [A, hv, ↓reduceIte]
      rw [hbottomScore n (x n)]
      exact measureReal_le_one
    · simp only [A, hv, ↓reduceIte]
      rw [hleftScore n (x n)]
      exact measureReal_le_one
  have hcrossingBranch (n : Nat) :
      A n * (Hv n * A n - Mv n - epsilon n) - Mv n ≤ Cv n ∨
      A n * (Hh n * A n - Mh n - epsilon n) - Mh n ≤ Ch n := by
    by_cases hv : verticalBranch n
    · left
      simpa [A, Hv, Cv, hv] using hv.2
    · right
      have hh := (hbranch n).resolve_left hv
      simpa [A, Hh, Mh, Ch, hv] using hh.2
  simpa [Cv, Ch] using
    crossing_max_tendsto_one_of_approxPreferredSide_root_branches
      root A Hv Hh Mv Mh epsilon Cv Ch hroot hrootA hAupper
      hHv hHh hMv hMh hepsilon hcrossingBranch
      (fun _ => measureReal_le_one) (fun _ => measureReal_le_one)

end StatMech.FK.PeriodicPlanar
