/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.StatisticalMechanics.RandomCluster.PeriodicPlanar.Sheffield.AdjacentHeight
public import PhyslibExt.StatisticalMechanics.RandomCluster.PeriodicPlanar.Sheffield.CommonSquareEnlarge

/-!
# Normal boundary bands and boundary scores of a macroscopic array

Families of placements of a finite set along the inward normal of each side of a square, each
connected to its side with probability above a threshold, and the boundary scores they give
to a preference grid with margins.

## i. Overview

`E.NormalBoundaryBandFamily mu S p` fixes one base site per side and, for every margin `m`, a
radius `radiusSide m` such that each of the `m + 1` translates of `S` obtained by moving `0, …, m`
steps from the base along the inward normal lies in a box of that radius attached to the side,
and, with probability greater than `p`, some vertex of it lies in an infinite open cluster and is
connected inside the box to the side. For
`S = P.orbitBox N` such a family exists with `p = θ_N² - δ`, `θ_N` the probability that the box
meets the infinite cluster, for every `δ > 0` (under FKG, translation invariance and
uniqueness). Each margin gives a `NormalBoundaryBandSeed` (`Sheffield.BoundaryBandAssembly`).

`exists_alternatingMargins` chooses horizontal and vertical margin sequences, both tending to
infinity, that alternate so that the bands of each direction fit inside the margin of the other.
`mixedBoundaryScores` places a `width × height` grid inside the margins and shows, by
translation invariance and monotonicity in the rectangle, that every vertex of the bottom
(top, left, right) row or column has bottom (top, left, right) side score greater than `p` in
an explicit enlarged rectangle.

The remaining lemmas compare side connections of a translated component with those of a
template containing it (in particular the four-shift template of `Sheffield.Exclusion`), and
translate the containment of boundary grids of connector-ready common squares.

## ii. Key results

- `PeriodicPlaneEmbedding.NormalBoundaryBandFamily` : normal boundary bands at every margin.
- `PeriodicPlaneEmbedding.exists_orbitBox_normalBoundaryBandFamily` : such bands exist for orbit
  boxes with threshold `θ_N² - δ`. Conditional on `mu` a probability measure that is FKG
  (`hFKG`), translation invariant (`hTI`), with an almost surely unique infinite cluster
  (`hunique`). Not vacuous.
- `PeriodicPlaneEmbedding.NormalBoundaryBandFamily.exists_alternatingMargins` : alternating
  margin sequences tending to infinity. Unconditional.
- `PeriodicPlaneEmbedding.NormalBoundaryBandFamily.mixedBoundaryScores` : boundary scores above
  `p` on the four sides of a grid placed inside the margins. Conditional on translation
  invariance and the two fitting inequalities.

## iii. Table of contents

- A. Normal boundary bands
- B. Alternating margins
- C. Boundary scores of a grid inside the margins
- D. Components and templates
- E. Translated boundary grids of common squares

## iv. References

- S. Sheffield, *Random Surfaces*, Astérisque 304 (2005), Ch. 9.
-/

@[expose] public section

open Filter MeasureTheory Set Topology

namespace StatMech.FK.PeriodicPlanar

open StatMech.Lattice

variable {V : Type*} [DecidableEq V] [Countable V]
  {P : PeriodicGraph V}

/-! ## A. Normal boundary bands -/

/-- Normal boundary bands for `S` at threshold `p`: a base site for each side of a square and, for
every margin `m`, a radius per side such that each translate of `S` by `0, …, m` steps along the
inward normal lies in a box of that radius attached to the side and, with probability greater than
`p`, some vertex of it lies in an infinite open cluster and is connected inside the box to the
side. -/
structure PeriodicPlaneEmbedding.NormalBoundaryBandFamily
    (E : PeriodicPlaneEmbedding P)
    (mu : Measure (ConfigSpace (Sym2 V)))
    (S : Finset V) (p : Real) where
  baseLeft : Site 2
  baseRight : Site 2
  baseBottom : Site 2
  baseTop : Site 2
  radiusLeft : Nat → Nat
  radiusRight : Nat → Nat
  radiusBottom : Nat → Nat
  radiusTop : Nat → Nat
  left : ∀ (margin : Nat) (i : Fin (margin + 1)),
    P.shift (baseLeft + horizontalShift i.val) '' (S : Set V) ⊆
        E.rectVertices 0 (radiusLeft margin)
          (-(radiusLeft margin : Real)) (radiusLeft margin) ∧
      p < mu.real (E.rectSideConnectionEvent
        0 (radiusLeft margin) (-(radiusLeft margin : Real))
        (radiusLeft margin)
        (P.shift (baseLeft + horizontalShift i.val) '' (S : Set V))
        (E.rectLeftBoundaryVertices 0 (radiusLeft margin)
          (-(radiusLeft margin : Real)) (radiusLeft margin)))
  right : ∀ (margin : Nat) (i : Fin (margin + 1)),
    P.shift (baseRight + horizontalShift (-(i.val : Int))) '' (S : Set V) ⊆
        E.rectVertices (-(radiusRight margin : Real)) 0
          (-(radiusRight margin : Real)) (radiusRight margin) ∧
      p < mu.real (E.rectSideConnectionEvent
        (-(radiusRight margin : Real)) 0
        (-(radiusRight margin : Real)) (radiusRight margin)
        (P.shift (baseRight + horizontalShift (-(i.val : Int))) ''
          (S : Set V))
        (E.rectRightBoundaryVertices (-(radiusRight margin : Real)) 0
          (-(radiusRight margin : Real)) (radiusRight margin)))
  bottom : ∀ (margin : Nat) (i : Fin (margin + 1)),
    P.shift (baseBottom + verticalShift i.val) '' (S : Set V) ⊆
        E.rectVertices (-(radiusBottom margin : Real)) (radiusBottom margin)
          0 (radiusBottom margin) ∧
      p < mu.real (E.rectSideConnectionEvent
        (-(radiusBottom margin : Real)) (radiusBottom margin)
        0 (radiusBottom margin)
        (P.shift (baseBottom + verticalShift i.val) '' (S : Set V))
        (E.rectBottomBoundaryVertices (-(radiusBottom margin : Real))
          (radiusBottom margin) 0 (radiusBottom margin)))
  top : ∀ (margin : Nat) (i : Fin (margin + 1)),
    P.shift (baseTop + verticalShift (-(i.val : Int))) '' (S : Set V) ⊆
        E.rectVertices (-(radiusTop margin : Real)) (radiusTop margin)
          (-(radiusTop margin : Real)) 0 ∧
      p < mu.real (E.rectSideConnectionEvent
        (-(radiusTop margin : Real)) (radiusTop margin)
        (-(radiusTop margin : Real)) 0
        (P.shift (baseTop + verticalShift (-(i.val : Int))) '' (S : Set V))
        (E.rectTopBoundaryVertices (-(radiusTop margin : Real))
          (radiusTop margin) (-(radiusTop margin : Real)) 0))

/-- The normal boundary band of a family at one fixed margin. -/
def PeriodicPlaneEmbedding.NormalBoundaryBandFamily.seed
    (E : PeriodicPlaneEmbedding P)
    {mu : Measure (ConfigSpace (Sym2 V))} {S : Finset V} {p : Real}
    (family : E.NormalBoundaryBandFamily mu S p) (margin : Nat) :
    E.NormalBoundaryBandSeed mu S margin p where
  baseLeft := family.baseLeft
  baseRight := family.baseRight
  baseBottom := family.baseBottom
  baseTop := family.baseTop
  radiusLeft := family.radiusLeft margin
  radiusRight := family.radiusRight margin
  radiusBottom := family.radiusBottom margin
  radiusTop := family.radiusTop margin
  left := family.left margin
  right := family.right margin
  bottom := family.bottom margin
  top := family.top margin

omit [Countable V] in
/-- If the `k`-th coordinate of `P.shift b u` lies in `I` for every `u ∈ S`, and `I` is closed
under adding `z k`, then the `k`-th coordinate of every vertex of `P.shift (b + z) '' S` lies
in `I`. -/
private lemma PeriodicPlaneEmbedding.shift_add_image_subset_vertexCoord_mem
    (E : PeriodicPlaneEmbedding P) (S : Set V) (b z : Site 2) (k : Fin 2) (I : Set Real)
    (hb : ∀ u ∈ S, E.vertexCoord (P.shift b u) k ∈ I)
    (hz : ∀ x ∈ I, x + z k ∈ I) :
    P.shift (b + z) '' S ⊆ {u | E.vertexCoord u k ∈ I} := by
  rintro _ ⟨u, hu, rfl⟩
  show E.vertexCoord (P.shift (b + z) u) k ∈ I
  rw [P.shift_add, E.vertexCoord_shift]
  exact hz _ (hb u hu)

/-- Normal boundary bands exist for the orbit box `P.orbitBox N` at threshold `θ_N² - δ`, `θ_N` the
probability that the box meets the infinite cluster, for every `δ > 0`, under FKG, translation
invariance and an almost surely unique infinite cluster. -/
lemma PeriodicPlaneEmbedding.exists_orbitBox_normalBoundaryBandFamily
    (E : PeriodicPlaneEmbedding P)
    (mu : Measure (ConfigSpace (Sym2 V))) [IsProbabilityMeasure mu]
    (hFKG : Universality.PositivelyAssociated mu) (hTI : P.IsTranslationInvariant mu)
    (hunique : mu {omega | P.HasUniqueInfiniteCluster omega} = 1)
    (N : Nat) {delta : Real} (hdelta : 0 < delta) :
    Nonempty (E.NormalBoundaryBandFamily mu (P.orbitBox N)
      ((mu.real (P.setHitsInfinite (P.orbitBox N : Set V))) ^ 2 - delta)) := by
  classical
  obtain ⟨baseLeft, hbaseLeft⟩ :=
    E.exists_shift_orbitBox_subset_rightHalfPlane N 0
  obtain ⟨baseRight, hbaseRight⟩ :=
    E.exists_shift_orbitBox_subset_leftComplement N 0
  obtain ⟨baseBottomSwap, hbaseBottom⟩ :=
    E.axisSwap.exists_shift_orbitBox_subset_rightHalfPlane N 0
  obtain ⟨baseTopSwap, hbaseTop⟩ :=
    E.axisSwap.exists_shift_orbitBox_subset_leftComplement N 0
  let baseBottom := siteAxisSwap baseBottomSwap
  let baseTop := siteAxisSwap baseTopSwap
  have hinsideLeft (margin : Nat) (i : Fin (margin + 1)) :
      P.shift (baseLeft + horizontalShift i.val) ''
          (P.orbitBox N : Set V) ⊆ E.rightHalfPlaneVertices 0 :=
    E.shift_add_image_subset_vertexCoord_mem (P.orbitBox N) baseLeft
      (horizontalShift i.val) 0 (Ici 0) hbaseLeft
      (fun x hx ↦ add_nonneg hx (by simp))
  have hinsideRight (margin : Nat) (i : Fin (margin + 1)) :
      P.shift (baseRight + horizontalShift (-(i.val : Int))) ''
          (P.orbitBox N : Set V) ⊆ {u | E.vertexCoord u 0 ≤ 0} :=
    E.shift_add_image_subset_vertexCoord_mem (P.orbitBox N) baseRight
      (horizontalShift (-(i.val : Int))) 0 (Iic 0)
      (fun u hu ↦ (not_le.mp (hbaseRight u hu)).le)
      (fun x hx ↦ add_nonpos hx (by simp))
  have hinsideBottom (margin : Nat) (i : Fin (margin + 1)) :
      P.shift (baseBottom + verticalShift i.val) ''
          (P.orbitBox N : Set V) ⊆ {u | 0 ≤ E.vertexCoord u 1} :=
    E.shift_add_image_subset_vertexCoord_mem (P.orbitBox N) baseBottom
      (verticalShift i.val) 1 (Ici 0)
      (fun u hu ↦ hbaseBottom u (by rw [P.axisSwap_orbitBox]; exact hu))
      (fun x hx ↦ add_nonneg hx (by simp))
  have hinsideTop (margin : Nat) (i : Fin (margin + 1)) :
      P.shift (baseTop + verticalShift (-(i.val : Int))) ''
          (P.orbitBox N : Set V) ⊆ {u | E.vertexCoord u 1 ≤ 0} :=
    E.shift_add_image_subset_vertexCoord_mem (P.orbitBox N) baseTop
      (verticalShift (-(i.val : Int))) 1 (Iic 0)
      (fun u hu ↦
        (not_le.mp (hbaseTop u (by rw [P.axisSwap_orbitBox]; exact hu))).le)
      (fun x hx ↦ add_nonpos hx (by simp))
  choose radiusLeft hleft using fun margin ↦
    E.exists_translatedFamily_leftBoundaryExhaustion_measureReal_gt
      mu hFKG hTI hunique 0 (P.orbitBox N)
      (fun i : Fin (margin + 1) ↦ baseLeft + horizontalShift i.val)
      (hinsideLeft margin) hdelta
  choose radiusRight hright using fun margin ↦
    E.exists_translatedFamily_rightBoundaryExhaustion_measureReal_gt
      mu hFKG hTI hunique 0 (P.orbitBox N)
      (fun i : Fin (margin + 1) ↦
        baseRight + horizontalShift (-(i.val : Int)))
      (by simpa only [neg_zero] using hinsideRight margin) hdelta
  choose radiusBottom hbottom using fun margin ↦
    E.exists_translatedFamily_bottomBoundaryExhaustion_measureReal_gt
      mu hFKG hTI hunique 0 (P.orbitBox N)
      (fun i : Fin (margin + 1) ↦ baseBottom + verticalShift i.val)
      (hinsideBottom margin) hdelta
  choose radiusTop htop using fun margin ↦
    E.exists_translatedFamily_topBoundaryExhaustion_measureReal_gt
      mu hFKG hTI hunique 0 (P.orbitBox N)
      (fun i : Fin (margin + 1) ↦
        baseTop + verticalShift (-(i.val : Int)))
      (by simpa only [neg_zero] using hinsideTop margin) hdelta
  exact ⟨{
    baseLeft := baseLeft
    baseRight := baseRight
    baseBottom := baseBottom
    baseTop := baseTop
    radiusLeft := radiusLeft
    radiusRight := radiusRight
    radiusBottom := radiusBottom
    radiusTop := radiusTop
    left := by
      intro margin
      simpa [PeriodicPlaneEmbedding.leftBoundaryExhaustionVertices,
        PeriodicPlaneEmbedding.leftBoundaryExhaustionEvent] using hleft margin
    right := by
      intro margin
      simpa using hright margin
    bottom := by
      intro margin
      simpa using hbottom margin
    top := by
      intro margin
      simpa using htop margin }⟩

/-! ## B. Alternating margins -/

/-- The vertical room needed above the bottom base by the left and right bands at horizontal margin
`horizontalMargin`. -/
def PeriodicPlaneEmbedding.NormalBoundaryBandFamily.horizontalRadiusRequirement
    (E : PeriodicPlaneEmbedding P)
    {mu : Measure (ConfigSpace (Sym2 V))} {S : Finset V} {p : Real}
    (family : E.NormalBoundaryBandFamily mu S p)
    (horizontalMargin : Nat) : Nat :=
  max
    (((family.radiusLeft horizontalMargin : Int) +
      family.baseLeft 1 - family.baseBottom 1).toNat)
    (((family.radiusRight horizontalMargin : Int) +
      family.baseRight 1 - family.baseBottom 1).toNat)

/-- The horizontal room needed to the right of the left base by the bottom and top bands at vertical
margin `verticalMargin`. -/
def PeriodicPlaneEmbedding.NormalBoundaryBandFamily.verticalRadiusRequirement
    (E : PeriodicPlaneEmbedding P)
    {mu : Measure (ConfigSpace (Sym2 V))} {S : Finset V} {p : Real}
    (family : E.NormalBoundaryBandFamily mu S p)
    (verticalMargin : Nat) : Nat :=
  max
    (((family.radiusBottom verticalMargin : Int) +
      family.baseBottom 0 - family.baseLeft 0).toNat)
    (((family.radiusTop verticalMargin : Int) +
      family.baseTop 0 - family.baseLeft 0).toNat)

omit [Countable V] in
/-- Alternating margin sequences, both tending to infinity, such that the left and right bands at
horizontal margin `horizontal n` fit below vertical margin `vertical n`, and the bottom and top
bands at `vertical n` fit before `horizontal (n + 1)`. -/
lemma PeriodicPlaneEmbedding.NormalBoundaryBandFamily.exists_alternatingMargins
    (E : PeriodicPlaneEmbedding P)
    {mu : Measure (ConfigSpace (Sym2 V))} {S : Finset V} {p : Real}
    (family : E.NormalBoundaryBandFamily mu S p) :
    ∃ horizontal vertical : Nat → Nat,
      Tendsto horizontal atTop atTop ∧
      Tendsto vertical atTop atTop ∧
      (∀ n, (family.radiusLeft (horizontal n) : Int) +
          family.baseLeft 1 ≤ family.baseBottom 1 + vertical n) ∧
      (∀ n, (family.radiusRight (horizontal n) : Int) +
          family.baseRight 1 ≤ family.baseBottom 1 + vertical n) ∧
      (∀ n, (family.radiusBottom (vertical n) : Int) +
          family.baseBottom 0 ≤ family.baseLeft 0 + horizontal (n + 1)) ∧
      (∀ n, (family.radiusTop (vertical n) : Int) +
          family.baseTop 0 ≤ family.baseLeft 0 + horizontal (n + 1)) := by
  obtain ⟨horizontal, vertical, hh, hv, hhv, hvh⟩ :=
    exists_alternating_dominating_sequences
      family.horizontalRadiusRequirement family.verticalRadiusRequirement
  have hhorizontal n := max_le_iff.mp (hhv n)
  have hvertical n := max_le_iff.mp (hvh n)
  simp only [Int.toNat_le, sub_le_iff_le_add', forall_and] at hhorizontal hvertical
  exact ⟨horizontal, vertical, hh, hv, hhorizontal.1, hhorizontal.2, hvertical⟩

/-! ## C. Boundary scores of a grid inside the margins -/

omit [Countable V] in
/-- Translating `P.shift base '' S` by `w - base` gives `P.shift w '' S`. -/
private lemma PeriodicGraph.shift_sub_image_shift (P : PeriodicGraph V) (base w : Site 2)
    (S : Set V) : P.shift (w - base) '' (P.shift base '' S) = P.shift w '' S := by
  rw [P.shift_image_shift, add_sub_cancel]

/-- Boundary scores of a grid placed inside the margins: for a translation invariant measure and
every vertex of the bottom, top, left and right row or column of the grid, with probability greater
than `p` some vertex of the translate of `S` placed there lies in an infinite open cluster and is
connected, inside an explicit enlarged rectangle, to the matching side of that rectangle. -/
lemma PeriodicPlaneEmbedding.NormalBoundaryBandFamily.mixedBoundaryScores
    (E : PeriodicPlaneEmbedding P)
    (mu : Measure (ConfigSpace (Sym2 V))) [IsProbabilityMeasure mu]
    (hTI : P.IsTranslationInvariant mu)
    {S : Finset V} {p : Real}
    (family : E.NormalBoundaryBandFamily mu S p)
    (horizontalMargin verticalMargin width height : Nat)
    (hfitLeft : (family.radiusLeft horizontalMargin : Int) +
      family.baseLeft 1 ≤ family.baseBottom 1 + verticalMargin)
    (hfitRight : (family.radiusRight horizontalMargin : Int) +
      family.baseRight 1 ≤ family.baseBottom 1 + verticalMargin) :
    let gridBase : Site 2 := fun i ↦ if i = 0 then
      family.baseLeft 0 + horizontalMargin
    else family.baseBottom 1 + verticalMargin
    let b0 : Int := gridBase 0 + width -
      (family.baseRight 0 - horizontalMargin)
    let d1 : Int := gridBase 1 + height -
      (family.baseTop 1 - verticalMargin)
    let bottomLower : Int := gridBase 0 - family.baseBottom 0 -
      family.radiusBottom verticalMargin
    let topLower : Int := gridBase 0 - family.baseTop 0 -
      family.radiusTop verticalMargin
    let a1 : Int := min 0 (min bottomLower topLower)
    let bottomUpper : Int := gridBase 0 + width - family.baseBottom 0 +
      family.radiusBottom verticalMargin
    let topUpper : Int := gridBase 0 + width - family.baseTop 0 +
      family.radiusTop verticalMargin
    let b1 : Int := max b0 (max bottomUpper topUpper)
    let leftUpper : Int := gridBase 1 + height - family.baseLeft 1 +
      family.radiusLeft horizontalMargin
    let rightUpper : Int := gridBase 1 + height - family.baseRight 1 +
      family.radiusRight horizontalMargin
    let d0 : Int := max d1 (max leftUpper rightUpper)
    ((family.radiusLeft horizontalMargin : Int) ≤ b0) →
    ((family.radiusRight horizontalMargin : Int) ≤ b0) →
    ((family.radiusBottom verticalMargin : Int) ≤ d1) →
    ((family.radiusTop verticalMargin : Int) ≤ d1) →
    ((a1 : Real) ≤ 0 ∧ (b0 : Real) ≤ b1 ∧
      (0 : Real) ≤ 0 ∧ (d1 : Real) ≤ d0) ∧
    (∀ i : Fin (width + 1), p < mu.real
      (E.rectSideConnectionEvent a1 b1 0 d1
        (P.shift (gridBase + preferenceGridSite
          (i, (0 : Fin (height + 1)))) '' (S : Set V))
        (E.rectBottomBoundaryVertices a1 b1 0 d1))) ∧
    (∀ i : Fin (width + 1), p < mu.real
      (E.rectSideConnectionEvent a1 b1 0 d1
        (P.shift (gridBase + preferenceGridSite
          (i, Fin.last height)) '' (S : Set V))
        (E.rectTopBoundaryVertices a1 b1 0 d1))) ∧
    (∀ j : Fin (height + 1), p < mu.real
      (E.rectSideConnectionEvent 0 b0 0 d0
        (P.shift (gridBase + preferenceGridSite
          ((0 : Fin (width + 1)), j)) '' (S : Set V))
        (E.rectLeftBoundaryVertices 0 b0 0 d0))) ∧
    (∀ j : Fin (height + 1), p < mu.real
      (E.rectSideConnectionEvent 0 b0 0 d0
        (P.shift (gridBase + preferenceGridSite
          (Fin.last width, j)) '' (S : Set V))
        (E.rectRightBoundaryVertices 0 b0 0 d0))) := by
  intro gridBase b0 d1 bottomLower topLower a1 bottomUpper topUpper b1 leftUpper rightUpper d0
    hbLeft hbRight hdBottom hdTop
  have ha1 : a1 ≤ 0 ∧ a1 ≤ bottomLower ∧ a1 ≤ topLower := by simp [a1]
  have hb1 : b0 ≤ b1 ∧ bottomUpper ≤ b1 ∧ topUpper ≤ b1 := by simp [b1]
  have hd0 : d1 ≤ d0 ∧ leftUpper ≤ d0 ∧ rightUpper ≤ d0 := by simp [d0]
  dsimp only [bottomLower, topLower] at ha1
  dsimp only [bottomUpper, topUpper] at hb1
  dsimp only [leftUpper, rightUpper] at hd0
  have hgrid1 : gridBase 1 = family.baseBottom 1 + verticalMargin := by simp [gridBase]
  rw [← hgrid1] at hfitLeft hfitRight
  refine ⟨⟨by exact_mod_cast ha1.1, by exact_mod_cast hb1.1, le_rfl, by exact_mod_cast hd0.1⟩,
    ?_, ?_, ?_, ?_⟩
  · intro i
    let z : Site 2 := gridBase + preferenceGridSite (i, (0 : Fin (height + 1))) -
      (family.baseBottom + verticalShift verticalMargin)
    have hz0 : z 0 = gridBase 0 + i.val - family.baseBottom 0 := by simp [z, preferenceGridSite]
    have hz1 : z 1 = 0 := by simp [z, preferenceGridSite, hgrid1]
    have hscore := (family.seed E verticalMargin).bottom_translate_to_rect E mu hTI
      (Fin.last _) z a1 b1 d1
    rw [hz1, Int.cast_zero] at hscore
    rw [← P.shift_sub_image_shift (family.baseBottom + verticalShift verticalMargin)]
    refine (hscore ?_ ?_ ?_).2 <;> simp only [seed] <;> norm_cast <;> omega
  · intro i
    let z : Site 2 := gridBase + preferenceGridSite (i, Fin.last height) -
      (family.baseTop + verticalShift (-(verticalMargin : Int)))
    have hz0 : z 0 = gridBase 0 + i.val - family.baseTop 0 := by simp [z, preferenceGridSite]
    have hz1 : z 1 = d1 := by simp [z, preferenceGridSite, d1, sub_eq_add_neg]
    have hscore := (family.seed E verticalMargin).top_translate_to_rect E mu hTI
      (Fin.last _) z a1 b1 0
    rw [hz1] at hscore
    rw [← P.shift_sub_image_shift (family.baseTop + verticalShift (-(verticalMargin : Int)))]
    refine (hscore ?_ ?_ ?_).2 <;> simp only [seed] <;> norm_cast <;> omega
  · intro j
    let z : Site 2 := gridBase + preferenceGridSite ((0 : Fin (width + 1)), j) -
      (family.baseLeft + horizontalShift horizontalMargin)
    have hz0 : z 0 = 0 := by simp [z, preferenceGridSite, gridBase]
    have hz1 : z 1 = gridBase 1 + j.val - family.baseLeft 1 := by simp [z, preferenceGridSite]
    have hscore := (family.seed E horizontalMargin).left_translate_to_rect E mu hTI
      (Fin.last _) z b0 0 d0
    rw [hz0, Int.cast_zero] at hscore
    rw [← P.shift_sub_image_shift (family.baseLeft + horizontalShift horizontalMargin)]
    refine (hscore ?_ ?_ ?_).2 <;> simp only [seed] <;> norm_cast <;> omega
  · intro j
    let z : Site 2 := gridBase + preferenceGridSite (Fin.last width, j) -
      (family.baseRight + horizontalShift (-(horizontalMargin : Int)))
    have hz0 : z 0 = b0 := by simp [z, preferenceGridSite, b0, sub_eq_add_neg]
    have hz1 : z 1 = gridBase 1 + j.val - family.baseRight 1 := by simp [z, preferenceGridSite]
    have hscore := (family.seed E horizontalMargin).right_translate_to_rect E mu hTI
      (Fin.last _) z 0 0 d0
    rw [hz0] at hscore
    rw [← P.shift_sub_image_shift (family.baseRight + horizontalShift (-(horizontalMargin : Int)))]
    refine (hscore ?_ ?_ ?_).2 <;> simp only [seed] <;> norm_cast <;> omega

/-! ## D. Components and templates -/

omit [Countable V] in
/-- A translated subset of a template is less likely than the translated template to be connected to
a side. See also `rectSideConnectionEvent_mono_source` (`Sheffield.Exclusion`). -/
lemma PeriodicPlaneEmbedding.rectSideConnection_component_le_template
    (E : PeriodicPlaneEmbedding P)
    (mu : Measure (ConfigSpace (Sym2 V))) [IsFiniteMeasure mu]
    (a b c d : Real) (component template : Finset V)
    (base : Site 2) (side : Set V) (hcomponent : component ⊆ template) :
    mu.real (E.rectSideConnectionEvent a b c d
        (component.image (P.shift base) : Set V) side) ≤
      mu.real (E.rectSideConnectionEvent a b c d
        (template.image (P.shift base) : Set V) side) := by
  apply measureReal_mono (h₂ := measure_ne_top mu _)
  apply E.rectSideConnectionEvent_mono_source
  exact_mod_cast (Finset.image_mono (P.shift base)) hcomponent

omit [Countable V] in
lemma PeriodicPlaneEmbedding.rectSideConnection_leftComponent_le_fourShift
    (E : PeriodicPlaneEmbedding P)
    (mu : Measure (ConfigSpace (Sym2 V))) [IsFiniteMeasure mu]
    (a b c d : Real) (S : Finset V)
    (zLeft zRight zBottom zTop base : Site 2) (side : Set V) :
    mu.real (E.rectSideConnectionEvent a b c d
        ((S.image (P.shift zLeft)).image (P.shift base) : Set V) side) ≤
      mu.real (E.rectSideConnectionEvent a b c d
        ((P.fourShiftTemplate S zLeft zRight zBottom zTop).image
          (P.shift base) : Set V) side) :=
  E.rectSideConnection_component_le_template mu a b c d
    (S.image (P.shift zLeft))
    (P.fourShiftTemplate S zLeft zRight zBottom zTop) base side
    (P.image_subset_fourShiftTemplate S zLeft zRight zBottom zTop)

omit [Countable V] in
lemma PeriodicPlaneEmbedding.rectSideConnection_rightComponent_le_fourShift
    (E : PeriodicPlaneEmbedding P)
    (mu : Measure (ConfigSpace (Sym2 V))) [IsFiniteMeasure mu]
    (a b c d : Real) (S : Finset V)
    (zLeft zRight zBottom zTop base : Site 2) (side : Set V) :
    mu.real (E.rectSideConnectionEvent a b c d
        ((S.image (P.shift zRight)).image (P.shift base) : Set V) side) ≤
      mu.real (E.rectSideConnectionEvent a b c d
        ((P.fourShiftTemplate S zLeft zRight zBottom zTop).image
          (P.shift base) : Set V) side) :=
  E.rectSideConnection_component_le_template mu a b c d
    (S.image (P.shift zRight))
    (P.fourShiftTemplate S zLeft zRight zBottom zTop) base side
    (P.image_right_subset_fourShiftTemplate S zLeft zRight zBottom zTop)

omit [Countable V] in
lemma PeriodicPlaneEmbedding.rectSideConnection_bottomComponent_le_fourShift
    (E : PeriodicPlaneEmbedding P)
    (mu : Measure (ConfigSpace (Sym2 V))) [IsFiniteMeasure mu]
    (a b c d : Real) (S : Finset V)
    (zLeft zRight zBottom zTop base : Site 2) (side : Set V) :
    mu.real (E.rectSideConnectionEvent a b c d
        ((S.image (P.shift zBottom)).image (P.shift base) : Set V) side) ≤
      mu.real (E.rectSideConnectionEvent a b c d
        ((P.fourShiftTemplate S zLeft zRight zBottom zTop).image
          (P.shift base) : Set V) side) :=
  E.rectSideConnection_component_le_template mu a b c d
    (S.image (P.shift zBottom))
    (P.fourShiftTemplate S zLeft zRight zBottom zTop) base side
    (P.image_bottom_subset_fourShiftTemplate S zLeft zRight zBottom zTop)

omit [Countable V] in
lemma PeriodicPlaneEmbedding.rectSideConnection_topComponent_le_fourShift
    (E : PeriodicPlaneEmbedding P)
    (mu : Measure (ConfigSpace (Sym2 V))) [IsFiniteMeasure mu]
    (a b c d : Real) (S : Finset V)
    (zLeft zRight zBottom zTop base : Site 2) (side : Set V) :
    mu.real (E.rectSideConnectionEvent a b c d
        ((S.image (P.shift zTop)).image (P.shift base) : Set V) side) ≤
      mu.real (E.rectSideConnectionEvent a b c d
        ((P.fourShiftTemplate S zLeft zRight zBottom zTop).image
          (P.shift base) : Set V) side) :=
  E.rectSideConnection_component_le_template mu a b c d
    (S.image (P.shift zTop))
    (P.fourShiftTemplate S zLeft zRight zBottom zTop) base side
    (P.image_top_subset_fourShiftTemplate S zLeft zRight zBottom zTop)

omit [Countable V] in
lemma PeriodicGraph.fourShiftTemplate_image_subset
    (P : PeriodicGraph V) (S : Finset V)
    (zLeft zRight zBottom zTop base : Site 2) (R : Set V)
    (hleft : ((S.image (P.shift zLeft)).image (P.shift base) : Set V) ⊆ R)
    (hright : ((S.image (P.shift zRight)).image (P.shift base) : Set V) ⊆ R)
    (hbottom : ((S.image (P.shift zBottom)).image (P.shift base) : Set V) ⊆ R)
    (htop : ((S.image (P.shift zTop)).image (P.shift base) : Set V) ⊆ R) :
    ((P.fourShiftTemplate S zLeft zRight zBottom zTop).image
      (P.shift base) : Set V) ⊆ R := by
  simp only [PeriodicGraph.fourShiftTemplate, Finset.image_union, Finset.coe_union]
  exact Set.union_subset (Set.union_subset hleft hright) (Set.union_subset hbottom htop)

/-! ## E. Translated boundary grids of common squares -/

omit [Countable V] in
lemma boundaryGridBase_add
    (baseLeft baseBottom z : Site 2) :
    boundaryGridBase (baseLeft + z) (baseBottom + z) =
      boundaryGridBase baseLeft baseBottom + z := by
  funext i
  fin_cases i <;> simp [boundaryGridBase]

omit [Countable V] in
@[simp] lemma boundaryGridWidth_add
    (extent : Nat) (baseLeft baseRight z : Site 2) :
    boundaryGridWidth extent (baseLeft + z) (baseRight + z) =
      boundaryGridWidth extent baseLeft baseRight := by
  simp only [boundaryGridWidth, Pi.add_apply]
  congr 1
  omega

omit [Countable V] in
@[simp] lemma boundaryGridHeight_add
    (extent : Nat) (baseBottom baseTop z : Site 2) :
    boundaryGridHeight extent (baseBottom + z) (baseTop + z) =
      boundaryGridHeight extent baseBottom baseTop := by
  simp only [boundaryGridHeight, Pi.add_apply]
  congr 1
  omega

omit [Countable V] in
lemma PeriodicPlaneEmbedding.ConnectorReadyCommonSquareData.grid_subset_translated
    (E : PeriodicPlaneEmbedding P)
    {mu : Measure (ConfigSpace (Sym2 V))} {radius : Nat → Nat}
    (data : E.ConnectorReadyCommonSquareData mu radius)
    (n extentX extentY : Nat) (z : Site 2)
    (hposX : 0 < data.baseRight n 0 + (extentX : Int) -
      data.baseLeft n 0)
    (hposY : 0 < data.baseTop n 1 + (extentY : Int) -
      data.baseBottom n 1) :
    ∀ v : PreferenceGridVertex
        (boundaryGridWidth extentX (data.baseLeft n) (data.baseRight n))
        (boundaryGridHeight extentY (data.baseBottom n) (data.baseTop n)),
      P.shift (boundaryGridBase (data.baseLeft n + z) (data.baseBottom n + z) +
          preferenceGridSite v) ''
          (P.orbitBox (P.bufferedRadius (radius n)) : Set V) ⊆
        E.rectVertices
          (-(data.M n : Real) + z 0)
          ((data.M n + extentX : Nat) + (z 0 : Int))
          (-(data.M n : Real) + z 1)
          ((data.M n + extentY : Nat) + (z 1 : Int)) := by
  intro v x hx
  let base := boundaryGridBase (data.baseLeft n) (data.baseBottom n)
  have hgrid := E.preferenceGrid_translatedSet_subset_rect_of_commonSquare
    (data.M n) extentX extentY
    (data.baseLeft n) (data.baseRight n) (data.baseBottom n) (data.baseTop n)
    hposX hposY
    (P.orbitBox (P.bufferedRadius (radius n)) : Set V)
    (data.connectorLeft n) (data.connectorRight n)
    (data.connectorBottom n) (data.connectorTop n) v
  have hbase : boundaryGridBase (data.baseLeft n + z) (data.baseBottom n + z) =
      base + z := boundaryGridBase_add _ _ _
  rw [hbase] at hx
  obtain ⟨u, hu, rfl⟩ := hx
  rw [show base + z + preferenceGridSite v =
      (base + preferenceGridSite v) + z by abel, P.shift_add]
  have hu0 := hgrid ⟨u, hu, rfl⟩
  have hshift := (E.shift_mem_rectVertices z
    (-(data.M n : Real)) (data.M n + extentX : Real)
    (-(data.M n : Real)) (data.M n + extentY : Real)
    (P.shift (base + preferenceGridSite v) u)).2 hu0
  simpa only [Nat.cast_add, Int.cast_add, Int.cast_natCast] using hshift

omit [Countable V] in
lemma PeriodicPlaneEmbedding.ConnectorReadyCommonSquareData.grid_subset_translated_of_le
    (E : PeriodicPlaneEmbedding P)
    {mu : Measure (ConfigSpace (Sym2 V))} {radius : Nat → Nat}
    (data : E.ConnectorReadyCommonSquareData mu radius)
    (n extentX extentY smallRadius : Nat) (z : Site 2)
    (hsmall : smallRadius ≤ radius n)
    (hposX : 0 < data.baseRight n 0 + (extentX : Int) -
      data.baseLeft n 0)
    (hposY : 0 < data.baseTop n 1 + (extentY : Int) -
      data.baseBottom n 1) :
    ∀ v : PreferenceGridVertex
        (boundaryGridWidth extentX (data.baseLeft n) (data.baseRight n))
        (boundaryGridHeight extentY (data.baseBottom n) (data.baseTop n)),
      P.shift (boundaryGridBase (data.baseLeft n + z) (data.baseBottom n + z) +
          preferenceGridSite v) ''
          (P.orbitBox (P.bufferedRadius smallRadius) : Set V) ⊆
        E.rectVertices
          (-(data.M n : Real) + z 0)
          ((data.M n + extentX : Nat) + (z 0 : Int))
          (-(data.M n : Real) + z 1)
          ((data.M n + extentY : Nat) + (z 1 : Int)) := by
  intro v
  apply (Set.image_mono (fun u hu ↦
    P.orbitBox_mono (P.bufferedRadius_strictMono.monotone hsmall) hu)).trans
  exact data.grid_subset_translated E n extentX extentY z hposX hposY v

omit [Countable V] in
lemma PeriodicPlaneEmbedding.ConnectorReadyCommonSquareData.template_grid_subset_translated
    (E : PeriodicPlaneEmbedding P)
    {mu : Measure (ConfigSpace (Sym2 V))} {radius : Nat → Nat}
    (data : E.ConnectorReadyCommonSquareData mu radius)
    (n extentX extentY templateRadius : Nat) (z : Site 2)
    (htemplate : templateRadius ≤ radius n)
    (hposX : 0 < data.baseRight n 0 + (extentX : Int) -
      data.baseLeft n 0)
    (hposY : 0 < data.baseTop n 1 + (extentY : Int) -
      data.baseBottom n 1) :
    ∀ v : PreferenceGridVertex
        (boundaryGridWidth extentX (data.baseLeft n) (data.baseRight n))
        (boundaryGridHeight extentY (data.baseBottom n) (data.baseTop n)),
      P.shift (boundaryGridBase (data.baseLeft n + z) (data.baseBottom n + z) +
          preferenceGridSite v) '' (P.orbitBox templateRadius : Set V) ⊆
        E.rectVertices
          (-(data.M n : Real) + z 0)
          ((data.M n + extentX : Nat) + (z 0 : Int))
          (-(data.M n : Real) + z 1)
          ((data.M n + extentY : Nat) + (z 1 : Int)) := by
  intro v
  apply (Set.image_mono (fun u hu ↦
    P.orbitBox_mono (htemplate.trans (P.id_le_bufferedRadius _)) hu)).trans
  exact data.grid_subset_translated E n extentX extentY z hposX hposY v

end StatMech.FK.PeriodicPlanar
