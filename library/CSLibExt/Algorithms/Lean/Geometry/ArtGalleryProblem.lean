/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.Complexity
public import MathlibExt.Computability.SemialgebraicInstance
public import MathlibExt.Geometry.PolygonTriangulation
public import Mathlib.Analysis.Convex.Between
public import Mathlib.Analysis.Convex.Visible
public import Mathlib.Data.Set.Card

/-!
# The art gallery problem

A polygon is a polygon region `P` of a simple polygon, a compact set with nonempty interior whose
frontier is the union of the polygon's edges (`IsPolygonRegion`). Two points of `P` see each
other when no point outside `P` lies strictly between them, that is, when they are visible to
each other through the complement of `P` (Mathlib's `IsVisible`). The guard sets of `P` are the
subsets of `P` from whose points every point of `P` is seen, and the optimal ones have the least
number of points among them.

The art gallery problem asks, for a polygon whose corners have rational coordinates and an
integer `g`, whether some guard set of the polygon has exactly `g` points. An instance is the list
of the corners in order along the boundary followed by `g`. It is encoded with the repository's
canonical `MetaMathlibExt.BitstringEncoding`: each rational coordinate as its numerator (a sign
bit and the binary absolute value) and its denominator in binary, and `g` as a sign bit and its
binary absolute value, the list and pair framing being that of the generic instances. The size
of an instance is its number of bits. Bitstrings that decode to no instance, and instances whose
corners do not bound a polygon region, are no-instances.

## Main definitions

* `Cslib.Algorithms.Lean.Geometry.ArtGallery.SeeEachOther`: two points see each other in `P`.
* `Cslib.Algorithms.Lean.Geometry.ArtGallery.IsGuardSet`: guard sets.
* `Cslib.Algorithms.Lean.Geometry.ArtGallery.IsOptimalGuardSet`: optimal guard sets.
* `Cslib.Algorithms.Lean.Geometry.ArtGallery.Instance`: instances of the art gallery problem.
* `Cslib.Algorithms.Lean.Geometry.ArtGallery.Instance.IsYes`: yes-instances.
* `Cslib.Algorithms.Lean.Geometry.ArtGallery.Instance.size`: the number of bits of an instance.
* `Cslib.Algorithms.Lean.Geometry.ArtGallery.artGalleryDec`: the art gallery decision problem.

## Implementation notes

The polygon region of a simple polygon is unique by the Jordan curve theorem for polygons, which
is not used here: a yes-instance asks for some polygon region of its corners with a guard set of
`g` points. The source likewise takes a polygon to be a closed curve made of finitely many segments
together with the region it encloses (§1.1, p. 4).

The decoder of rational coordinates accepts only fractions in lowest terms with a positive
denominator, so a bitstring that writes a coordinate with a non-reduced numerator/denominator pair
or a zero denominator, such as `2/4`, decodes to no instance and is rejected.

## References

* [M. Abrahamsen, A. Adamaszek and T. Miltzow, *The art gallery problem is ∃ℝ-complete*
  (§1.1, p. 4; §2, p. 8)][abrahamsen2018artgallery]; the refereed versions in STOC 2018 and
  Journal of the ACM 69(1) (2022) (not read; unverified).
-/

public section

namespace Cslib.Algorithms.Lean.Geometry.ArtGallery

open MathlibExt.Geometry.SegmentVisibilityShared MathlibExt.Geometry.PolygonTriangulation

/-- **Seeing each other.** Two points `p` and `q` see each other in a set `P` of the plane when no
point outside `P` lies strictly between them: they are visible to each other through the
complement of `P`. For `p, q ∈ P` this says that the closed segment between them lies in `P`
(`seeEachOther_iff_segment_subset`).

Source: [M. Abrahamsen, A. Adamaszek and T. Miltzow, *The art gallery problem is ∃ℝ-complete*
(§1.1, p. 4)][abrahamsen2018artgallery]. -/
def SeeEachOther (P : Set (ℝ × ℝ)) (p q : ℝ × ℝ) : Prop :=
  IsVisible ℝ Pᶜ p q

/-- **Guard sets.** `G` is a guard set of `P`, whose points are called guards, when `G ⊆ P` and
every point of `P` sees some point of `G` in `P`.

Source: [M. Abrahamsen, A. Adamaszek and T. Miltzow, *The art gallery problem is ∃ℝ-complete*
(§1.1, p. 4)][abrahamsen2018artgallery]. -/
def IsGuardSet (P G : Set (ℝ × ℝ)) : Prop :=
  G ⊆ P ∧ ∀ p ∈ P, ∃ g ∈ G, SeeEachOther P p g

/-- **Optimal guard sets.** `IsOptimalGuardSet P G` holds when `G` guards `P` and no guard set of
`P` is smaller: every `G'` with `IsGuardSet P G'` has `G.encard ≤ G'.encard`. Sizes are
cardinalities in `ℕ∞`, so infinite guard sets are allowed.

Source: [M. Abrahamsen, A. Adamaszek and T. Miltzow, *The art gallery problem is ∃ℝ-complete*
(§1.1, p. 4)][abrahamsen2018artgallery]. -/
def IsOptimalGuardSet (P G : Set (ℝ × ℝ)) : Prop :=
  IsGuardSet P G ∧ ∀ G', IsGuardSet P G' → G.encard ≤ G'.encard

/-- **Instances of the art gallery problem.** The list of the corners of a polygon, in order along
its boundary, each corner a pair of rational coordinates, followed by an integer `g`.

Source: [M. Abrahamsen, A. Adamaszek and T. Miltzow, *The art gallery problem is ∃ℝ-complete*
(§1.1, p. 4; §2, p. 8)][abrahamsen2018artgallery]. -/
abbrev Instance : Type :=
  List (ℚ × ℚ) × ℤ

namespace Instance

/-- **The corners of an instance.** The `k`-th corner of the instance, as a point of the real
plane. -/
def corner (x : Instance) (k : Fin x.1.length) : ℝ × ℝ :=
  (((x.1.get k).1 : ℝ), ((x.1.get k).2 : ℝ))

/-- **Yes-instances of the art gallery problem.** An instance is a yes-instance when its corners,
in the listed order, are the vertices of a simple polygon with a polygon region `P`, and some
guard set of `P` has exactly `g` points.

Source: [M. Abrahamsen, A. Adamaszek and T. Miltzow, *The art gallery problem is ∃ℝ-complete*
(§1.1, p. 4)][abrahamsen2018artgallery]. -/
def IsYes (x : Instance) : Prop :=
  ∃ P : Set (ℝ × ℝ), IsPolygonRegion x.corner P ∧
    ∃ G : Set (ℝ × ℝ), IsGuardSet P G ∧ G.Finite ∧ (G.ncard : ℤ) = x.2

/-- **Size of an instance.** The number of bits of the instance's encoding.

Source: [M. Abrahamsen, A. Adamaszek and T. Miltzow, *The art gallery problem is ∃ℝ-complete*
(§2, p. 8)][abrahamsen2018artgallery]. -/
def size (x : Instance) : ℕ :=
  (MetaMathlibExt.BitstringEncoding.bitEncode x).length

end Instance

open Classical in
/-- **The art gallery problem.** The decision problem that accepts a bitstring when it decodes,
under the canonical bitstring encoding of instances, to a yes-instance, and rejects it otherwise;
in particular it rejects every bitstring that decodes to no instance.

Source: [M. Abrahamsen, A. Adamaszek and T. Miltzow, *The art gallery problem is ∃ℝ-complete*
(§1.1, p. 4; §2, p. 8)][abrahamsen2018artgallery]. -/
noncomputable def artGalleryDec : MetaMathlibExt.ComplexityTheory.DecisionProblem := fun w =>
  match MetaMathlibExt.BitstringEncoding.bitDecode (α := Instance) w with
  | some x => decide x.IsYes
  | none => false

/-- **Unfolding guard sets.** `G` is a guard set of `P` exactly when `G ⊆ P` and every point of
`P` sees some point of `G` in `P`. -/
theorem isGuardSet_iff (P G : Set (ℝ × ℝ)) :
    IsGuardSet P G ↔ G ⊆ P ∧ ∀ p ∈ P, ∃ g ∈ G, SeeEachOther P p g :=
  Iff.rfl

/-- **Unfolding seeing each other.** Two points see each other in `P` exactly when no point
outside `P` lies strictly between them. -/
theorem seeEachOther_iff (P : Set (ℝ × ℝ)) (p q : ℝ × ℝ) :
    SeeEachOther P p q ↔ ∀ ⦃z⦄, z ∉ P → ¬ Sbtw ℝ p z q :=
  Iff.rfl

/-- **Seeing each other along a segment.** For `p, q ∈ P`, `SeeEachOther P p q` holds exactly
when the closed segment between `p` and `q` lies in `P`.

Source: [M. Abrahamsen, A. Adamaszek and T. Miltzow, *The art gallery problem is ∃ℝ-complete*
(§1.1, p. 4)][abrahamsen2018artgallery], whose definition of visibility is this segment
condition; its equivalence with `SeeEachOther` is derived here. -/
theorem seeEachOther_iff_segment_subset {P : Set (ℝ × ℝ)} {p q : ℝ × ℝ} (hp : p ∈ P)
    (hq : q ∈ P) : SeeEachOther P p q ↔ segment ℝ p q ⊆ P := by
  constructor
  · intro h z hz
    by_contra hzP
    by_cases hzp : z = p
    · exact hzP (hzp ▸ hp)
    by_cases hzq : z = q
    · exact hzP (hzq ▸ hq)
    exact h hzP ⟨mem_segment_iff_wbtw.1 hz, hzp, hzq⟩
  · intro h z hzP hsbtw
    exact hzP (h (mem_segment_iff_wbtw.2 hsbtw.wbtw))

/-- **Unfolding optimal guard sets.** `IsOptimalGuardSet P G` holds exactly when `G` guards `P`
and `G.encard ≤ G'.encard` for every `G'` with `IsGuardSet P G'`. -/
theorem isOptimalGuardSet_iff (P G : Set (ℝ × ℝ)) :
    IsOptimalGuardSet P G ↔ IsGuardSet P G ∧ ∀ G', IsGuardSet P G' → G.encard ≤ G'.encard :=
  Iff.rfl

/-- **Unfolding yes-instances.** An instance is a yes-instance exactly when some polygon region of
its corners has a finite guard set with `g` points. -/
theorem Instance.isYes_iff (x : Instance) :
    x.IsYes ↔ ∃ P : Set (ℝ × ℝ), IsPolygonRegion x.corner P ∧
      ∃ G : Set (ℝ × ℝ), IsGuardSet P G ∧ G.Finite ∧ (G.ncard : ℤ) = x.2 :=
  Iff.rfl

/-- **The decision problem on encoded instances.** The art gallery problem accepts the encoding of
an instance exactly when the instance is a yes-instance. -/
theorem artGalleryDec_bitEncode (x : Instance) :
    artGalleryDec (MetaMathlibExt.BitstringEncoding.bitEncode x) = true ↔ x.IsYes := by
  classical
  simp [artGalleryDec, MetaMathlibExt.BitstringEncoding.bitDecode_bitEncode]

end Cslib.Algorithms.Lean.Geometry.ArtGallery
