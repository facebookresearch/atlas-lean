/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GraphTheory.PlanarQueueNumber.FaceCoverage
public import MathlibExt.GraphTheory.PlanarQueueNumber.DualCuts
public import Mathlib.Combinatorics.SimpleGraph.Dart
import Mathlib.Data.Fintype.Powerset
import Mathlib.Analysis.Convex.Topology

/-! # The two incident faces of a directed edge -/

namespace PlanarQueueNumber.Geometry.Faces

open Set SimpleGraph

/-- **Triangular cell.** An empty face indexed by its unordered set of three vertex labels, so
cyclic presentations of the same triangle have the same index. -/
public abbrev Cell {V : Type*} [DecidableEq V] (G : SimpleGraph V) (f : V → ℝ × ℝ) :=
  {s : Finset V // ∃ a b c, EmptyTri f G a b c ∧ s = {a,b,c}}

/-- **Cell of an oriented face.** The face index of a positively oriented empty triangular face. -/
@[expose] public def cellOf {V : Type*} [DecidableEq V] {f : V → ℝ × ℝ} {G : SimpleGraph V}
    {a b c : V} (h : EmptyTri f G a b c) : Cell G f := ⟨{a,b,c},a,b,c,h,rfl⟩

-- Cyclically permuting the corners does not change the face index.
public theorem cellOf_cyclic {V : Type*} [DecidableEq V] {f : V → ℝ × ℝ} {G : SimpleGraph V}
    {a b c : V} (h : EmptyTri f G a b c) : cellOf h.cyclic = cellOf h := by
  apply Subtype.ext
  ext x
  simp only [cellOf, Finset.mem_insert, Finset.mem_singleton]
  tauto

/-- **Geometric carrier.** The union of the selected closed triangles. -/
@[expose] public def carrier {V : Type*} [DecidableEq V] {G : SimpleGraph V} {f : V → ℝ × ℝ}
    (S : Set (Cell G f)) : Set (ℝ × ℝ) := ⋃ t ∈ S, convexHull ℝ (f '' (t.val : Set V))

/-- **Membership in the carrier.** A point belongs to the carrier exactly when it lies in the
triangle spanned by the three corners of some selected face. -/
public theorem mem_carrier_iff {V : Type*} [DecidableEq V] {G : SimpleGraph V} {f : V → ℝ × ℝ}
    {S : Set (Cell G f)} {p : ℝ × ℝ} : p ∈ carrier S ↔
    ∃ a b c, ∃ h : EmptyTri f G a b c, cellOf h ∈ S ∧ p ∈ convexHull ℝ {f a,f b,f c} := by
  simp only [carrier, mem_iUnion, exists_prop]
  constructor
  · rintro ⟨⟨s,a,b,c,h,rfl⟩,hs,hp⟩
    exact ⟨a,b,c,h,hs,by simpa using hp⟩
  · rintro ⟨a,b,c,h,hs,hp⟩
    exact ⟨cellOf h,hs,by simpa [cellOf] using hp⟩

/-- **Compactness of the finite carrier.** When the vertex set is finite, the carrier is a finite
union of closed triangles. It is compact and therefore closed in the plane. -/
public theorem isCompact_carrier {V : Type*} [Finite V] [DecidableEq V] {G : SimpleGraph V}
    {f : V → ℝ × ℝ} (S : Set (Cell G f)) : IsCompact (carrier S) := by
  classical
  let vertices : Fintype V := Fintype.ofFinite V
  have finiteCells : Finite (Cell G f) := Finite.of_injective Subtype.val Subtype.val_injective
  exact S.toFinite.isCompact_biUnion (fun t _ => (t.val.finite_toSet.image f).isCompact_convexHull
    ℝ)

/-- **Left face.** Choose an empty triangular face to the left of the directed edge from $a$ to
$b$ if one exists; otherwise return the exterior. In a separated drawing in general position,
such a triangle is unique whenever it exists. -/
@[expose] public noncomputable def leftOf {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (f : V → ℝ × ℝ) (a b : V) : Option (Cell G f) := by
  classical
  exact if h : ∃ c, EmptyTri f G a b c then some (cellOf h.choose_spec) else none

-- In a separated general-position drawing, an empty triangle on the left is the selected face.
public theorem leftOf_eq_some {V : Type*} [DecidableEq V] {G : SimpleGraph V} {f : V → ℝ × ℝ}
    (hs : Separated G f) (hgp : GeneralPosition f) {a b c : V} (h : EmptyTri f G a b c) :
    leftOf G f a b = some (cellOf h) := by
  classical
  have hex : ∃ z, EmptyTri f G a b z := ⟨c,h⟩
  simp only [leftOf, dite_eq_left hex, Option.some.injEq]
  have e := leftCandidate_unique hs hgp.2 (emptyTri_iff_leftCandidate.mp hex.choose_spec)
    (emptyTri_iff_leftCandidate.mp h)
  apply Subtype.ext
  change ({a,b,hex.choose} : Finset V) = {a,b,c}
  rw [e]

-- A non-exterior result of the left-face function comes from a triangle with the specified base.
public theorem triangle_of_leftOf_some {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {f : V → ℝ × ℝ}
    {a b : V} {t : Cell G f} (ht : leftOf G f a b = some t) :
    ∃ c, ∃ h : EmptyTri f G a b c, cellOf h = t := by
  classical
  unfold leftOf at ht
  split at ht
  next h => exact ⟨_,h.choose_spec,Option.some.inj ht⟩
  next => contradiction

/-- **Left incidence.** The left face of a directed edge in the dual, with an extra node for the
exterior. -/
@[expose] public noncomputable def dartLeft {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (f : V → ℝ × ℝ) (d : G.Dart) := leftOf G f d.fst d.snd

/-- **Right incidence.** The right face of a dart, including the exterior. -/
@[expose] public noncomputable def dartRight {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (f : V → ℝ × ℝ) (d : G.Dart) := leftOf G f d.snd d.fst

end PlanarQueueNumber.Geometry.Faces
