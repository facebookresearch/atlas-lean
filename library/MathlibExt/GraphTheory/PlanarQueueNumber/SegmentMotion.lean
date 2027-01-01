/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.Planarity
public import Mathlib.Topology.UnitInterval
public import Mathlib.Analysis.Convex.Segment
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-! # Segment intersection under continuous motions of the four endpoints -/

namespace PlanarQueueNumber.Geometry

/-- **Signed double area.** The signed double area of the triangle with ordered vertices $a,b,c$.
-/
@[expose] public noncomputable def orient (a b c : ℝ × ℝ) : ℝ :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

private noncomputable def pointAt (a b : ℝ × ℝ) (t : unitInterval) : ℝ × ℝ :=
  (a.1 + t.val * (b.1 - a.1), a.2 + t.val * (b.2 - a.2))

private theorem pointAt_mem (a b : ℝ × ℝ) (t : unitInterval) :
    pointAt a b t ∈ SimpleGraph.Segment a b := ⟨t.val, t.property.1, t.property.2, rfl, rfl⟩

private theorem mem_iff_pointAt {p a b : ℝ × ℝ} :
    p ∈ SimpleGraph.Segment a b ↔ ∃ t : unitInterval, p = pointAt a b t := by
  constructor
  · rintro ⟨t, ht, ht', hx, hy⟩
    exact ⟨⟨t, ht, ht'⟩, Prod.ext hx hy⟩
  · rintro ⟨t, rfl⟩
    exact pointAt_mem ..

/-- **Closedness of segment contact.** In a continuous motion, times when the two closed segments
intersect form a closed set. -/
public theorem closed_segment_contact {X : Type*} [TopologicalSpace X] {a b c d : X → ℝ × ℝ}
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) (hd : Continuous d) :
    IsClosed {x | (SimpleGraph.Segment (a x) (b x) ∩ SimpleGraph.Segment (c x) (d x)).Nonempty} :=
      by
  let E : Set (X × (unitInterval × unitInterval)) :=
    {p | pointAt (a p.1) (b p.1) p.2.1 = pointAt (c p.1) (d p.1) p.2.2}
  have he : IsClosed E := by
    apply isClosed_eq <;> unfold pointAt <;> fun_prop
  convert! isClosedMap_fst_of_compactSpace _ he using 1
  ext x
  constructor
  · rintro ⟨p, hp, hq⟩
    obtain ⟨s, rfl⟩ := mem_iff_pointAt.mp hp
    obtain ⟨t, ht⟩ := mem_iff_pointAt.mp hq
    exact ⟨⟨x, s, t⟩, ht, rfl⟩
  · rintro ⟨⟨y, s, t⟩, heq, rfl⟩
    exact ⟨_, pointAt_mem _ _ s, mem_iff_pointAt.mpr ⟨t, heq⟩⟩

/-- **Affine segment of the drawing.** The closed segment in the graph drawing is the usual real
affine segment. -/
public theorem Faces.segment_eq_segment (a b : ℝ × ℝ) :
    SimpleGraph.Segment a b = segment ℝ a b := by
  ext p
  constructor
  · rintro ⟨t, ht0, ht1, h1, h2⟩
    refine ⟨1 - t, t, by linarith, ht0, by ring, Prod.ext ?_ ?_⟩
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, h1]; ring
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, h2]; ring
  · rintro ⟨u, v, hu, hv, huv, rfl⟩
    have hu' : u = 1 - v := by linarith
    refine ⟨v, hv, by linarith, ?_, ?_⟩
    · simp only [hu', Prod.fst_add, Prod.smul_fst, smul_eq_mul]; ring
    · simp only [hu', Prod.snd_add, Prod.smul_snd, smul_eq_mul]; ring

/-- **Reversal of a segment.** Reversing a segment leaves its set of points unchanged. -/
public theorem segment_rev (a b : ℝ × ℝ) : SimpleGraph.Segment a b = SimpleGraph.Segment b a := by
  rw [Faces.segment_eq_segment, Faces.segment_eq_segment, segment_symm]

/-- **Intersection of two sides.** Two sides of a triangle with nonzero area meet only at their
shared starting point. -/
public theorem eq_start_of_mem_two_sides {a b c p : ℝ × ℝ} (h : orient a b c ≠ 0)
    (hp : p ∈ SimpleGraph.Segment a b) (hq : p ∈ SimpleGraph.Segment a c) : p = a := by
  obtain ⟨s, _, _, hx, hy⟩ := hp
  obtain ⟨t, _, _, hx', hy'⟩ := hq
  have hz : s * orient a b c = 0 := by
    unfold orient
    linear_combination (c.2 - a.2) * (hx' - hx) - (c.1 - a.1) * (hy' - hy)
  have hs := (mul_eq_zero.mp hz).resolve_right h
  exact Prod.ext (by simpa [hs] using hx) (by simpa [hs] using hy)

end PlanarQueueNumber.Geometry
