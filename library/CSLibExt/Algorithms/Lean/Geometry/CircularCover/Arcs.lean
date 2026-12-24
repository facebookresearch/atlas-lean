/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Order.Interval.FiniteCoverProbes
public import Mathlib.Topology.Instances.AddCircle.Defs
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Finset.Union

/-!
# Indexed closed arcs and exact coverage of the additive circle

Coordinates are fractions of a whole turn. A proper arc starts at its first coordinate
and proceeds in the increasing direction to its last, crossing zero if necessary. Equal
endpoints denote a singleton; a separate constructor denotes a whole turn. Coverage is
of every point of `AddCircle (1 : ℝ)`, not merely the finite set of input endpoints.
-/

@[expose] public section
namespace Cslib.Algorithms.Lean.CircularCover
open Finset

/-- **A supplied rational circular arc.** Orientation is positive in a unit-period
coordinate. Keeping a separate whole-circle case distinguishes it from a point arc.

Source: deterministic finite input model defined here. -/
inductive Arc where
  /-- **Increasing-direction closed arc**, possibly passing through zero.

Source: endpoint convention here. -/
  | span (a b : ℚ)
  /-- **The entire circle in one purchase.**

Source: full-turn convention here. -/
  | whole
  deriving DecidableEq, Repr, Inhabited

/-- **Start coordinate of an arc**, zero for the special whole-circle constructor.

Source: coordinate convention here. -/
def Arc.start : Arc → ℚ | .span a _ => a | .whole => 0

/-- **End coordinate used in the cut representation**, one for the whole circle.

Source: coordinate convention here. -/
def Arc.stop : Arc → ℚ | .span _ b => b | .whole => 1

/-- **Whether the arc uses a prefix and suffix of the cut circle.** A span ending at
zero after starting later counts as a seam arc even if its prefix has zero length.

Source: cut representation defined here. -/
def Arc.seam : Arc → Bool | .span a b => decide (b<a) | .whole => true

/-- **Input validity.** Both endpoints of a supplied span are in the canonical chart
`[0,1)`. The separate whole-circle arc requires no endpoint checks.

Source: coordinate domain of the solver. -/
def Arc.valid : Arc → Bool | .span a b => decide (0 ≤ a ∧ a < 1 ∧ 0 ≤ b ∧ b < 1) | .whole => true

/-- **Closed pieces after cutting at zero.** A seam arc becomes two closed intervals.
Coordinate `1` is the limiting end of the chart, not a second vertex on the circle.

Source: exact interval decomposition defined here. -/
def Arc.pieces (a : Arc) : Finset (ℚ × ℚ) :=
  if a.seam then {(0,a.stop),(a.start,1)} else {(a.start,a.stop)}

/-- **Circle region read from the canonical chart.** A point belongs when its unique
representative in `[0,1)` is in a closed piece. For valid coordinates this is the closed arc,
including its endpoints. This function does not normalize or reject malformed spans.

Source: definition here using Mathlib's `AddCircle.equivIco`. -/
noncomputable def Arc.region (a : Arc) : Set (AddCircle (1 : ℝ)) := {z |
  let x := (AddCircle.equivIco (1 : ℝ) 0 z).val
  ∃ p ∈ a.pieces, (p.1 : ℝ) ≤ x ∧ x ≤ (p.2 : ℝ)}

/-- **Membership in the elementary cell starting at a rational probe.** The right end
is strict. This is a right-neighborhood test for probe coordinates in `[0,1)`, not closed
point-membership or a check that the probe lies in the chart.

Source: half-open test used in the finite breakpoint criterion proved here. -/
def Arc.ahead (a : Arc) (x : ℚ) : Prop :=
  if a.seam then x < a.stop ∨ a.start ≤ x else a.start ≤ x ∧ x < a.stop

variable {ι : Type*} [Fintype ι]

/-- **Endpoint compression for a whole catalog.** Zero, one, and both endpoints of
every arc form one grid that can be reused for every subfamily and every price vector.

Source: finite grid construction here. -/
def grid (A : ι → Arc) : Finset ℚ := {0,1} ∪ (univ.image fun i => (A i).start) ∪
  (univ.image fun i => (A i).stop)

/-- **Finite test equivalent to covering the entire real circle.** A chosen ID must
extend right at every grid point before one. This avoids the false positive from
checking only membership of covered endpoints on opposite sides of an uncovered gap.

Source: derived here from `FiniteIntervalCover.closed_iff_probes` and the unit-circle chart. -/
theorem covered_iff (A : ι → Arc) (S : Finset ι) :
    (∀ z : AddCircle (1 : ℝ), ∃ i ∈ S, z ∈ (A i).region) ↔
      ∀ u ∈ grid A, 0 ≤ u → u < 1 → ∃ i ∈ S, (A i).ahead u := by
  classical
  let P := S.biUnion (fun i => (A i).pieces)
  have zero : (0 : ℚ) ∈ grid A := by simp [grid]
  have one : (1 : ℚ) ∈ grid A := by simp [grid]
  have bounds (q) (hq : q ∈ P) : q.1 ∈ grid A ∧ q.2 ∈ grid A := by
    obtain ⟨i,_,m⟩ := mem_biUnion.mp hq
    have s : (A i).start ∈ grid A := by simp [grid]
    have t : (A i).stop ∈ grid A := by simp [grid]
    unfold Arc.pieces at m; split at m
    · rcases mem_insert.mp m with rfl|m
      · exact ⟨zero,t⟩
      · obtain rfl := mem_singleton.mp m; exact ⟨s,one⟩
    · obtain rfl := mem_singleton.mp m; exact ⟨s,t⟩
  have chart : (∀ z : AddCircle (1 : ℝ), ∃ i ∈ S, z ∈ (A i).region) ↔
      ∀ x : ℝ, (0:ℝ) ≤ x → x < 1 → ∃ q ∈ P, (q.1 : ℝ) ≤ x ∧ x ≤ (q.2 : ℝ) := by
    constructor
    · intro all x lo hi; let p : Set.Ico (0:ℝ) (0+1) := ⟨x,lo,by simpa using hi⟩
      obtain ⟨i,h,m⟩ := all ((AddCircle.equivIco (1:ℝ) 0).symm p)
      change ∃ q ∈ (A i).pieces, _ at m; obtain ⟨q,hq,ok⟩ := m
      exact ⟨q,mem_biUnion.mpr ⟨i,h,hq⟩,by simpa [p] using ok⟩
    · intro all z; let p := AddCircle.equivIco (1:ℝ) 0 z
      obtain ⟨q,m,ok⟩ := all p.val p.property.1 (by simpa using p.property.2)
      obtain ⟨i,h,hq⟩ := mem_biUnion.mp m; exact ⟨i,h,q,hq,ok⟩
  have cmp := FiniteIntervalCover.closed_iff_probes 0 1 _ _ zero one bounds
  simp only [Rat.cast_zero,Rat.cast_one] at cmp; rw [chart,cmp]
  unfold FiniteIntervalCover.Pass; apply forall_congr'; intro u; apply forall_congr'; intro _
  apply forall_congr'; intro lo; apply forall_congr'; intro hi
  simp only [P,mem_biUnion]; constructor
  · rintro ⟨q,⟨i,m,hq⟩,l,r⟩; refine ⟨i,m,?_⟩; unfold Arc.pieces at hq; unfold Arc.ahead
    split <;> rename_i eq
    · rw [ite_eq_left eq] at hq; rcases mem_insert.mp hq with rfl|h
      · exact .inl r
      · obtain rfl := mem_singleton.mp h; exact .inr l
    · rw [ite_eq_right eq] at hq; obtain rfl := mem_singleton.mp hq; exact ⟨l,r⟩
  · rintro ⟨i,m,h⟩; unfold Arc.ahead at h; unfold Arc.pieces; split at h <;> rename_i eq
    · rcases h with lt|le
      · exact ⟨_,⟨i,m,by rw [ite_eq_left eq]; exact mem_insert_self ..⟩,lo,lt⟩
      · exact ⟨_,⟨i,m,by rw [ite_eq_left eq]; exact mem_insert_of_mem (mem_singleton_self _)⟩,le,hi⟩
    · exact ⟨_,⟨i,m,by rw [ite_eq_right eq]; exact mem_singleton_self _⟩,h⟩

end Cslib.Algorithms.Lean.CircularCover
