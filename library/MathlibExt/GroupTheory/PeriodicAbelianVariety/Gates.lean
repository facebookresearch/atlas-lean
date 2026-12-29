/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PeriodicAbelianVariety.Uniform
public import MathlibExt.GroupTheory.PeriodicAbelianVariety.Preferred
import Mathlib.Tactic.Linarith

/-! # Large projection distances along a base interval -/

namespace MathlibExt.GroupTheory.PeriodicAbelianVariety.Internal.Mesh

open Metric Node

variable {X I : Type} [MetricSpace X] (M : Mesh X I)

/-- Nearest vertex on one of the specified subsets. -/
@[expose] public noncomputable def gate (i : I) (x : X) : X :=
  (exists_foot M.vertex (M.inhabited i) x).choose

/-- The gate satisfies the minimality property. -/
public theorem foot (i : I) (x : X) : Foot (M.Y i) x (M.gate i x) :=
  (exists_foot M.vertex (M.inhabited i) x).choose_spec

/-- Distance between the two gates on the given subset. -/
@[expose] public noncomputable def gap (i : I) (x y : X) : ℝ := dist (M.gate i x) (M.gate i y)

/-- The gap is symmetric. -/
public theorem gap_comm (i : I) (x y : X) : M.gap i x y = M.gap i y x := dist_comm _ _

/-- The gap satisfies the triangle inequality. -/
public theorem gap_triangle (i : I) (x y z : X) : M.gap i x z ≤ M.gap i x y + M.gap i y z :=
  dist_triangle _ _ _

variable {M} {i j : I} {x y z u : X} {a b c : M.Node}

/-- A vertex of a subset projects to itself. -/
public theorem gate_eq (hx : x ∈ M.Y i) : M.gate i x = x := by
  exact (dist_le_zero.mp (((M.foot i x).2 x hx).trans_eq (dist_self x))).symm

/-- The shadow of a tagged vertex belongs to its subset. -/
public theorem on_set (ha : tag a = some i) : shadow a ∈ M.Y i := (of_tag ha).choose

/-- A tag makes its own projection exact. -/
public theorem gate_tag (ha : tag a = some i) : M.gate i (shadow a) = shadow a :=
  gate_eq (on_set ha)

/-- An endpoint has a long projection to the subset, or is already in its cone. -/
@[expose] public def Far (i : I) (a : M.Node) (u : X) : Prop :=
  tag a = some i ∨ 1000000000 < M.gap i (shadow a) u

/-- Activity means that an endpoint carries this tag or the projected gap exceeds
`1000000000`. -/
@[expose] public def Active (i : I) (a b : M.Node) : Prop :=
  tag a = some i ∨ tag b = some i ∨ 1000000000 < M.gap i (shadow a) (shadow b)

/-- Both endpoints are far from the base vertex in the given direction. -/
@[expose] public def Deep (i : I) (a b : M.Node) (u : X) : Prop := Far i a u ∧ Far i b u

/-- A base vertex that is not deep in any direction. -/
@[expose] public def Visible (a b : M.Node) (u : X) : Prop := ∀ i, ¬ Deep i a b u

/-- Excursions are independent of the ordering of the two endpoints. -/
public theorem Active.symm (h : Active i a b) : Active i b a := by
  rcases h with h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr (by rwa [gap_comm]))

/-- Visibility is symmetric. -/
public theorem Visible.symm (h : Visible a b u) : Visible b a u :=
  fun k e => h k ⟨e.2, e.1⟩

/-- Under `Geometry M`, the gap exceeds base distance by at most `63000`. -/
public theorem gap_bound (h : Geometry M) (i : I) (x y : X) : M.gap i x y ≤ dist x y + 63000 :=
  (M.foot _ _).bound (M.foot _ _) M.vertex h.hyperbolic (h.thick i)

/-- Under `Geometry M`, a gap of at least `40000` gives an excess of at most `63000` via the
two gates. -/
public theorem via_gates (h : Geometry M) (hg : 40000 ≤ M.gap i x y) :
    dist x (M.gate i x) + M.gap i x y + dist y (M.gate i y) ≤ dist x y + 63000 := by
  rw [dist_comm y (M.gate i y)]
  exact (M.foot _ _).chord (M.foot _ _) M.vertex h.hyperbolic (h.thick i) hg

private theorem Far.via (h : Geometry M) (hu : Far i a u) :
    dist (shadow a) (M.gate i (shadow a)) + M.gap i (shadow a) u + dist u (M.gate i u) ≤
      dist (shadow a) u + 63000 := by
  rcases hu with hu | hu
  · have H := (M.foot i u).angle M.vertex h.hyperbolic (h.thick i) (on_set hu)
    rw [gap, gate_tag hu, dist_self, dist_comm (shadow a) (M.gate i u), dist_comm (shadow a) u]
    linarith
  exact via_gates h (by linarith)

/-- Under `Geometry M`, a deep point between the endpoint shadows lies near the subset and
forces activity. -/
public theorem Deep.controls (h : Geometry M) (hu : Deep i a b u)
    (he : dist (shadow a) u + dist u (shadow b) = dist (shadow a) (shadow b)) :
    dist u (M.gate i u) ≤ 63000 ∧ Active i a b := by
  have h₁ := hu.1.via h
  have h₂ := hu.2.via h
  rw [dist_comm (shadow b) u] at h₂
  have h₃ : dist (shadow a) (shadow b) ≤ dist (shadow a) (M.gate i (shadow a)) +
      M.gap i (shadow a) (shadow b) + dist (shadow b) (M.gate i (shadow b)) := by
    rw [gap, dist_comm (shadow b) (M.gate i (shadow b))]
    exact dist_triangle4 _ _ _ _
  have h₄ := M.gap_triangle i (shadow a) u (shadow b)
  rw [M.gap_comm i u (shadow b)] at h₄
  constructor
  · linarith
  · rcases hu with ⟨h₅ | h₅, h₆ | h₆⟩
    · exact Or.inl h₅
    · exact Or.inl h₅
    · exact Or.inr (Or.inl h₆)
    · exact Or.inr (Or.inr (by linarith [dist_nonneg (x := u) (y := M.gate i u)]))

private theorem nearby (h : Geometry M) (hi : dist u (M.gate i u) ≤ 200000) (hne : i ≠ j)
    (x : X) : M.gap j u (M.gate i x) ≤ 9000000 := by
  have H : M.gap j (M.gate i u) (M.gate i x) ≤ 8000000 :=
    h.separate i j hne (M.foot _ _).1 (M.foot _ _).1 (M.foot _ _) (M.foot _ _)
  linarith [M.gap_triangle j u (M.gate i u) (M.gate i x), gap_bound h j u (M.gate i u)]

private theorem closer (h : Geometry M) (hi : dist u (M.gate i u) ≤ 200000) (hne : i ≠ j)
    (hx : 100000000 < M.gap j x u) : dist x (M.gate j x) < dist x (M.gate i x) := by
  have H := nearby h hi hne x
  have e := M.gap_triangle j x (M.gate i x) u
  rw [M.gap_comm j (M.gate i x) u] at e
  have he : 40000 ≤ M.gap j x (M.gate i x) := by linarith
  linarith [via_gates h he, dist_nonneg (x := M.gate i x) (y := M.gate j (M.gate i x))]

/-- Under `Geometry M`, uniqueness of an index with the stated gate proximity and tag or
large-gap condition for the same endpoint. -/
public theorem unique_direction (h : Geometry M) (hi : dist u (M.gate i u) ≤ 200000)
    (hj : dist u (M.gate j u) ≤ 200000)
    (ha : tag a = some i ∨ 100000000 < M.gap i (shadow a) u)
    (hb : tag a = some j ∨ 100000000 < M.gap j (shadow a) u) : i = j := by
  by_contra hn
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact hn (Option.some.inj (ha.symm.trans hb))
  · have H := nearby h hi hn (shadow a)
    rw [gate_tag ha, gap_comm] at H
    linarith
  · have H := nearby h hj (Ne.symm hn) (shadow a)
    rw [gate_tag hb, gap_comm] at H
    linarith
  · exact lt_asymm (closer h hi hn hb) (closer h hj (Ne.symm hn) ha)

end MathlibExt.GroupTheory.PeriodicAbelianVariety.Internal.Mesh
