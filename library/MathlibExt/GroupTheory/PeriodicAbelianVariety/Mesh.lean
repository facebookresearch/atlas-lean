/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PeriodicAbelianVariety.Steps
import Mathlib.Tactic.Linarith

/-! # Truncated cones over subsets of an integral metric space -/

namespace MathlibExt.GroupTheory.PeriodicAbelianVariety.Internal

/-- A vertex metric with a family of nonempty subsets and a common truncation depth. -/
public structure Mesh (X I : Type) [MetricSpace X] where
  /-- Subsets of the base over which the cones are built. -/
  Y : I → Set X
  /-- Number of positive levels below the peak. -/
  depth : ℕ
  /-- The base has integral distances and integer cuts. -/
  vertex : VertexMetric X
  /-- Each indexed subset is nonempty. -/
  inhabited (i : I) : (Y i).Nonempty

namespace Mesh

variable {X I : Type} [MetricSpace X] (M : Mesh X I)

/-- The vertex set, with the base identified at height zero and one peak per subset. -/
public inductive Node where
  /-- A base vertex has height zero. -/
  | ground (x : X)
  /-- A vertex on the column over `x` in cone `i` has height `j + 1` below the peak. -/
  | col (i : I) (x : X) (hx : x ∈ M.Y i) (j : ℕ) (hj : j < M.depth)
  /-- Each index gives a peak vertex. -/
  | peak (i : I)

open Node

variable {M}

/-- Height counted in vertical edges. -/
@[expose] public def height : M.Node → ℕ
  | ground _ => 0
  | col _ _ _ j _ => j+1
  | peak _ => M.depth + 1

/-- Which cone contains a vertex above the base. -/
@[expose] public def tag : M.Node → Option I
  | ground _ => none
  | col i _ _ _ _ => some i
  | peak i => some i

/-- The vertex under a column, arbitrarily chosen for a peak. -/
@[expose] public noncomputable def shadow : M.Node → X
  | ground x => x
  | col _ x _ _ _ => x
  | peak i => (M.inhabited i).choose

/-- A vertex on a given column, clamped at the peak. -/
@[expose] public def post (i : I) (x : X) (hx : x ∈ M.Y i) : ℕ → M.Node
  | 0 => ground x
  | n+1 => if h : n < M.depth then col i x hx n h else peak i

/-- The oriented edges used to generate the graph. -/
public inductive Step : M.Node → M.Node → Prop where
  /-- A base step joins ground vertices at base distance at most one. -/
  | base {x y : X} : dist x y ≤ 1 → Step (ground x) (ground y)
  /-- A vertical step goes up one level along a column, at most to the peak. -/
  | up {i : I} {x : X} (hx : x ∈ M.Y i) (j : ℕ) : j ≤ M.depth →
      Step (post i x hx j) (post i x hx (j+1))
  /-- At level `j ≤ M.depth`, a horizontal step spans base distance at most `2 ^ j`. -/
  | across {i : I} {x y : X} (hx : x ∈ M.Y i) (hy : y ∈ M.Y i) (j : ℕ) : j ≤ M.depth →
      dist x y ≤ 2 ^ j → Step (post i x hx j) (post i y hy j)

/-- The simple graph obtained by forgetting the directions of steps. -/
private def graph (M : Mesh X I) : SimpleGraph M.Node :=
  SimpleGraph.fromRel Step

variable {i : I} {x y : X} {j : ℕ} {a b : M.Node}

/-- At level zero a post is the base vertex. -/
@[simp] public theorem post_zero (hx : x ∈ M.Y i) : post i x hx 0 = ground x := rfl

/-- Each column reaches its peak. -/
@[simp] public theorem post_top (hx : x ∈ M.Y i) : post i x hx (M.depth + 1) = peak i := by
  simp [post]

/-- Formula for a column at positive height. -/
public theorem post_pos (hx : x ∈ M.Y i) (hj : j < M.depth) :
    post i x hx (j+1) = col i x hx j hj := by simp [post, hj]

/-- The height is the level on the entire truncated interval. -/
public theorem post_height (hx : x ∈ M.Y i) (hj : j ≤ M.depth + 1) :
    height (post i x hx j) = j := by
  cases j with
  | zero => rfl
  | succ j =>
    by_cases he : j < M.depth
    · rw [post_pos hx he]; rfl
    · rw [show j = M.depth by omega, post_top]; rfl

/-- Except at the peak, the shadow is the given column vertex. -/
public theorem post_shadow (hx : x ∈ M.Y i) (hj : j ≤ M.depth) : shadow (post i x hx j) = x := by
  cases j with
  | zero => rfl
  | succ j => rw [post_pos hx hj]; rfl

/-- Every positive-height post belongs to the given cone. -/
public theorem post_tag (hx : x ∈ M.Y i) (hj : 0 < j) : tag (post i x hx j) = some i := by
  cases j with
  | zero => omega
  | succ j => rw [post]; split <;> rfl

/-- A vertex in a cone can be recovered from its shadow and height. -/
public theorem of_tag (ha : tag a = some i) : ∃ h : shadow a ∈ M.Y i,
    post i (shadow a) h (height a) = a := by
  cases a with
  | ground => contradiction
  | col k x hx j hj =>
    cases ha
    exact ⟨hx, post_pos hx hj⟩
  | peak k =>
    cases ha
    exact ⟨(M.inhabited i).choose_spec, post_top _⟩

/-- Every vertex of height zero is the ground vertex of its shadow. -/
public theorem height_zero (ha : height a = 0) : a = ground (shadow a) := by
  cases a <;> simp_all [height, shadow]

/-- The height is bounded by the truncation level plus one. -/
public theorem height_le (a : M.Node) : height a ≤ M.depth + 1 := by
  cases a <;> simp [height]
  omega

private theorem reach (h : Step a b) : M.graph.Reachable a b := by
  by_cases he : a = b
  · exact he ▸ SimpleGraph.Reachable.refl _
  exact SimpleGraph.Adj.reachable (show M.graph.Adj a b from ⟨he, Or.inl h⟩)

private theorem vertical_reach (hx : x ∈ M.Y i) (hj : j ≤ M.depth + 1) :
    M.graph.Reachable (ground x) (post i x hx j) := by
  induction j with
  | zero => exact SimpleGraph.Reachable.refl _
  | succ j ih => exact (ih (by omega)).trans (reach (.up hx j (by omega)))

private theorem below (a : M.Node) : M.graph.Reachable (ground (shadow a)) a := by
  cases a with
  | ground => exact SimpleGraph.Reachable.refl _
  | col i x hx j hj =>
    rw [show shadow (col i x hx j hj) = x from rfl, ← post_pos hx hj]
    exact vertical_reach hx (by omega)
  | peak i =>
    have H := vertical_reach (M.inhabited i).choose_spec (le_refl (M.depth + 1))
    rwa [post_top] at H

/-- Every vertex is reachable from every other. -/
private theorem connected (M : Mesh X I) : M.graph.Preconnected := by
  intro a b
  have H : M.graph.Reachable (ground (shadow a)) (ground (shadow b)) := by
    apply M.vertex.propagate (fun y => M.graph.Reachable (ground (shadow a)) (ground y))
      (shadow a) _ (SimpleGraph.Reachable.refl _)
    exact fun _ _ h e => e.trans (reach (.base h))
  exact ((below a).symm.trans H).trans (below b)

/-- Shortest-path metric on the cone graph. -/
@[no_expose] public noncomputable instance instMetric : MetricSpace M.Node :=
  pathMetric M.graph M.connected

/-- Shortest paths in the cone graph can be cut at integer distances. -/
public theorem cuts (M : Mesh X I) : VertexMetric M.Node := pathMetric_vertex _ M.connected

/-- Every generating step has length at most one. -/
public theorem Step.short (h : Step a b) : dist a b ≤ 1 := by
  by_cases he : a = b
  · simp [he]
  change (M.graph.dist a b : ℝ) ≤ 1
  rw [SimpleGraph.dist_eq_one_iff_adj.mpr (show M.graph.Adj a b from ⟨he, Or.inl h⟩)]
  simp

/-- Unit distance in the cone graph comes from a step in one of the two directions. -/
public theorem edge (h : dist a b = 1) : Step a b ∨ Step b a := by
  change (M.graph.dist a b : ℝ) = 1 at h
  exact (show M.graph.Adj a b from SimpleGraph.dist_eq_one_iff_adj.mp (by exact_mod_cast h)).2

/-- The base inclusion does not increase distances. -/
public theorem ground_dist (M : Mesh X I) (x y : X) :
    dist (ground (M := M) x) (ground y) ≤ dist x y := by
  simpa only [mul_one] using M.vertex.bound (f := ground (M := M)) (C := 1)
    (fun _ _ e => (Step.base e.le).short) x y

/-- The distance between two levels of a column, up to and including the peak, is at most
their level difference. -/
public theorem vertical (hx : x ∈ M.Y i) {p q : ℕ} (hp : p ≤ q) (hq : q ≤ M.depth + 1) :
    dist (post i x hx p) (post i x hx q) ≤ (q : ℝ) - p := by
  induction q, hp using Nat.le_induction with
  | base => simp
  | succ q h ih =>
    have H := (Step.up hx q (by omega)).short
    rw [Nat.cast_succ]
    linarith [ih (by omega), dist_triangle (post i x hx p) (post i x hx q) (post i x hx (q+1))]

/-- A vertex can descend to its base vertex in at most its height. -/
public theorem down (a : M.Node) : dist (ground (shadow a)) a ≤ height a := by
  cases a with
  | ground => simp [shadow, height]
  | col i x hx j hj =>
    have H := vertical hx (Nat.zero_le (j+1)) (by omega)
    simpa only [post_zero, post_pos hx hj, Nat.cast_zero, sub_zero, shadow, height] using H
  | peak i =>
    have H := vertical (M.inhabited i).choose_spec (Nat.zero_le (M.depth + 1)) (le_refl _)
    simpa only [post_zero, post_top, Nat.cast_zero, sub_zero, shadow, height] using H

end Mesh

end MathlibExt.GroupTheory.PeriodicAbelianVariety.Internal
