/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PeriodicAbelianVariety.Gates
import Mathlib.Tactic.Linarith

/-! # Visible points and transitions between adjacent base vertices -/

namespace MathlibExt.GroupTheory.PeriodicAbelianVariety.Internal.Mesh

open Metric Node

variable {X I : Type} [MetricSpace X] {M : Mesh X I} {a b c : M.Node} {i j : I} {x y z u w : X}

/-- A vertex lies on a shortest base path between the two shadows. -/
@[expose] public def Chord (a b : M.Node) (u : X) : Prop :=
  dist (shadow a) u + dist u (shadow b) = dist (shadow a) (shadow b)

/-- A chord has no chosen orientation. -/
public theorem Chord.symm (h : Chord a b u) : Chord b a u := by
  unfold Chord at *
  rwa [dist_comm (shadow b) u, dist_comm u (shadow a), add_comm, dist_comm (shadow b) (shadow a)]

private theorem nearest_chord (h : Geometry M) (x y u : X) :
    ∃ p, dist x p + dist p y = dist x y ∧ dist u p ≤ gromovProduct u x y + 10 := by
  let n := ⌊gromovProduct x y u⌋₊
  have hn : (n : ℝ) ≤ gromovProduct x y u := Nat.floor_le (gromovProduct_nonneg _ _ _)
  have hn' : gromovProduct x y u < (n : ℝ) + 1 := Nat.lt_floor_add_one _
  obtain ⟨p, hp, he⟩ := M.vertex.cut x y n (hn.trans (gromovProduct_le_dist_left _ _ _))
  refine ⟨p, he, ?_⟩
  have H := cross_le h.hyperbolic x u y p
  rw [gromovProduct_eq] at hn hn' ⊢
  rcases max_choice (dist x u + dist y p) (dist x p + dist u y) with e | e <;>
    rw [e] at H <;> linarith [dist_comm p y, dist_comm y u, dist_comm x u]

/-- Under `Geometry M`, a point on a base chord is within `20` of one of the two comparison
chords. -/
public theorem Chord.near (h : Geometry M) (hu : Chord a b u) (c : M.Node) :
    ∃ w, dist u w ≤ 20 ∧ (Chord a c w ∨ Chord b c w) := by
  have H := h.hyperbolic.four_point u (shadow a) (shadow c) (shadow b)
  have e : gromovProduct u (shadow a) (shadow b) = 0 := by
    rw [gromovProduct_eq, dist_comm u (shadow a), hu, sub_self, zero_div]
  rw [e, gromovProduct_comm u (shadow c) (shadow b)] at H
  rcases min_choice (gromovProduct u (shadow a) (shadow c))
      (gromovProduct u (shadow b) (shadow c)) with e' | e' <;> rw [e'] at H
  · obtain ⟨w, hw, he⟩ := nearest_chord h (shadow a) (shadow c) u
    exact ⟨w, by linarith, Or.inl hw⟩
  · obtain ⟨w, hw, he⟩ := nearest_chord h (shadow b) (shadow c) u
    exact ⟨w, by linarith, Or.inr hw⟩

/-- The distance to a gate grows by at most the change of the base vertex. -/
public theorem move_gate (M : Mesh X I) (i : I) (x y : X) :
    dist x (M.gate i x) ≤ dist x y + dist y (M.gate i y) :=
  ((M.foot i x).2 _ (M.foot i y).1).trans (dist_triangle _ _ _)

/-- Persistence of the tag or a large projection within `200000` of a far vertex under
`Geometry M`. -/
private theorem Far.move (h : Geometry M) (hu : Far i a u) (he : dist u w ≤ 200000) :
    tag a = some i ∨ 100000000 < M.gap i (shadow a) w := by
  rcases hu with ha | ha
  · exact Or.inl ha
  · right
    linarith [M.gap_triangle i (shadow a) w u, gap_bound h i w u, dist_comm u w]

/-- Under `Geometry M`, deep vertices on the same chord at distance at most one use the same
index. -/
public theorem Deep.same (h : Geometry M) (hu : Chord a b u) (hw : Chord a b w)
    (eu : Deep i a b u) (ew : Deep j a b w) (he : dist u w ≤ 1) : i = j := by
  have h₁ := (eu.controls h hu).1
  have h₂ := (ew.controls h hw).1
  exact unique_direction h (u := u) (i := i) (j := j) (a := a) (by linarith)
    (by linarith [M.move_gate j u w]) (eu.1.move h (by simp))
    (ew.1.move h (by linarith [dist_comm u w]))

/-- Under `Geometry M`, a gap above `500000000` when the first endpoint lacks this tag gives a
visible chord point within `64000` of the first gate. -/
public theorem visible_gate (h : Geometry M) (lo : 500000000 < M.gap i (shadow a) (shadow b))
    (ha : tag a ≠ some i) :
    ∃ u, Chord a b u ∧ Visible a b u ∧ dist (M.gate i (shadow a)) u ≤ 64000 := by
  obtain ⟨u, hu, he⟩ := nearest_chord h (shadow a) (shadow b) (M.gate i (shadow a))
  have H := via_gates h (show 40000 ≤ M.gap i (shadow a) (shadow b) by linarith)
  rw [gromovProduct_eq] at he
  unfold gap at H
  have hb : dist (M.gate i (shadow a)) u ≤ 64000 := by
    linarith [dist_triangle (M.gate i (shadow a)) (M.gate i (shadow b)) (shadow b),
      dist_comm (shadow b) (M.gate i (shadow b)), dist_comm (shadow a) (M.gate i (shadow a))]
  have hx := (M.foot i u).2 _ (M.foot i (shadow a)).1
  have h₀ : dist u (M.gate i u) ≤ 64000 := by linarith [dist_comm u (M.gate i (shadow a))]
  have h₁ : M.gap i (shadow a) u ≤ 128000 := by
    unfold gap; linarith [dist_triangle (M.gate i (shadow a)) u (M.gate i u)]
  have h₂ : 100000000 < M.gap i (shadow b) u := by
    linarith [M.gap_triangle i (shadow a) u (shadow b), M.gap_comm i (shadow b) u]
  refine ⟨u, hu, ?_, hb⟩
  intro j hj
  have h₃ := (hj.controls h hu).1
  have e := unique_direction h (i := i) (j := j) (u := u) (a := b) (by linarith) (by linarith)
    (Or.inr h₂) (hj.2.move h (by simp))
  subst j
  rcases hj.1 with hf | hf
  · exact ha hf
  · linarith

end MathlibExt.GroupTheory.PeriodicAbelianVariety.Internal.Mesh
