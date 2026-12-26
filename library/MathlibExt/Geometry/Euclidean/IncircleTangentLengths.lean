/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Geometry.Euclidean.Incenter.Basic
public import Mathlib.Geometry.Euclidean.Incenter.Touchpoint

import Mathlib.Analysis.Normed.Affine.Convex
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Tangent lengths of a triangle's incircle

The two segments from a vertex to its adjacent incircle touchpoints have length equal to the
semiperimeter minus the length of the opposite side. The proof uses equal tangent lengths and
addition of distances along each side. It uses the existing insphere and its touchpoints and
works for a triangle in any real inner-product affine space, including in dimension two.

* Kiran S. Kedlaya, *Geometry Unbound*, version of 17 January 2006, Fact 7.2.1, p. 56.
-/

open scoped BigOperators

namespace Affine.Triangle

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

private theorem tangentDistances_eq (t : Triangle ℝ P) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) :
    dist (t.points i) (t.touchpoint ∅ j) = dist (t.points i) (t.touchpoint ∅ k) := by
  have hm {a b : Fin 3} (h : a ≠ b) :
      t.points a ∈ affineSpan ℝ (Set.range (t.faceOpposite b).points) := by
    rw [Simplex.range_faceOpposite_points]
    exact mem_affineSpan ℝ (Set.mem_image_of_mem _ (by simpa using h))
  exact (t.isTangentAt_insphere_touchpoint j).dist_eq_of_mem_of_mem
    (t.isTangentAt_insphere_touchpoint k) (hm hij) (hm hik)

/-- In a triangle `t` with pairwise distinct indices `i`, `j`, `k`, the side length from
vertex `i` to vertex `j` is the distance from `i` to the incircle touchpoint opposite `j` plus
the distance from `j` to the incircle touchpoint opposite `k`. -/
private theorem dist_touchpoint_add_dist_touchpoint (t : Triangle ℝ P) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    dist (t.points i) (t.touchpoint ∅ j) + dist (t.points j) (t.touchpoint ∅ k) =
      dist (t.points i) (t.points j) := by
  rw [tangentDistances_eq t hij hik, dist_comm (t.points j) (t.touchpoint ∅ k)]
  exact (t.sbtw_touchpoint_empty hik hij hjk.symm).wbtw.dist_add_dist

/-- **Tangent lengths of the incircle.** In a nondegenerate triangle `t`, the length of the
segment from vertex `i` to the incircle touchpoint on the side opposite `j`, for `i ≠ j`, is
the semiperimeter minus the length of the side opposite `i`. The index of a touchpoint names
its opposite vertex, so `j ≠ i` describes the two sides through vertex `i`. -/
public theorem dist_touchpoint_eq_semiperimeter_sub (t : Triangle ℝ P) (i j : Fin 3)
    (hij : i ≠ j) :
    dist (t.points i) (t.touchpoint ∅ j) =
      (∑ k : Fin 3, dist (t.points (k + 1)) (t.points (k + 2))) / 2 -
        dist (t.points (i + 1)) (t.points (i + 2)) := by
  let x := dist (t.points 0) (t.touchpoint ∅ 1)
  let y := dist (t.points 1) (t.touchpoint ∅ 2)
  let z := dist (t.points 2) (t.touchpoint ∅ 0)
  let a := dist (t.points 1) (t.points 2)
  let b := dist (t.points 2) (t.points 0)
  let c := dist (t.points 0) (t.points 1)
  have h₀ : y + z = a := dist_touchpoint_add_dist_touchpoint t (i := 1) (j := 2) (k := 0)
    (by decide) (by decide) (by decide)
  have h₁ : z + x = b := dist_touchpoint_add_dist_touchpoint t (i := 2) (j := 0) (k := 1)
    (by decide) (by decide) (by decide)
  have h₂ : x + y = c := dist_touchpoint_add_dist_touchpoint t (i := 0) (j := 1) (k := 2)
    (by decide) (by decide) (by decide)
  have hi : ∀ k : Fin 3, k ≠ k + 1 := by decide
  rw [tangentDistances_eq t hij (hi i), Fin.sum_univ_three]
  fin_cases i
  · change x = (a + b + c) / 2 - a
    linarith
  · change y = (a + b + c) / 2 - b
    linarith
  · change z = (a + b + c) / 2 - c
    linarith

/-- In a nondegenerate triangle `t`, the semiperimeter minus the length of the side opposite
vertex `i` is positive: it is the distance from vertex `i` to either adjacent incircle
touchpoint, which is not that vertex. -/
public theorem semiperimeter_sub_opposite_pos (t : Triangle ℝ P) (i : Fin 3) :
    0 < (∑ k : Fin 3, dist (t.points (k + 1)) (t.points (k + 2))) / 2 -
      dist (t.points (i + 1)) (t.points (i + 2)) := by
  have hi : ∀ k : Fin 3, k ≠ k + 1 := by decide
  rw [← dist_touchpoint_eq_semiperimeter_sub t i (i + 1) (hi i)]
  exact dist_pos.mpr (t.touchpoint_empty_ne_point (i + 1) i).symm

/-- **Tangent lengths of the incircle.** In a nondegenerate triangle in a two-dimensional real
Euclidean affine space, the two incircle tangent segments from each vertex have length equal to
the semiperimeter minus the opposite side length. Each touchpoint lies strictly between the
vertices of its side, and all three tangent lengths are positive.

Here `A`, `B`, `C` are the vertices in index order. The empty sign set selects the insphere
(the incircle); `T_A`, `T_B`, `T_C` are its canonical touchpoints on the lines `BC`, `CA`, `AB`,
respectively.

Sources: Paul Yiu, *Introduction to the Geometry of the Triangle*, version 13.0411,
April 2013, §1.2.2, p. 5; Kiran S. Kedlaya, *Geometry Unbound*, version of 17 January 2006,
Fact 7.2.1, p. 56, https://kskedlaya.org/geometryunbound/gu-060118.pdf. -/
public theorem incircle_tangent_lengths [Fact (Module.finrank ℝ V = 2)] (t : Triangle ℝ P) :
    let A := t.points 0
    let B := t.points 1
    let C := t.points 2
    let T_A := t.touchpoint ∅ 0
    let T_B := t.touchpoint ∅ 1
    let T_C := t.touchpoint ∅ 2
    let a := dist B C
    let b := dist C A
    let c := dist A B
    let s := (a + b + c) / 2
    dist A T_B = s - a ∧
    dist A T_C = s - a ∧
    dist B T_C = s - b ∧
    dist B T_A = s - b ∧
    dist C T_A = s - c ∧
    dist C T_B = s - c ∧
    Sbtw ℝ B T_A C ∧
    Sbtw ℝ C T_B A ∧
    Sbtw ℝ A T_C B ∧
    0 < s - a ∧
    0 < s - b ∧
    0 < s - c := by
  intro A B C T_A T_B T_C a b c s
  have key : ∀ i j : Fin 3, i ≠ j →
      dist (t.points i) (t.touchpoint ∅ j) = s - dist (t.points (i + 1)) (t.points (i + 2)) := by
    intro i j hij
    rw [t.dist_touchpoint_eq_semiperimeter_sub i j hij, Fin.sum_univ_three]
    rfl
  have pos : ∀ i : Fin 3, 0 < s - dist (t.points (i + 1)) (t.points (i + 2)) := by
    intro i
    have h := t.semiperimeter_sub_opposite_pos i
    rw [Fin.sum_univ_three] at h
    exact h
  exact ⟨key 0 1 (by decide), key 0 2 (by decide), key 1 2 (by decide), key 1 0 (by decide),
    key 2 0 (by decide), key 2 1 (by decide),
    t.sbtw_touchpoint_empty (i₁ := 1) (i₂ := 0) (i₃ := 2) (by decide) (by decide) (by decide),
    t.sbtw_touchpoint_empty (i₁ := 2) (i₂ := 1) (i₃ := 0) (by decide) (by decide) (by decide),
    t.sbtw_touchpoint_empty (i₁ := 0) (i₂ := 2) (i₃ := 1) (by decide) (by decide) (by decide),
    pos 0, pos 1, pos 2⟩

end Affine.Triangle
