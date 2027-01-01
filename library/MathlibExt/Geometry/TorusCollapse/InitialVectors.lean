/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.TorusCollapse.Hinge
import Mathlib.Tactic.Linarith

/-!
# Initial vectors and three separated points

In finite dimensions with uniform bounds and the curvature lower
bound, choose a minimizing segment to each endpoint. Its initial velocity
records radial distance, and the hinge estimate controls pairwise
distances by differences of these velocities. Summing three such
estimates excludes three points with mutual distances at least `2r`
within `1.01r` of the center for `0 < r ≤ 1/100`.
-/

namespace MathlibExt.Geometry.TorusCollapse.SmoothMetric

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {G : SmoothMetric V} {B : ℝ}

/-- In finite dimensions, under uniform metric bounds and the coordinate
curvature bound, assign initial vectors at `o` preserving squared radial
distance. In each ball of positive radius `r`, squared pairwise distances
are bounded by squared differences at `o` plus `4r⁴`. -/
public theorem initial_vectors (h : G.Bounds B) (hk : G.LowerBound) (o : V) :
    ∃ u : V → V, (∀ x, G.sq o (u x) = G.distance o x ^ 2) ∧
      ∀ {r : ℝ}, 0 < r → ∀ x y, G.distance o x ≤ r → G.distance o y ≤ r →
        G.distance x y ^ 2 ≤ G.sq o (u x - u y) + 4 * r ^ 4 := by
  choose X hx using h.segment o
  refine ⟨fun x => deriv (X x) 0, fun x => ?_,
    fun {_} hr x y => hinge h hk (hx x) (hx y) hr⟩
  have he := (hx x).speed 0 ⟨le_rfl, zero_le_one⟩
  rwa [(hx x).start] at he

omit [FiniteDimensional ℝ V] in
private theorem triple (G : SmoothMetric V) (o u v w : V) :
    G.sq o (u - v) + G.sq o (v - w) + G.sq o (w - u) ≤
      3 * (G.sq o u + G.sq o v + G.sq o w) := by
  have h := G.nonneg_sq o (u + v + w)
  simp only [sq, map_add, map_sub, add_apply, sub_apply] at h ⊢
  linarith

/-- In finite dimensions under uniform bounds and the coordinate
curvature bound, three points within `1.01r` of a common center cannot
have pairwise distances at least `2r` when `0 < r ≤ 1 / 100`. -/
public theorem no_triple (h : G.Bounds B) (hk : G.LowerBound) {r : ℝ} (hr : 0 < r)
    (hs : r ≤ 1 / 100) {o x y z : V}
    (hx : G.distance o x ≤ 101 / 100 * r) (hy : G.distance o y ≤ 101 / 100 * r)
    (hz : G.distance o z ≤ 101 / 100 * r) (hxy : 2 * r ≤ G.distance x y)
    (hyz : 2 * r ≤ G.distance y z) (hzx : 2 * r ≤ G.distance z x) : False := by
  obtain ⟨u, he, hd⟩ := initial_vectors h hk o
  have hb := triple G o (u x) (u y) (u z)
  rw [he, he, he] at hb
  have hp : 0 < 101 / 100 * r := by positivity
  have h4 : 10000 * r ^ 4 ≤ r ^ 2 := by
    nlinarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.le hs 2) (sq_nonneg r)]
  nlinarith only [h4, hb, sq_pos_of_pos hr, hd hp x y hx hy, hd hp y z hy hz, hd hp z x hz hx,
    pow_le_pow_left₀ (by positivity) hxy 2, pow_le_pow_left₀ (by positivity) hyz 2,
    pow_le_pow_left₀ (by positivity) hzx 2, pow_le_pow_left₀ (G.distance_nonneg _ _) hx 2,
    pow_le_pow_left₀ (G.distance_nonneg _ _) hy 2, pow_le_pow_left₀ (G.distance_nonneg _ _) hz 2]

end MathlibExt.Geometry.TorusCollapse.SmoothMetric
