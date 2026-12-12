/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.FaceMoveDistance
import MathlibExt.Geometry.Polytope.Balinski

open MathlibExt.Geometry.Polytope

namespace MathlibExtTest.Geometry.FaceMoveDistance

/-- A triangle in three-dimensional space has a connected `2`-move graph. -/
example :
    let p := EuclideanSpace.basisFun (Fin 3) ℝ
    let s := Finset.univ.image p
    (FaceMoveDistanceWanted.faceMoveGraph s 2).Connected := by
  classical
  intro p s
  have hs : s.Nonempty := Finset.univ_nonempty.image p
  have hd : dim s = 2 := by
    have hrange : (s : Set (EuclideanSpace ℝ (Fin 3))) = Set.range p := by simp [s]
    have hi : AffineIndependent ℝ p := p.toBasis.linearIndependent.affineIndependent
    rw [dim, affineSpan_convexHull, direction_affineSpan, hrange]
    exact hi.finrank_vectorSpan (by decide)
  have hbal := GraphWanted.balinski s hs (hd := hd)
  have hconn : (graph s).Connected :=
    @SimpleGraph.IsVertexConnected.connected _ (extremePoints_finite s).fintype _ _ hbal
      (by norm_num)
  exact (FaceMoveDistanceWanted.face_move_connected_and_dist_le s hconn 2 (by norm_num)).1

/-- On a triangle, `2`-move distances are at most ordinary graph distances. -/
example :
    let p := EuclideanSpace.basisFun (Fin 3) ℝ
    let s := Finset.univ.image p
    ∀ u v : (convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3)))).extremePoints ℝ,
      (FaceMoveDistanceWanted.faceMoveGraph s 2).dist u v ≤ (graph s).dist u v := by
  classical
  intro p s u v
  have hs : s.Nonempty := Finset.univ_nonempty.image p
  have hd : dim s = 2 := by
    have hrange : (s : Set (EuclideanSpace ℝ (Fin 3))) = Set.range p := by simp [s]
    have hi : AffineIndependent ℝ p := p.toBasis.linearIndependent.affineIndependent
    rw [dim, affineSpan_convexHull, direction_affineSpan, hrange]
    exact hi.finrank_vectorSpan (by decide)
  have hbal := GraphWanted.balinski s hs (hd := hd)
  have hconn : (graph s).Connected :=
    @SimpleGraph.IsVertexConnected.connected _ (extremePoints_finite s).fintype _ _ hbal
      (by norm_num)
  exact (FaceMoveDistanceWanted.face_move_connected_and_dist_le s hconn 2 (by norm_num)).2 u v

end MathlibExtTest.Geometry.FaceMoveDistance
