/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicTopology.SimplicialSet.Realization.BoundaryDeformation

/-!
# Tests for the neighborhood deformation of the boundary of a simplex

The height vanishes on every face and nowhere on the zero-simplex. The barycentric coordinates of a
point of a face are those of the face with a zero inserted.
-/

open CategoryTheory Simplicial SSet

universe u

namespace MathlibExtTest.BoundaryDeformation

example (n : ℕ) (y : |(∂Δ[n] : SSet.{u})|) (t : unitInterval) :
    (boundaryDeformation n).height (toTop.map ∂Δ[n].ι y) = 0 ∧
      (boundaryDeformation n).path (toTop.map ∂Δ[n].ι y) t = toTop.map ∂Δ[n].ι y :=
  ⟨(boundaryDeformation n).height_base y, (boundaryDeformation n).path_base y t⟩

/-- The height vanishes on every face of a simplex of positive dimension. -/
example (n : ℕ) (i : Fin (n + 2)) (y : |(Δ[n] : SSet.{u})|) :
    (boundaryDeformation (n + 1)).height (toTop.map (stdSimplex.δ i) y) = 0 := by
  rw [← boundary.ι_ι, Functor.map_comp]
  exact (boundaryDeformation (n + 1)).height_base (toTop.map (boundary.ι i) y)

/-- The zero-simplex has empty boundary, so its height has no zero. -/
example (x : |(Δ[0] : SSet.{u})|) : (boundaryDeformation 0).height x ≠ 0 := fun h => by
  obtain ⟨y, _⟩ := ((boundaryDeformation 0).height_eq_zero_iff x).1 h
  exact isEmptyElim y

example (y : |(Δ[1] : SSet.{u})|) : barycentricCoord (toTop.map (stdSimplex.δ 1) y) 1 = 0 ∧
    barycentricCoord (toTop.map (stdSimplex.δ 1) y) 2 = barycentricCoord y 1 :=
  ⟨barycentricCoord_δ_self 1 y, barycentricCoord_δ_succAbove 1 1 y⟩

example (n : ℕ) : IsClosed (Set.range (toTop.map (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι)) :=
  (isClosedEmbedding_toTop_map_boundary n).isClosed_range

example (n : ℕ) : CompactSpace |(Δ[n] : SSet.{u})| := inferInstance

example (n : ℕ) : T2Space |(Δ[n] : SSet.{u})| := inferInstance

end MathlibExtTest.BoundaryDeformation
