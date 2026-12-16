/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.CompensatingEdgeFacePairs

/-!
# Tests for compensating edge–face pairs

The page's property is the general one. A polytope with a single vertex has dimension zero and no
facets, so it has no edge–face incidences, and the empty set of blocks partitions its incidences;
`partition_into_compensating_pairs` cannot take this polytope, which is not full-dimensional. A
block with a single incidence never belongs to a partition into compensating pairs.
-/

open MathlibExt.Geometry.PlatonicClassificationWanted.Geometry.PlatonicClassification
open MathlibExt.Geometry.CompensatingEdgeFacePairsWanted

namespace CompensatingEdgeFacePairsTest

-- The page's property is the general one.
example (P : ConvexPolytope 3) (hP : P.IsFullDim) (S : Set (Set (EdgeFaceIncidence P))) :
    (partition_into_compensating_pairs P hP S).1 = IsPartitionIntoCompensatingPairs P S :=
  rfl

-- The polytope with the single vertex `0`.
private def point : ConvexPolytope 3 where
  vertices := {0}
  vertices_nonempty := Finset.singleton_nonempty 0
  vertices_eq_extremePoints := by
    simp [convexHull_singleton, extremePoints_singleton]

private theorem dim_point : point.dim = 0 := by
  have h : point.toSet = {0} := by
    change convexHull ℝ (((({0} : Finset (E 3))) : Set (E 3))) = {0}
    rw [Finset.coe_singleton, convexHull_singleton]
  rw [ConvexPolytope.dim, h, vectorSpan_singleton, finrank_bot]

-- It has no edge–face incidences: a facet would have dimension one less than `0`.
private theorem no_incidence (i : EdgeFaceIncidence point) : False := by
  have h := i.facet_isFacet.2
  rw [dim_point] at h
  omega

-- So the empty set of blocks partitions its incidences into compensating pairs.
example : IsPartitionIntoCompensatingPairs point ∅ :=
  ⟨fun _ hB => hB.elim, fun i => (no_incidence i).elim, fun _ hB => hB.elim⟩

-- A block with a single incidence is never a compensating pair.
example (P : ConvexPolytope 3) (i : EdgeFaceIncidence P) :
    ¬ IsPartitionIntoCompensatingPairs P {{i}} := by
  rintro ⟨h, -, -⟩
  obtain ⟨a, b, hab, hB, -⟩ := h {i} rfl
  have ha : a ∈ ({i} : Set (EdgeFaceIncidence P)) := by rw [hB]; exact Set.mem_insert a {b}
  have hb : b ∈ ({i} : Set (EdgeFaceIncidence P)) := by rw [hB]; exact Set.mem_insert_of_mem a rfl
  exact hab ((Set.mem_singleton_iff.mp ha).trans (Set.mem_singleton_iff.mp hb).symm)

end CompensatingEdgeFacePairsTest
