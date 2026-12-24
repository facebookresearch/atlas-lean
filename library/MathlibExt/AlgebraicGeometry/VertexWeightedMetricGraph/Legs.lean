/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.VertexWeightedMetricGraph.RayMetric
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Metric realization of the attached legs

A shortest path uses one segment on a single ray or on the core, or follows a ray to
its origin, crosses the core and follows another ray out. Any positive number of rays
makes the resulting metric space unbounded.
-/

open scoped NNReal
namespace WantedExt.AlgebraicGeometry.VertexWeightedMetricGraph.RaySpace

variable {X : Type} [MetricSpace X] {n : ℕ} (a : Fin n → X)

private abbrev Goes := Travel (LegStep X (RaySpace a) n (mk a))

private theorem corePath (u v : X) : Goes a (mk a (.inl u)) (mk a (.inl v)) (dist u v) :=
  Travel.single (.inl ⟨u, v, rfl, rfl, rfl⟩)

private theorem rayPath (i : Fin n) (s t : ℝ≥0) : Goes a (mk a (.inr (i, s)))
    (mk a (.inr (i, t))) |(s : ℝ) - t| := Travel.single (.inr ⟨i, s, t, rfl, rfl, rfl⟩)

private theorem inward (i : Fin n) (s : ℝ≥0) :
    Goes a (mk a (.inr (i, s))) (mk a (.inl (a i))) s := by
  simpa [at_zero] using rayPath a i s 0

private theorem outward (i : Fin n) (s : ℝ≥0) :
    Goes a (mk a (.inl (a i))) (mk a (.inr (i, s))) s := by
  simpa [at_zero] using rayPath a i 0 s

/-- **Attainment of leg distances.** Any two points in the graph with rays are joined by
an allowed path whose length equals their distance. -/
public theorem attained (x y : RaySpace a) : Travel (LegStep X _ n (mk a)) x y (dist x y) := by
  refine Quot.inductionOn x (fun p => Quot.inductionOn y (fun q => ?_))
  change Goes a (mk a p) (mk a q) (dist (mk a p) (mk a q))
  rcases p with u | ⟨i, s⟩ <;> rcases q with v | ⟨j, t⟩
  · rw [dist_core]
    exact corePath a u v
  · rw [dist_core_ray]
    exact (corePath a u (a j)).append (outward a j t)
  · rw [dist_comm, dist_core_ray, add_comm, dist_comm v]
    exact (inward a i s).append (corePath a (a i) v)
  · by_cases hij : i = j
    · subst j
      rw [dist_ray]
      exact rayPath a i s t
    · rw [dist_distinct_rays a hij]
      exact ((inward a i s).append (corePath a (a i) (a j))).append (outward a j t)

/-- **Shortest-path characterization for legs.** The explicit metric equals the infimum
of all path lengths using core distances and segments on individual rays. -/
public theorem shortest (x y : RaySpace a) : dist x y = sInf {r | Travel (LegStep X _ n (mk a))
    x y r} := by
  apply Eq.symm
  apply IsLeast.csInf_eq
  refine ⟨attained a x y, ?_⟩
  intro l h
  refine Travel.dist_le id ?_ h
  rintro _ _ _ (⟨u, v, rfl, rfl, rfl⟩ | ⟨i, s, t, rfl, rfl, rfl⟩)
  · exact (dist_core a u v).le
  · exact (dist_ray a i s t).le

/-- **Noncompactness with a ray.** Distances from an attachment point to points on its
ray have no finite upper bound, whereas a compact metric space is bounded. -/
public theorem noncompact (hn : 0 < n) : ¬ CompactSpace (RaySpace a) := by
  intro hc
  let i : Fin n := ⟨0, hn⟩
  obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp (@isCompact_univ _ _ hc).isBounded
  let t : ℝ≥0 := ⟨max C 0 + 1, by positivity⟩
  have h := @hC (mk a (.inl (a i))) trivial (mk a (.inr (i, t))) trivial
  rw [dist_core_ray, dist_self, zero_add] at h
  change max C 0 + 1 ≤ C at h
  linarith [le_max_left C 0]

/-- **Attachment of finitely many legs.** The ray quotient realizes any finite attachment
map on a compact metric graph, isometrically on the core and on each ray. -/
@[expose] public noncomputable def realization (hX : IsCompactMetricGraph X) :
    LegRealization X n a where
  Point := RaySpace a
  metric := metric a
  core_graph := hX
  quotient := mk a
  onto x := Quot.inductionOn x fun p => ⟨p, rfl⟩
  fibers _ _ := ⟨fun h => (Relation.EqvGen.is_equivalence _).eqvGen_iff.mp
    (Quot.eqvGen_exact h), Quot.sound⟩
  core_isometry := Isometry.of_dist_eq (dist_core a)
  ray_isometry i := Isometry.of_dist_eq (dist_ray a i)
  shortest_path := shortest a
  path_exists x y := ⟨_, attained a x y⟩
  noncompact := noncompact a

end WantedExt.AlgebraicGeometry.VertexWeightedMetricGraph.RaySpace
