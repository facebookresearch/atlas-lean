/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.CWComplex.GraphLocalFiniteness

/-! # Tests of compact neighborhoods and incidence in CW graphs -/

open Topology Set Filter Metric Topology.CWComplex.OneSkeletonGraph
noncomputable section
namespace MathlibExtTest.GraphLocalFiniteness

-- Infinitely many isolated vertices: the criterion counts edges at each vertex, not
-- the total number of cells, the total number of vertices, or the connected components.
example : LocallyCompactSpace ℕ ∧
    LocallyFinite (RelCWComplex.closedCell (C := (univ : Set ℕ)) 1) := by
  have dim (n : ℕ) : IsEmpty (RelCWComplex.cell (univ : Set ℕ) (n + 2)) :=
    inferInstanceAs (IsEmpty PEmpty)
  have : IsEmpty (RelCWComplex.cell (univ : Set ℕ) 1) := inferInstanceAs (IsEmpty PEmpty)
  have lc := (locallyCompactSpace_iff dim).mpr (fun _ ↦ Set.toFinite _)
  exact ⟨lc, (locallyFinite_closedCell_iff dim).mpr lc⟩

variable {X : Type*} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]
local notation "C₀" => (univ : Set X)
variable (dim : ∀ n, IsEmpty (RelCWComplex.cell (univ : Set X) (n + 2)))

-- The two endpoints of an infinite family of parallel edges each see infinitely many
-- incident edge labels, even if there is just one other vertex. They may also coincide.
example (v w : RelCWComplex.cell C₀ 0) (f : ℕ ↪ RelCWComplex.cell C₀ 1)
    (links : ∀ k, (CWComplex.OneSkeletonGraph C₀).IsLink (f k) v w) :
    ¬ (𝓝 (RelCWComplex.map 0 v ![])).IsCountablyGenerated ∧
      ¬ ∃ K ∈ 𝓝 (RelCWComplex.map 0 w ![]), IsCompact K := by
  have many := Set.infinite_range_of_injective f.injective
  constructor
  · intro h
    apply many.not_finite
    apply ((isCountablyGenerated_nhds_iff dim _).mp h).subset
    rintro _ ⟨k, rfl⟩; exact (vertex_mem_closedCell_iff v _).mpr (links k).inc_left
  · intro h
    apply many.not_finite
    apply ((exists_compact_nhds_iff dim _).mp h).subset
    rintro _ ⟨k, rfl⟩; exact (vertex_mem_closedCell_iff w _).mpr (links k).inc_right

-- Conversely a single loop with no other incident edge does not obstruct local
-- compactness. The other vertices and edges of the graph need not be locally finite.
example (v : RelCWComplex.cell C₀ 0) (e : RelCWComplex.cell C₀ 1)
    (loop : (CWComplex.OneSkeletonGraph C₀).IsLoopAt e v)
    (only : ∀ j, (CWComplex.OneSkeletonGraph C₀).Inc j v → j = e) :
    (CWComplex.OneSkeletonGraph C₀).incidenceSet v = {e} ∧
      ∃ K ∈ 𝓝 (RelCWComplex.map 0 v ![]), IsCompact K := by
  have eq : (CWComplex.OneSkeletonGraph C₀).incidenceSet v = {e} := by
    ext j; exact ⟨fun h ↦ only j h, fun h ↦ (show j = e from h) ▸ loop.inc⟩
  refine ⟨eq, (exists_compact_nhds_iff dim _).mpr ((finite_singleton e).subset ?_)⟩
  intro j hj; exact only j ((vertex_mem_closedCell_iff v j).mp hj)

end MathlibExtTest.GraphLocalFiniteness
