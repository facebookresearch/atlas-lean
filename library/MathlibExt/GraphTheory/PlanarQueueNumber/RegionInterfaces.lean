/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GraphTheory.PlanarQueueNumber.VertexStar

/-! # Vertex and edge interfaces between child regions -/

namespace PlanarQueueNumber.Geometry.Faces

open SimpleGraph Set

-- The region edge graph preserves binary unions of face sets.
public theorem regionGraph_union {V : Type*} [DecidableEq V] {G : SimpleGraph V} {f : V → ℝ × ℝ}
    (A B : Set (Option (Cell G f))) : regionGraph (A ∪ B) = regionGraph A ⊔ regionGraph B := by
  ext u v
  simp only [regionGraph,sup_adj,Set.mem_union]; tauto

-- Enlarging a face set enlarges its edge graph.
public theorem regionGraph_mono {V : Type*} [DecidableEq V] {G : SimpleGraph V} {f : V → ℝ × ℝ}
    {A B : Set (Option (Cell G f))} (h : A ⊆ B) : regionGraph A ≤ regionGraph B :=
  fun _ _ he => ⟨he.1,he.2.imp (fun hs => h hs) (fun hs => h hs)⟩

/-- **Edge incidences at an interior vertex.** At a nonboundary vertex in a bounded region, both
incident sides of every edge at that vertex belong to the region. -/
public theorem both_sides_at_interior {V : Type*} [Finite V] [DecidableEq V] {G : SimpleGraph V}
    {f : V → ℝ × ℝ} (hgp : GeneralPosition f) (hm : Maximal (fun H => CrossingFree H f) G)
    {A : Set (Option (Cell G f))} {u v : V} (hu : u ∈ (regionGraph A).support) (hn : u ∉
      (edgeCut A).support)
    (h : G.Adj u v) : leftOf G f u v ∈ A ∧ leftOf G f v u ∈ A := by
  let finiteV : Fintype V := Fintype.ofFinite V
  have e := interior_step hgp hm hu hn h
  have eqv : leftOf G f u v ∈ A ↔ leftOf G f v u ∈ A := by
    by_contra he
    exact hn ((show (edgeCut A).Adj u v from ⟨h,he⟩).mem_support_left)
  exact ⟨e.2.elim id eqv.mpr,e.2.elim eqv.mp id⟩

/-- **Shared vertices lie on the boundary.** Disjoint sets of faces can share only boundary
vertices, not interior vertices. -/
public theorem shared_vertex_boundary {V : Type*} [Finite V] [DecidableEq V] {G : SimpleGraph V}
    {f : V → ℝ × ℝ} (hgp : GeneralPosition f) (hm : Maximal (fun H => CrossingFree H f) G)
    {A B : Set (Option (Cell G f))} (hd : Disjoint A B) {u : V}
    (ha : u ∈ (regionGraph A).support) (hb : u ∈ (regionGraph B).support) : u ∈
      (edgeCut A).support := by
  let finiteV : Fintype V := Fintype.ofFinite V
  by_contra hn
  obtain ⟨v,hv⟩ := hb
  obtain ⟨hl,hr⟩ := both_sides_at_interior hgp hm ha hn hv.1
  exact hv.2.elim (Set.disjoint_left.mp hd hl) (Set.disjoint_left.mp hd hr)

/-- **Parent boundary inherited by a child.** A vertex on the boundary of the parent which occurs
in a child is also on the boundary of that child. -/
public theorem parent_boundary_in_child {V : Type*} [Finite V] [DecidableEq V] {G : SimpleGraph V}
    {f : V → ℝ × ℝ} (hgp : GeneralPosition f) (hm : Maximal (fun H => CrossingFree H f) G)
    {A B : Set (Option (Cell G f))} (hb : B ⊆ A) {u : V}
    (hu : u ∈ (edgeCut A).support) (hs : u ∈ (regionGraph B).support) : u ∈ (edgeCut B).support :=
      by
  let finiteV : Fintype V := Fintype.ofFinite V
  by_contra hn
  obtain ⟨v,hv⟩ := hu
  have sides := both_sides_at_interior hgp hm hs hn hv.1
  exact hv.2 ⟨fun _ => hb sides.2,fun _ => hb sides.1⟩

-- The edge graph of a singleton face consists of the three edges between its three labels.
public theorem regionGraph_singleton {V : Type*} [DecidableEq V] {G : SimpleGraph V} {f : V → ℝ × ℝ}
    (hs : Separated G f) (hgp : GeneralPosition f) (t : Cell G f) : regionGraph {some t} = edgeCut
      {some t} := by
  ext u v
  rw [edgeCut_singleton_adj hs hgp]
  constructor
  · rintro ⟨h,he⟩
    exact ⟨h.ne,(cell_incident_iff hs hgp h.ne).mpr he⟩
  · rintro ⟨hn,he⟩
    have inc := (cell_incident_iff hs hgp hn).mp he
    have h : G.Adj u v := by
      rcases inc with h | h <;> obtain ⟨_,hf,_⟩ := triangle_of_leftOf_some h
      · exact hf.2.1
      · exact hf.2.1.symm
    exact ⟨h,inc⟩

end PlanarQueueNumber.Geometry.Faces
