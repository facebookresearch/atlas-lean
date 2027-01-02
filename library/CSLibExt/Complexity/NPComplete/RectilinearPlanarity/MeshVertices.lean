/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.MeshEdges
import Mathlib.Tactic.Ring

/-!
# Vertices and connectedness of the subdivided mesh

The starting labels of the routes and private labels at their bends are disjoint. For a
balanced assignment an edge-constant coloring propagates through a route, across the
bottom row and then up each column.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

open Finset

namespace Mesh

variable {m : Mesh} {q : Link → ℤ}

private theorem distinct (q : Link → ℤ) (s : Finset Link) :
    (∑ e ∈ s, ((route q e).bends : Multiset ℕ)).Nodup := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert e s he ih =>
    rw [sum_insert he, Multiset.nodup_add]
    refine ⟨Multiset.coe_nodup.mpr (route_nodup _ _), ih, Multiset.disjoint_left.mpr ?_⟩
    intro x hx hy
    obtain ⟨d, hd, hm⟩ := Multiset.mem_sum.mp hy
    obtain ⟨_, h₁⟩ := route_mem (Multiset.mem_coe.mp hx)
    obtain ⟨_, h₂⟩ := route_mem (Multiset.mem_coe.mp hm)
    exact he ((joint_eq.mp (h₁.symm.trans h₂)).1.symm ▸ hd)

/-- All primary labels and the private labels active for the given assignment. -/
def vertices (m : Mesh) (q : Link → ℤ) : Finset ℕ :=
  ⟨m.points.val.map node + ∑ e ∈ m.links, ((route q e).bends : Multiset ℕ), by
    rw [Multiset.nodup_add]
    refine ⟨(Multiset.nodup_map_iff_inj_on m.points.nodup).mpr
      (fun _ _ _ _ h => node_eq.mp h), distinct _ _, Multiset.disjoint_left.mpr ?_⟩
    intro x hx hy
    obtain ⟨e, _, hm⟩ := Multiset.mem_sum.mp hy
    obtain ⟨v, _, rfl⟩ := Multiset.mem_map.mp hx
    obtain ⟨_, he⟩ := route_mem (Multiset.mem_coe.mp hm)
    exact node_ne_joint he⟩

/-- Membership of a vertex in the assigned mesh is equivalent to
being an index vertex or an active bend. -/
theorem mem_vertices {v : ℕ} :
    v ∈ m.vertices q ↔ (∃ u ∈ m.points, node u = v) ∨
      ∃ e ∈ m.links, v ∈ (route q e).bends := by
  simp [vertices]

/-- A primary vertex is in the mesh exactly on the index rectangle. -/
theorem node_mem {v : ℕ × ℕ} : node v ∈ m.vertices q ↔ v ∈ m.points := by
  rw [mem_vertices]
  refine ⟨?_, fun h => .inl ⟨_, h, rfl⟩⟩
  rintro (⟨u, hu, he⟩ | ⟨e, _, h⟩)
  · rwa [← node_eq.mp he]
  obtain ⟨_, he⟩ := route_mem h
  exact (node_ne_joint he).elim

/-- For a balanced assignment the directed sides give the Euler identity with one
exterior. -/
theorem Balanced.euler (b : m.Balanced q) :
    2 * (m.vertices q).card + 2 * (m.faces q).card = (darts (m.faces q)).card + 4 := by
  have hl : m.links.card = m.w * (m.h + 1) + (m.w + 1) * m.h := by
    simpa using m.sum_links (fun _ => (1 : ℕ))
  rw [b.count, hl]
  simp only [vertices, Finset.card_mk, Multiset.card_add, Multiset.card_map, Multiset.card_sum,
    Multiset.coe_card, faces, Multiset.card_cons, Finset.card_val, squares, points,
    card_product, card_range]
  ring

private theorem color_trace {l : List Step} {x y : ℕ × Fin 4} (ht : Trace l x y)
    (f : ℕ → Bool) (hf : ∀ a ∈ l, f a.edge.src = f a.edge.dst) :
    f x.1 = f y.1 ∧ ∀ v ∈ bases l, f v = f x.1 := by
  induction l generalizing x with
  | nil => rw [Trace] at ht; simp [ht, bases]
  | cons a l ih =>
    rw [Trace] at ht
    obtain ⟨rfl, _, ht⟩ := ht
    obtain ⟨he, hh⟩ := ih ht (fun d hd => hf d (List.mem_cons_of_mem _ hd))
    have ha : f a.start.1 = f a.finish.1 := hf _ (by simp)
    refine ⟨ha.trans he, fun v hv => ?_⟩
    rcases List.mem_cons.mp hv with rfl | h
    · rfl
    · exact (hh _ h).trans ha.symm

/-- For a balanced assignment the subdivided mesh is connected in the vertex coloring
formulation. -/
theorem Balanced.connected (b : m.Balanced q) :
    VertexConnected (m.vertices q) (darts (m.faces q)) := by
  intro f hf
  have hlink (e : Link) (he : e ∈ m.links) :
      f (node e.1) = f (node (tip e)) ∧
      ∀ v ∈ (route q e).bends, f v = f (node e.1) := by
    have hs : |(route q e).t| ≤ 2 := b.small _ he
    have hh := color_trace (Course.turns hs).1 f fun a ha =>
      hf a.edge (b.segment he (List.mem_map.mpr ⟨a, ha, rfl⟩))
    rw [Course.bases_walk] at hh
    exact ⟨hh.1, fun _ h => hh.2 _ (List.mem_cons_of_mem _ h)⟩
  have hp (v) (hv : v ∈ m.points) : f (node v) = f (node (0,0)) := by
    obtain ⟨x, y⟩ := v
    simp only [points, mem_product, mem_range, Nat.lt_succ_iff] at hv
    induction y with
    | zero =>
      have hx := hv.1
      clear hv
      induction x with
      | zero => rfl
      | succ x ih =>
        exact (hlink _ (mem_east.mpr ⟨hx, Nat.zero_le _⟩)).1.symm.trans (ih (by omega))
    | succ y ih =>
      exact (hlink _ (mem_north.mpr ⟨hv.1, hv.2⟩)).1.symm.trans (ih (by omega))
  refine ⟨f (node (0,0)), fun v hv => ?_⟩
  rcases mem_vertices.mp hv with ⟨u, hu, rfl⟩ | ⟨e, he, hm⟩
  · exact hp _ hu
  apply ((hlink _ he).2 v hm).trans
  apply hp
  rcases e with ⟨⟨x,y⟩, _ | _⟩
  · have := mem_east.mp he
    simp [points]; omega
  · have := mem_north.mp he
    simp [points]; omega

end Mesh

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
