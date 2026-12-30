/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.Perimeter

/-!
# Pairing the directed sides of the mesh

For a balanced assignment sum the side lists across rows and columns, including the
perimeter. The frame supplies the missing orientations at the ends of each range. Every
link then contributes a route and its reverse.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

open Finset

namespace Mesh

/-- Bounded mesh faces indexed by their southwest corners. -/
def squares (m : Mesh) := range m.w ×ˢ range m.h

/-- Face lists for a link assignment, including one exterior face. -/
def faces (m : Mesh) (q : Link → ℤ) : Multiset (List Step) :=
  m.perimeter ::ₘ m.squares.val.map fun v => cell q v.1 v.2

/-- Directed segments on a positive link. -/
def along (q : Link → ℤ) (e : Link) : Multiset Dart := ↑(route q e).chain

/-- Directed segments for the opposite traversal. -/
def against (q : Link → ℤ) (e : Link) : Multiset Dart := ↑(route q e).back.chain

variable {m : Mesh} {q : Link → ℤ}

/-- Reversal interchanges the two orientations on a mesh link
with at most two bends. -/
theorem flip_link {e : Link} (he : |q e| ≤ 2) :
    against q e = (along q e).map Dart.rev := by
  have ht : |(route q e).t| ≤ 2 := he
  rw [against, Course.back_chain ht, along, Multiset.map_coe]
  exact Multiset.coe_eq_coe.mpr (List.reverse_perm _ |>.map _)

private theorem border_edges (b : m.Balanced q) :
    (m.perimeter.map Step.edge : Multiset Dart) =
      (∑ y ∈ range m.h, along q (north 0 y)) +
      (∑ x ∈ range m.w, along q (east x m.h)) +
      (∑ y ∈ range m.h, against q (north m.w y)) +
      ∑ x ∈ range m.w, against q (east x 0) := by
  rw [perimeter_darts]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_
  · refine sum_congr rfl fun y hy => ?_
    rw [mem_range] at hy
    norm_num [along, Course.chain, Course.walk, route, (b.vertical _ hy).1,
      show (north 0 y).1 = (0,y) from rfl, (b.frame.2 _ hy.le).1]
    exact ⟨rfl, rfl⟩
  · refine sum_congr rfl fun x hx => ?_
    rw [mem_range] at hx
    norm_num [along, Course.chain, Course.walk, route, (b.horizontal _ hx).2,
      show (east x m.h).1 = (x,m.h) from rfl, (b.frame.1 _ hx.le).2]
    exact ⟨rfl, rfl⟩
  · refine sum_congr rfl fun y hy => ?_
    rw [mem_range] at hy
    norm_num [against, Course.chain, Course.walk, Course.back, Course.last, route,
      (b.vertical _ hy).2,
      show (north m.w y).1 = (m.w,y) from rfl, (b.frame.2 _ hy.le).2]
    exact ⟨rfl, rfl⟩
  · refine sum_congr rfl fun x hx => ?_
    rw [mem_range] at hx
    norm_num [against, Course.chain, Course.walk, Course.back, Course.last, route,
      (b.horizontal _ hx).1,
      show (east x 0).1 = (x,0) from rfl, (b.frame.1 _ hx.le).1]
    exact ⟨rfl, rfl⟩

private theorem inner_edges (m : Mesh) (q : Link → ℤ) :
    darts (m.faces q) = (m.perimeter.map Step.edge : Multiset Dart) +
      ∑ x ∈ range m.w, ∑ y ∈ range m.h, (along q (east x y) +
        along q (north (x+1) y) + against q (east x (y+1)) + against q (north x y)) := by
  rw [← sum_product' (range m.w) (range m.h), darts, steps, faces,
    Multiset.cons_bind, Multiset.map_add, Multiset.map_coe, Multiset.bind_map, Multiset.map_bind]
  simp only [Multiset.map_coe, cell, ← Multiset.coe_add, Multiset.map_add]
  rfl

/-- For a balanced assignment the directed mesh incidences are precisely the link
segments in both orientations. -/
theorem Balanced.darts_eq (b : m.Balanced q) :
    darts (m.faces q) = ∑ e ∈ m.links, (along q e + against q e) := by
  rw [inner_edges, border_edges b, sum_links]
  simp only [sum_add_distrib]
  have hx : (∑ x ∈ range (m.w + 1), ∑ y ∈ range m.h, along q (north x y)) =
      (∑ x ∈ range m.w, ∑ y ∈ range m.h, along q (north (x+1) y)) +
      ∑ y ∈ range m.h, along q (north 0 y) := sum_range_succ' _ _
  have hy : (∑ x ∈ range m.w, ∑ y ∈ range (m.h + 1), against q (east x y)) =
      (∑ x ∈ range m.w, ∑ y ∈ range m.h, against q (east x (y+1))) +
      ∑ x ∈ range m.w, against q (east x 0) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun _ _ => sum_range_succ' _ _
  rw [hx, hy, sum_range_succ (fun x => ∑ y ∈ range m.h, against q (north x y))]
  simp only [sum_range_succ, sum_add_distrib]
  ac_rfl

/-- For a balanced assignment the mesh edge multiset is invariant under reversal. -/
theorem Balanced.paired (b : m.Balanced q) :
    (darts (m.faces q)).map Dart.rev = darts (m.faces q) := by
  rw [b.darts_eq]
  change (m.links.val.bind fun e => along q e + against q e).map Dart.rev =
    m.links.val.bind fun e => along q e + against q e
  rw [Multiset.map_bind]
  refine Multiset.bind_congr fun e he => ?_
  rw [flip_link (b.small _ he), Multiset.map_add, Multiset.map_map,
    show Dart.rev ∘ Dart.rev = id from funext Dart.rev_rev, Multiset.map_id, add_comm]

/-- For a balanced assignment every segment on a positive mesh link occurs on a face. -/
theorem Balanced.segment (b : m.Balanced q) {e : Link} (he : e ∈ m.links)
    {a : Dart} (ha : a ∈ (route q e).chain) : a ∈ darts (m.faces q) := by
  rw [b.darts_eq]
  exact Multiset.mem_sum.mpr ⟨e, he, Multiset.mem_add.mpr (.inl (Multiset.mem_coe.mpr ha))⟩

/-- For a balanced assignment the directed incidences count twice the number of links
plus twice the number of active joints. -/
theorem Balanced.count (b : m.Balanced q) :
    (darts (m.faces q)).card =
      2 * (m.links.card + ∑ e ∈ m.links, (route q e).bends.length) := by
  rw [b.darts_eq, Multiset.card_sum, mul_add, Finset.mul_sum]
  have he : 2 * m.links.card = ∑ _ ∈ m.links, 2 := by simp [mul_comm]
  rw [he, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e he => ?_
  have hl := congrArg List.length (Course.bases_walk (route q e))
  simp only [bases, List.length_map, List.length_cons] at hl
  rw [flip_link (b.small _ he), Multiset.card_add, Multiset.card_map, along,
    Multiset.coe_card, Course.chain, List.length_map]
  omega

end Mesh

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
