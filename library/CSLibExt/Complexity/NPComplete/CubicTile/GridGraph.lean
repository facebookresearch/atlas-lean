/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CubicTile.GridMap
public import CSLibExt.Complexity.NPComplete.CubicTile.Packing
public import CSLibExt.Complexity.NPComplete.CubicTile.StraightDrawing
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian

/-!
# Graph properties of the encoded instance

The spanning subgraph on consecutive positions is Mathlib's cycle graph.
The matching adds one distinct neighbor to its two neighbors at every
vertex. Transport the independent sets between the vertex type and the
natural numbers without changing their cardinalities.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.CubicTile

open SimpleGraph Finset

noncomputable section

variable {m n : ℕ} {bits : List Bool}

/-- Simple graph of the output edge list, with the prescribed vertex count. -/
def gridGraph (m n : ℕ) (bits : List Bool) :=
  Cslib.Complexity.Karp.edgeGraph (order m n) (edges m n bits)

/-- A grid of positive height and width has at least six vertices. -/
theorem order_lower (hm : 0 < m) (hn : 0 < n) : 6 ≤ order m n := by
  have := Nat.mul_pos hm hn
  unfold order
  omega

open Classical in
/-- In a grid of positive height and width, each vertex has exactly one
neighbor outside the spanning cycle. Use `SimpleGraph.cycleGraph_adj'`
to identify the other neighbors by their cyclic positions. -/
theorem grid_neighbors (hm : 0 < m) (hn : 0 < n) (bits : List Bool)
    (i : Fin (order m n)) :
    ∃ j ∉ (cycleGraph (order m n)).neighborFinset i,
      (gridGraph m n bits).neighborFinset i =
        insert j ((cycleGraph (order m n)).neighborFinset i) := by
  have h : 2 ≤ order m n := le_trans (by decide) (order_lower hm hn)
  have step (k : Fin (order m n)) :
      Consecutive (order m n) i.val k.val ↔ (cycleGraph (order m n)).Adj i k := by
    rw [cycleGraph_adj', Consecutive]
    have := Fin.coe_int_sub_eq_ite i k
    have := Fin.coe_int_sub_eq_ite k i
    split_ifs at * <;> omega
  obtain ⟨p, b, hb⟩ := chord_exists bits i.isLt
  let j : Fin (order m n) := ⟨b, hb.bounds.2.1⟩
  refine ⟨j, ?_, ?_⟩
  · rw [mem_neighborFinset, ← step]
    exact hb.not_consecutive
  · ext k
    rw [mem_neighborFinset, gridGraph, graph_adj h, mem_insert, mem_neighborFinset, ← step]
    constructor
    · rintro (hc | ⟨_, hc⟩)
      · exact .inr hc
      · exact .inl (Fin.ext (hc.unique hb).2)
    · rintro (rfl | hc)
      · exact .inr ⟨p, hb⟩
      · exact .inl hc

/-- The spanning cycle lies in the graph of any nonempty grid. -/
theorem cycle_le_gridGraph (hm : 0 < m) (hn : 0 < n) (bits : List Bool) :
    cycleGraph (order m n) ≤ gridGraph m n bits := by
  classical
  intro i j hij
  obtain ⟨_, _, he⟩ := grid_neighbors hm hn bits i
  rw [← mem_neighborFinset, he, mem_insert, mem_neighborFinset]
  exact .inr hij

/-- The graph of any nonempty grid is Hamiltonian by `SimpleGraph.IsHamiltonian.mono`
and `SimpleGraph.isHamiltonian_cycleGraph`. -/
theorem hamiltonian (hm : 0 < m) (hn : 0 < n) (bits : List Bool) :
    (gridGraph m n bits).IsHamiltonian :=
  IsHamiltonian.mono (cycle_le_gridGraph hm hn bits)
    (isHamiltonian_cycleGraph (le_trans (by decide) (order_lower hm hn)))

open Classical in
/-- The graph of any nonempty grid is cubic. Insert the matching partner
into the neighbor finset counted by `SimpleGraph.cycleGraph_degree_three_le`. -/
theorem cubic (hm : 0 < m) (hn : 0 < n) (bits : List Bool) :
    (gridGraph m n bits).IsRegularOfDegree 3 := by
  have hN := order_lower hm hn
  intro i
  obtain ⟨j, hj, he⟩ := grid_neighbors hm hn bits i
  have hd {N : ℕ} (hN : 3 ≤ N) (v : Fin N) : (cycleGraph N).degree v = 2 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hN
    exact cycleGraph_degree_three_le
  rw [← card_neighborFinset_eq_degree, he, card_insert_of_notMem hj,
    card_neighborFinset_eq_degree, hd (by omega)]

/-- The graph of any nonempty grid is planar by `Drawing.planar`. -/
theorem planar_gridGraph (hm : 0 < m) (hn : 0 < n) (bits : List Bool) :
    (gridGraph m n bits).IsPlanar :=
  Drawing.planar bits (order_lower hm hn) _ fun i j =>
    (graph_adj (le_trans (by decide) (order_lower hm hn)) i j).mp

/-- For positive height and width, the graph has an independent set meeting
the threshold of 9179 per cell exactly when the grid admits consistent signals. -/
theorem feasible_iff (hm : 0 < m) (hn : 0 < n) (bits : List Bool) :
    (∃ s : Finset (Fin (order m n)), m * n * 9179 ≤ s.card ∧
      (gridGraph m n bits).IsIndepSet (s : Set _)) ↔ GridSat m n bits := by
  have h : 2 ≤ order m n := le_trans (by decide) (order_lower hm hn)
  rw [← independent_iff m n hn bits]
  constructor
  · rintro ⟨s, hs, hi⟩
    rw [isIndepSet_iff] at hi
    refine ⟨s.image Fin.val, ⟨?_, ?_⟩, by rwa [card_image_of_injective _ Fin.val_injective]⟩
    · intro a ha
      obtain ⟨i, _, rfl⟩ := mem_image.mp ha
      exact mem_range.mpr i.isLt
    · intro a ha b hb hab
      obtain ⟨i, hi', rfl⟩ := mem_image.mp ha
      obtain ⟨j, hj', rfl⟩ := mem_image.mp hb
      have he : i ≠ j := fun e => adj_ne h hab (congrArg Fin.val e)
      exact hi hi' hj' he ((graph_adj h i j).mpr hab)
  · rintro ⟨s, hs, hc⟩
    have hv : ∀ a ∈ s, a < order m n := fun _ ha => mem_range.mp (hs.1 ha)
    refine ⟨s.attachFin hv, by rwa [card_attachFin], ?_⟩
    rw [isIndepSet_iff]
    intro i hi j hj _ he
    exact hs.2 _ ((mem_attachFin hv).mp hi) _ ((mem_attachFin hv).mp hj)
      ((graph_adj h i j).mp he)

end

end MetaMathlibExt.Complexity.NPComplete.CubicTile
