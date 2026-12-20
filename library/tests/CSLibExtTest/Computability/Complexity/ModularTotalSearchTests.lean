/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.ModularTotalSearch

/-! Tests for BIPARTITE_q, LONELY_q, LEAF_q, LEAF and the operator `&` on small instances. -/

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.Complexity.NPComplete.CircuitSat
open Cslib.SearchProblemsWanted

namespace Cslib.Complexity.ModularTotalSearch.Tests

/-! ### Listed nodes -/

-- On two input bits, the gates `¬x₀` and `x₁` list the node with its first bit flipped.
example : listedNodes [(2, 0, 0), (3, 1, 0)] 1 [false, true] = [[true, true]] := by decide

-- Two nodes are read from the last four gate values, here after a leading constant gate.
example : listedNodes [(4, 0, 0), (2, 0, 0), (3, 1, 0), (3, 0, 0), (5, 0, 0)] 2 [false, true] =
    [[true, true], [false, false]] := by decide

-- With fewer gate values than needed, the blocks are cut short where the values end.
example : listedNodes [(2, 0, 0), (3, 1, 0), (4, 0, 0)] 2 [false, true] =
    [[true, true], [true]] := by decide

/-! ### BIPARTITE_q -/

-- In the graph of this circuit, each node is adjacent exactly to the node with its first bit
-- flipped: the graph is a perfect matching between the two sides.
theorem bipartiteGraph_flip_adj_iff (v w : Fin 2 → Bool) :
    (bipartiteGraph [(2, 0, 0), (3, 1, 0)] 1 2).Adj v w ↔ w = ![!v 0, v 1] := by
  simp only [bipartiteGraph, SimpleGraph.fromRel_adj]
  revert v w
  decide

-- Two nodes on the same side are not adjacent, even when each lists the other.
example : ¬(bipartiteGraph [(3, 0, 0), (2, 1, 0)] 1 2).Adj ![false, false] ![false, true] := by
  simp only [bipartiteGraph, SimpleGraph.fromRel_adj]
  decide

-- So every node has degree `1`.
open Classical in
theorem bipartiteGraph_flip_degree (v : Fin 2 → Bool) :
    (bipartiteGraph [(2, 0, 0), (3, 1, 0)] 1 2).degree v = 1 := by
  rw [SimpleGraph.degree_eq_one_iff_existsUnique_adj]
  exact ⟨![!v 0, v 1], (bipartiteGraph_flip_adj_iff _ _).2 rfl,
    fun w hw => (bipartiteGraph_flip_adj_iff _ _).1 hw⟩

-- For `q = 2` every node has odd degree `1`: a node other than `v* = 00` is a solution, and `v*`
-- itself is not.
open Classical in
example : bipartiteMod 2
    (bitEncode (([false, false], 1, [(2, 0, 0), (3, 1, 0)]) : BipartiteInstance))
    [true, false] = true := by
  simp only [bipartiteMod, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨![true, false], rfl, Or.inr ⟨by decide, ?_⟩⟩
  change ¬(bipartiteGraph [(2, 0, 0), (3, 1, 0)] 1 2).degree ![true, false] ≡ 0 [MOD 2]
  rw [bipartiteGraph_flip_degree]
  decide

open Classical in
example : bipartiteMod 2
    (bitEncode (([false, false], 1, [(2, 0, 0), (3, 1, 0)]) : BipartiteInstance))
    [false, false] = false := by
  simp only [bipartiteMod, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨v, -, ⟨-, h⟩ | ⟨h, -⟩⟩
  · change (bipartiteGraph [(2, 0, 0), (3, 1, 0)] 1 2).degree (v : Fin 2 → Bool) ≡ 0 [MOD 2] at h
    rw [bipartiteGraph_flip_degree] at h
    exact absurd h (by decide)
  · exact h rfl

-- For `q = 3` the designated node, of degree `1 ≢ 0 (mod 3)`, is still no solution, and the
-- other nodes are.
open Classical in
example : bipartiteMod 3
    (bitEncode (([false, false], 1, [(2, 0, 0), (3, 1, 0)]) : BipartiteInstance))
    [false, false] = false := by
  simp only [bipartiteMod, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨v, -, ⟨-, h⟩ | ⟨h, -⟩⟩
  · change (bipartiteGraph [(2, 0, 0), (3, 1, 0)] 1 2).degree (v : Fin 2 → Bool) ≡ 0 [MOD 3] at h
    rw [bipartiteGraph_flip_degree] at h
    exact absurd h (by decide)
  · exact h rfl

open Classical in
example : bipartiteMod 3
    (bitEncode (([false, false], 1, [(2, 0, 0), (3, 1, 0)]) : BipartiteInstance))
    [true, true] = true := by
  simp only [bipartiteMod, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨![true, true], rfl, Or.inr ⟨by decide, ?_⟩⟩
  change ¬(bipartiteGraph [(2, 0, 0), (3, 1, 0)] 1 2).degree ![true, true] ≡ 0 [MOD 3]
  rw [bipartiteGraph_flip_degree]
  decide

-- The copying circuit lists each node itself, so no two nodes on opposite sides are adjacent.
theorem bipartiteGraph_copy_not_adj (v w : Fin 2 → Bool) :
    ¬(bipartiteGraph [(3, 0, 0), (3, 1, 0)] 1 2).Adj v w := by
  simp only [bipartiteGraph, SimpleGraph.fromRel_adj]
  revert v w
  decide

-- So every node has degree `0`.
open Classical in
theorem bipartiteGraph_copy_degree (v : Fin 2 → Bool) :
    (bipartiteGraph [(3, 0, 0), (3, 1, 0)] 1 2).degree v = 0 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero,
    Finset.eq_empty_iff_forall_notMem]
  intro w hw
  exact bipartiteGraph_copy_not_adj v w ((SimpleGraph.mem_neighborFinset _ _ _).1 hw)

-- With every degree `0 ≡ 0 (mod 2)`, the designated node `v* = 00` is the trivial solution, and
-- no other node is a solution.
open Classical in
example : bipartiteMod 2
    (bitEncode (([false, false], 1, [(3, 0, 0), (3, 1, 0)]) : BipartiteInstance))
    [false, false] = true := by
  simp only [bipartiteMod, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨![false, false], rfl, Or.inl ⟨trivial, ?_⟩⟩
  change (bipartiteGraph [(3, 0, 0), (3, 1, 0)] 1 2).degree ![false, false] ≡ 0 [MOD 2]
  rw [bipartiteGraph_copy_degree]

open Classical in
example : bipartiteMod 2
    (bitEncode (([false, false], 1, [(3, 0, 0), (3, 1, 0)]) : BipartiteInstance))
    [true, false] = false := by
  simp only [bipartiteMod, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨v, -, ⟨h, -⟩ | ⟨-, h⟩⟩
  · exact absurd h (by decide)
  · change ¬(bipartiteGraph [(3, 0, 0), (3, 1, 0)] 1 2).degree (v : Fin 2 → Bool) ≡ 0 [MOD 2] at h
    rw [bipartiteGraph_copy_degree] at h
    exact h rfl

-- An input that does not decode has the empty bitstring as its only solution.
example : bipartiteMod 2 [true] [] = true := rfl

example : bipartiteMod 2 [true] [false] = false := rfl

/-! ### LONELY_q -/

-- The bitstring of a vertex of `[3]²`: two bits per coordinate, least significant first.
example : lonelyBits 3 ![1, 2] = [true, false, false, true] := by decide

-- The copying circuit maps each vertex to itself, which closes no `2`-cycle of distinct
-- vertices: LONELY_2 sees no hyperedge.
theorem lonelyEdges_copy : lonelyEdges 2 [(3, 0, 0)] 1 = ∅ := by
  have hcopy : ∀ a b : Fin 1 → Fin 2,
      lonelyBits 2 b ∈ listedNodes [(3, 0, 0)] 1 (lonelyBits 2 a) → b = a := by decide
  rw [lonelyEdges, Finset.filter_eq_empty_iff]
  rintro e - ⟨w, hw, -, h⟩
  exact absurd (hw (hcopy _ _ (h 0))) (by decide)

-- With one designated vertex `0` of `[2]¹` and no hyperedge, the undesignated vertex `1` is
-- isolated, so it is a solution, and the designated vertex is not.
example : lonelyMod 2 (bitEncode (([false], [(3, 0, 0)], [[false]]) : LonelyInstance)) [true] =
    true := by
  have hvalid : LonelyValid 2 ([false], [(3, 0, 0)], [[false]]) :=
    ⟨le_rfl, fun s hs => ⟨fun _ => 0, by rw [List.mem_singleton.1 hs]; decide⟩, by decide,
      by decide⟩
  simp only [lonelyMod, bitDecode_bitEncode, ite_eq_left hvalid, decide_eq_true_eq]
  refine ⟨fun _ => 1, by decide, Or.inr ⟨by decide, ?_⟩⟩
  simp [lonelyDegree, lonelyEdges_copy]

example : lonelyMod 2 (bitEncode (([false], [(3, 0, 0)], [[false]]) : LonelyInstance)) [false] =
    false := by
  have hvalid : LonelyValid 2 ([false], [(3, 0, 0)], [[false]]) :=
    ⟨le_rfl, fun s hs => ⟨fun _ => 0, by rw [List.mem_singleton.1 hs]; decide⟩, by decide,
      by decide⟩
  simp only [lonelyMod, bitDecode_bitEncode, ite_eq_left hvalid, decide_eq_false_iff_not]
  rintro ⟨v, -, ⟨-, h⟩ | ⟨h, -⟩⟩
  · simp [lonelyDegree, lonelyEdges_copy] at h
  · exact h (List.mem_singleton_self _)

-- The negating circuit maps the vertex `0` of `[2]¹` to `1` and `1` to `0`, which closes the
-- `2`-cycle of both vertices: its one hyperedge is the set of both vertices.
theorem lonelyEdges_not : lonelyEdges 2 [(2, 0, 0)] 1 = {Finset.univ} := by
  ext e
  simp only [lonelyEdges, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · rintro ⟨w, hw, rfl, -⟩
    apply Finset.eq_univ_of_card
    rw [Finset.card_image_of_injective _ hw]
    decide
  · rintro rfl
    exact ⟨fun i _ => i, by decide, by decide, by decide⟩

-- With the designated vertex `0`, which lies in that hyperedge, `0` is a solution, and the
-- undesignated vertex `1`, which lies in it too, is not.
example : lonelyMod 2 (bitEncode (([false], [(2, 0, 0)], [[false]]) : LonelyInstance)) [false] =
    true := by
  have hvalid : LonelyValid 2 ([false], [(2, 0, 0)], [[false]]) :=
    ⟨le_rfl, fun s hs => ⟨fun _ => 0, by rw [List.mem_singleton.1 hs]; decide⟩, by decide,
      by decide⟩
  simp only [lonelyMod, bitDecode_bitEncode, ite_eq_left hvalid, decide_eq_true_eq]
  refine ⟨fun _ => 0, by decide, Or.inl ⟨by decide, ?_⟩⟩
  simp [lonelyDegree, lonelyEdges_not, Finset.filter_singleton]

example : lonelyMod 2 (bitEncode (([false], [(2, 0, 0)], [[false]]) : LonelyInstance)) [true] =
    false := by
  have hvalid : LonelyValid 2 ([false], [(2, 0, 0)], [[false]]) :=
    ⟨le_rfl, fun s hs => ⟨fun _ => 0, by rw [List.mem_singleton.1 hs]; decide⟩, by decide,
      by decide⟩
  simp only [lonelyMod, bitDecode_bitEncode, ite_eq_left hvalid, decide_eq_false_iff_not]
  rintro ⟨v, -, ⟨h, -⟩ | ⟨-, h⟩⟩
  · exact absurd h (by decide)
  · simp [lonelyDegree, lonelyEdges_not, Finset.filter_singleton] at h

-- Without designated vertices the instance is not valid, and its only solution is empty.
theorem lonelyValid_copy_nil : ¬LonelyValid 2 ([false], [(3, 0, 0)], []) := fun h => by
  simpa using h.2.2.1

example : lonelyMod 2 (bitEncode (([false], [(3, 0, 0)], []) : LonelyInstance)) [] = true := by
  simp [lonelyMod, ite_eq_right lonelyValid_copy_nil]

example : lonelyMod 2 (bitEncode (([false], [(3, 0, 0)], []) : LonelyInstance)) [true] =
    false := by
  simp [lonelyMod, ite_eq_right lonelyValid_copy_nil]

/-! ### LEAF_q -/

-- A constant circuit that lists the sets `{0, 1}` and `{0, 1}` of nodes of `{0,1}¹`.
example : listedSets [(5, 0, 0), (4, 0, 0), (5, 0, 0), (4, 0, 0)] 2 [true] =
    [{[false], [true]}, {[false], [true]}] := by decide

-- Its one hyperedge is the set of both nodes.
theorem leafModEdges_const :
    leafModEdges 2 [(5, 0, 0), (4, 0, 0), (5, 0, 0), (4, 0, 0)] 1 = {Finset.univ} := by
  ext e
  simp only [leafModEdges, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · rintro ⟨he, -⟩
    exact Finset.eq_univ_of_card e (by rw [he]; decide)
  · rintro rfl
    decide

-- So both nodes have degree `1 ≢ 0 (mod 2)`: with `v* = 0`, the node `1` is a solution and `v*`
-- is not.
example : leafMod 2
    (bitEncode (([false], [(5, 0, 0), (4, 0, 0), (5, 0, 0), (4, 0, 0)]) : LeafInstance))
    [true] = true := by
  simp only [leafMod, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨fun _ => true, rfl, Or.inr ⟨by decide, ?_⟩⟩
  simp [leafModDegree, leafModEdges_const, Finset.filter_singleton, Nat.ModEq]

example : leafMod 2
    (bitEncode (([false], [(5, 0, 0), (4, 0, 0), (5, 0, 0), (4, 0, 0)]) : LeafInstance))
    [false] = false := by
  simp only [leafMod, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨v, -, ⟨-, h⟩ | ⟨h, -⟩⟩
  · simp [leafModDegree, leafModEdges_const, Finset.filter_singleton, Nat.ModEq] at h
  · exact h rfl

-- The empty circuit lists no node of `{0,1}¹`, so its LEAF_2 instance has no hyperedge.
theorem leafModEdges_nil : leafModEdges 2 [] 1 = ∅ := by
  ext e
  simp only [leafModEdges, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
    iff_false, not_and]
  intro he
  rw [Finset.eq_univ_of_card e (by rw [he]; decide)]
  decide

-- So both nodes have degree `0 ≡ 0 (mod 2)`: with `v* = 0`, `v*` is the trivial solution and the
-- node `1` is not a solution.
example : leafMod 2 (bitEncode (([false], []) : LeafInstance)) [false] = true := by
  simp only [leafMod, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨fun _ => false, rfl, Or.inl ⟨trivial, ?_⟩⟩
  simp [leafModDegree, leafModEdges_nil, Nat.ModEq]

example : leafMod 2 (bitEncode (([false], []) : LeafInstance)) [true] = false := by
  simp only [leafMod, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨v, -, ⟨h, -⟩ | ⟨-, h⟩⟩
  · exact absurd h (by decide)
  · simp [leafModDegree, leafModEdges_nil, Nat.ModEq] at h

/-! ### LEAF -/

-- Each node of `{0,1}¹` lists the other node twice: both are leaves, so the node `1` is another
-- leaf, a solution.
example : leaf (bitEncode ([false], [(2, 0, 0), (2, 0, 0)])) [true] = true := by
  simp only [leaf, bitDecode_bitEncode]
  rw [ite_eq_left (by decide)]
  simp only [decide_eq_true_eq]
  exact Or.inl ⟨fun _ => true, rfl, by decide, by decide⟩

-- Both nodes list the node `1`: the node `0` is a leaf, the node `1` has no potential neighbour,
-- and the pair `(1, 0)` is an inconsistent edge, a solution.
example : leaf (bitEncode ([false], [(4, 0, 0), (4, 0, 0)])) [true, false] = true := by
  simp only [leaf, bitDecode_bitEncode]
  rw [ite_eq_left (by decide)]
  simp only [decide_eq_true_eq]
  exact Or.inr ⟨fun _ => true, fun _ => false, rfl, by decide, by decide⟩

-- If the node `0ⁿ` is not a leaf, the instance is not valid and its only solution is empty.
example : leaf (bitEncode ([false], [(3, 0, 0), (3, 0, 0)])) [] = true := by
  simp only [leaf, bitDecode_bitEncode]
  rw [ite_eq_right (by decide)]
  rfl

example : leaf (bitEncode ([false], [(3, 0, 0), (3, 0, 0)])) [true] = false := by
  simp only [leaf, bitDecode_bitEncode]
  rw [ite_eq_right (by decide)]
  rfl

/-! ### The operator `&` -/

-- On `(x, b)`, the solutions of `S₀ & S₁` are those of `x` for `S_b`.
example (S₀ S₁ : SearchRel) (x y : List Bool) :
    andProblem S₀ S₁ (bitEncode (x, false)) y = S₀ x y := by
  simp [andProblem]

example (S₀ S₁ : SearchRel) (x y : List Bool) :
    andProblem S₀ S₁ (bitEncode (x, true)) y = S₁ x y := by
  simp [andProblem]

-- On `(x, i)`, the solutions of `&_{i ∈ I} Sᵢ` are those of `x` for `Sᵢ` when `i ∈ I`, and
-- only the empty bitstring otherwise.
example (S : ℕ → SearchRel) (x y : List Bool) :
    bigAndProblem {2, 3} S (bitEncode (x, 3)) y = S 3 x y := by
  simp [bigAndProblem]

example (S : ℕ → SearchRel) (x : List Bool) :
    bigAndProblem {2, 3} S (bitEncode (x, 5)) [] = true := by
  simp [bigAndProblem]

example (S : ℕ → SearchRel) (x : List Bool) :
    bigAndProblem {2, 3} S (bitEncode (x, 5)) [true] = false := by
  simp [bigAndProblem]

-- The class of `S_b` lies in the class of `S₀ & S₁` with no hypothesis on `S₀` and `S₁`. The
-- relation with no solutions is not total, so it is in no class of total search problems, its own
-- included; yet every problem that reduces to `S₁` reduces to its combination with `S₁`.
example : (fun _ _ => false : SearchRel) ∉ syntacticClass (fun _ _ => false) := by
  rintro ⟨⟨-, htot⟩, -⟩
  obtain ⟨y, hy⟩ := htot []
  simp at hy

example (S₁ : SearchRel) : syntacticClass S₁ ⊆ andClass (fun _ _ => false) S₁ :=
  syntacticClass_subset_andClass (fun _ _ => false) S₁ true

end Cslib.Complexity.ModularTotalSearch.Tests
