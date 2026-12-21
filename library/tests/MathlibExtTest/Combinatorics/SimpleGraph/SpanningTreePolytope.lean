/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.SpanningTreePolytope

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section

open scoped BigOperators

namespace MathlibExtTest.SpanningTreePolytope

open SimpleGraph SimpleGraph.EdgeIndexedMultigraph

/-- One edge between the two vertices of `Fin 2`. -/
def single : EdgeIndexedMultigraph (Fin 2) Unit where
  ends _ := s(0, 1)
  loopless := by
    intro _ v
    fin_cases v <;> decide

/-- Two parallel edges between the two vertices of `Fin 2`, with distinct identities. -/
def double : EdgeIndexedMultigraph (Fin 2) (Unit ⊕ Unit) :=
  single.disjointSum single

private theorem ends_inl : double.ends (Sum.inl ()) = s(0, 1) :=
  rfl

private theorem ends_inr : double.ends (Sum.inr ()) = s(0, 1) :=
  rfl

/-- Either single edge is a spanning tree. -/
example : double.IsSpanningTree {Sum.inl ()} := by
  refine ⟨Set.injOn_singleton _ _, ?_, ?_⟩
  · have h : fromEdgeSet (double.ends '' {Sum.inl ()}) = pathGraph 2 := by
      ext a b
      rw [Set.image_singleton, ends_inl, fromEdgeSet_adj, Set.mem_singleton_iff, pathGraph_adj]
      fin_cases a <;> fin_cases b <;> simp
    rw [h]
    exact isTree_pathGraph_add_one 1
  · simp

/-- The two parallel edges together are not a spanning tree: they share their endpoints. -/
example : ¬ double.IsSpanningTree Set.univ := by
  rintro ⟨hinj, -, -⟩
  exact Sum.inl_ne_inr
    (hinj (Set.mem_univ (Sum.inl ())) (Set.mem_univ (Sum.inr ())) (ends_inl.trans ends_inr.symm))

/-- No edge lies within a nonempty proper vertex set of `double`. -/
private theorem edgesWithin_eq_empty {S : Set (Fin 2)} (hS : S ⊂ Set.univ) :
    double.edgesWithin S = ∅ := by
  ext e
  simp only [edgesWithin, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  intro h
  apply hS.ne
  ext v
  simp only [Set.mem_univ, iff_true]
  apply h
  rw [inc_iff]
  rcases e with ⟨⟨⟩⟩ | ⟨⟨⟩⟩
  · rw [ends_inl]; fin_cases v <;> simp
  · rw [ends_inr]; fin_cases v <;> simp

/-- Weight `1/2` on each parallel edge lies in the spanning tree polytope. -/
example : (fun _ => (1 / 2 : ℝ)) ∈ double.spanningTreePolytope := by
  refine ⟨fun _ => by norm_num, ?_, ?_⟩
  · simp [edgeSum]
    norm_num
  · intro S hS hSu
    rw [edgesWithin_eq_empty hSu]
    have h1 : 0 < S.ncard := (Set.ncard_pos (Set.toFinite S)).2 hS
    have h2 : (1 : ℝ) ≤ S.ncard := by exact_mod_cast h1
    simp [edgeSum]
    linarith

/-- Weight `1` on each parallel edge violates the total-weight equation `|V| - 1 = 1`. -/
example : (fun _ => (1 : ℝ)) ∉ double.spanningTreePolytope := by
  rintro ⟨-, h, -⟩
  simp [edgeSum] at h
  norm_num at h

open scoped NNReal

-- The optimum on a triangle with unit capacities is 3/2, not the size (one) of a
-- largest integral packing. The three spanning trees omit three different edges.
private def triangle : EdgeIndexedMultigraph (Fin 3) (Fin 3) where
  ends i := s(i, i + 1)
  loopless := by decide

private abbrev TriTree := {T : Set (Fin 3) // triangle.IsSpanningTree T}

private def omitEdge (i : Fin 3) : TriTree := by
  refine ⟨{i}ᶜ, (by decide : Function.Injective triangle.ends).injOn, ?_, ?_⟩
  · let p := Equiv.addRight (-i - 1)
    have h : fromEdgeSet (triangle.ends '' {i}ᶜ) = (pathGraph 3).comap p := by
      ext u v
      rw [fromEdgeSet_adj, Set.mem_image, comap_adj, pathGraph_adj]
      change ((∃ x : Fin 3, x ≠ i ∧ s(x, x + 1) = s(u, v)) ∧ u ≠ v) ↔ _
      exact (by decide : ∀ i u v : Fin 3,
        ((∃ x : Fin 3, x ≠ i ∧ s(x, x + 1) = s(u, v)) ∧ u ≠ v) ↔
          (u + (-i - 1)).val + 1 = (v + (-i - 1)).val ∨
          (v + (-i - 1)).val + 1 = (u + (-i - 1)).val) i u v
    rw [h]; exact (Iso.comap p (pathGraph 3)).isTree_iff.mpr (isTree_pathGraph_add_one 2)
  · simp [Set.ncard_compl]

private noncomputable def triangleTrees : Fin 3 ≃ TriTree :=
  Equiv.ofBijective omitEdge <| by
    constructor
    · intro i j h
      have eq := congrArg (fun T : TriTree ↦ T.valᶜ) h
      simpa [omitEdge] using eq
    · intro t
      have size : t.valᶜ.ncard = 1 := by rw [Set.ncard_compl, t.property.2.2]; simp
      obtain ⟨i, hi⟩ := Set.ncard_eq_one.mp size
      refine ⟨i, Subtype.ext ?_⟩
      change {i}ᶜ = t.val; rw [← hi, compl_compl]

private theorem omit_mem (e i : Fin 3) : e ∈ (triangleTrees i).val ↔ e ≠ i := by
  change e ∈ ({i}ᶜ : Set (Fin 3)) ↔ e ≠ i; rfl

example : IsGreatest {p : ℝ≥0 | ∃ y, triangle.IsFractionalTreePacking (fun _ ↦ 1) y ∧
    (∑' t, y t) = p} (3 / 2) := by
  classical
  let _ := Fintype.ofFinite TriTree
  constructor
  · refine ⟨fun _ ↦ 1 / 2, ?_, ?_⟩
    · intro e
      rw [← tsum_fintype (L := SummationFilter.unconditional _), ← triangleTrees.tsum_eq,
        tsum_fintype]
      simp only [omit_mem]; fin_cases e <;> norm_num [Fin.sum_univ_three]
    · rw [← triangleTrees.tsum_eq, tsum_fintype]; norm_num
  · rintro p ⟨y, pack, rfl⟩
    have cap := triangle.packingValue_mul_treeSize_le pack
    norm_num at cap
    rw [tsum_fintype]
    apply (le_div_iff₀ (by norm_num : (0 : ℝ≥0) < 2)).mpr
    rwa [mul_comm]

-- With a single vertex the empty spanning tree can be assigned any nonnegative weight.
private def singleVertex : EdgeIndexedMultigraph Unit Empty where
  ends := Empty.elim
  loopless e := e.elim

example (B : ℝ≥0) : ∃ y, singleVertex.IsFractionalTreePacking (fun e ↦ e.elim) y ∧
    B < ∑' T, y T :=
  singleVertex.exists_treePackingValue_gt_of_card_one _ (by simp) B

-- With two isolated vertices the tree family, rather than just its unique tree, is empty.
private def noEdges : EdgeIndexedMultigraph (Fin 2) Empty := ⟨Empty.elim, fun e ↦ e.elim⟩

example : IsGreatest {p : ℝ≥0 | ∃ y, noEdges.IsFractionalTreePacking (fun e ↦ e.elim) y ∧
    (∑' T, y T) = p} 0 := by
  apply noEdges.isGreatest_treePackingValue_zero_of_no_tree
  intro T h
  have size := h.2.2
  simp at size

-- A unit-capacity integral family on the triangle cannot have two members: between
-- their two omitted edges there is still a third edge which neither tree omits.
example {I : Type*} [Finite I] (family : I → TriTree)
    (h : ∀ e, Nat.card {i : I // e ∈ (family i).val} ≤ 1) : Subsingleton I := by
  have disj := (triangle.unit_treeLoads_iff_pairwiseDisjoint family).mp h
  refine ⟨fun i j ↦ ?_⟩; by_contra ne
  obtain ⟨a, ha⟩ := triangleTrees.surjective (family i)
  obtain ⟨b, hb⟩ := triangleTrees.surjective (family j)
  obtain ⟨e, ea, eb⟩ := (by decide : ∀ a b : Fin 3, ∃ e, e ≠ a ∧ e ≠ b) a b
  have d := Set.disjoint_left.mp (disj ne); rw [← ha, ← hb] at d
  exact d ((omit_mem e a).mpr ea) ((omit_mem e b).mpr eb)

-- Splitting either of two parallel edges off gives a different tree. They may both
-- carry a full unit of weight, rather than sharing the budget of one endpoint pair.
private def parallelTree (e : Unit ⊕ Unit) : {T : Set (Unit ⊕ Unit) // double.IsSpanningTree T} := by
  refine ⟨{e}, Set.injOn_singleton _ _, ?_, by simp⟩
  have eq : double.ends e = s(0, 1) := by cases e <;> rfl
  have path : fromEdgeSet (double.ends '' {e}) = pathGraph 2 := by
    ext a b; rw [Set.image_singleton, eq, fromEdgeSet_adj, Set.mem_singleton_iff, pathGraph_adj]
    fin_cases a <;> fin_cases b <;> simp
  rw [path]; exact isTree_pathGraph_add_one 1

example : ∀ e, Nat.card {i : Unit ⊕ Unit // e ∈ (parallelTree i).val} ≤ 1 := by
  apply (double.unit_treeLoads_iff_pairwiseDisjoint parallelTree).mpr
  intro i j ne; exact Set.disjoint_singleton.mpr ne

-- The nontrivial cut of the triangle has capacity 2. At the fractional optimum the
-- cut estimate forces at least 5/4 of tree weight to cross at most twice.
open Classical in
example {y : TriTree → ℝ≥0} (pack : triangle.IsFractionalTreePacking (fun _ ↦ 1) y)
    (val : ∑' t, y t = 3 / 2) :
    5 / 4 ≤ ∑' t, if (({0, 2} : Finset (Fin 3)).filter fun e ↦ e ∈ t.val).card ≤ 2
      then y t else 0 := by
  classical
  have cut : ∀ e : Fin 3, e ∈ ({0, 2} : Finset (Fin 3)) ↔
      ∃ u v, triangle.ends e = s(u, v) ∧ decide (u = 0) ≠ decide (v = 0) := by decide
  have b := triangle.three_mul_packingValue_le_cut_add_twice pack (fun u ↦ decide (u = 0))
    0 1 (by decide) {0, 2} cut
  let Q := ∑' t : TriTree, if (({0, 2} : Finset (Fin 3)).filter fun e ↦ e ∈ t.val).card ≤ 2
    then y t else 0
  change 5 / 4 ≤ Q
  change 3 * (∑' t, y t) ≤ (∑ _e ∈ ({0, 2} : Finset (Fin 3)), (1 : ℝ≥0)) + 2 * Q at b
  rw [val] at b
  norm_num at b
  have h := NNReal.coe_le_coe.mpr b
  apply NNReal.coe_le_coe.mp; push_cast at h ⊢; linarith

-- On a simple tree all positive uniform capacity goes to the one spanning tree. This
-- exercises the retained simple-graph definition, not just the multigraph inequalities.
open MathlibExt.Combinatorics.SimpleGraph.MatrixTreeWanted
open MathlibExt.Combinatorics.SimpleGraph.FractionalSpanningTreePackingsWanted

open Classical in
example {V : Type*} [Fintype V] (G : SimpleGraph V) (h : G.IsTree) (hn : 2 ≤ Fintype.card V)
    (c : ℝ≥0) (hc : 0 < c) :
    (treePackingNumber G (fun _ ↦ c) h.connected hn (fun _ ↦ hc)).val = c := by
  classical
  let Tree := {T : G.Subgraph // IsSpanningTree T}
  let g := spanningTreeSubgraphEquiv G
  let t : Tree := g.symm ⟨G, le_rfl, h⟩
  have all (s : Tree) : s = t := by
    apply g.injective; change g s = g (g.symm _); rw [Equiv.apply_symm_apply]; apply Subtype.ext
    exact le_antisymm (g s).property.1 ((isTree_iff_minimal_connected.mp h).2
      (g s).property.2.connected (g s).property.1)
  let _ : Unique Tree := ⟨⟨t⟩, all⟩
  have has := h.ncard_edgeSet_add_one
  rw [Nat.card_eq_fintype_card] at has
  obtain ⟨e, he⟩ := (Set.ncard_pos (Set.toFinite _)).mp (by omega : 0 < G.edgeSet.ncard)
  have use : e ∈ t.val.edgeSet := by
    rw [← t.val.edgeSet_spanningCoe]; exact he
  apply (treePackingNumber G (fun _ ↦ c) h.connected hn (fun _ ↦ hc)).property.unique
  constructor
  · refine ⟨fun _ ↦ c, fun e ↦ ?_, ?_⟩
    · change (∑' j : Tree, if e.val ∈ j.val.edgeSet then c else 0) ≤ c
      rw [tsum_fintype, Fintype.sum_unique]; split <;> simp
    · change (∑' _ : Tree, c) = c; rw [tsum_fintype, Fintype.sum_unique]
  · rintro v ⟨y, feasible, rfl⟩
    have bound := feasible ⟨e, he⟩
    change (∑' j : Tree, if e ∈ j.val.edgeSet then y j else 0) ≤ c at bound
    change (∑' j : Tree, y j) ≤ c
    simp only [tsum_fintype, Fintype.sum_unique] at bound ⊢
    simpa [show e ∈ (default : Tree).val.edgeSet from use] using bound

end MathlibExtTest.SpanningTreePolytope
