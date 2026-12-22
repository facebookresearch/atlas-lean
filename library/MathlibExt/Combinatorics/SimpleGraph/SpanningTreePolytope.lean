/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.EdgeIndexedMultigraph
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Instances.NNReal.Lemmas
public import MathlibExt.Combinatorics.SimpleGraph.MatrixTree
import Mathlib.Data.Set.Pairwise.Basic
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.Monoid

/-! # The spanning tree polytope of an edge-indexed multigraph

Edges within a vertex set, coordinate sums over edge sets, indexed spanning trees and the
spanning tree polytope of a finite edge-indexed multigraph. Parallel edges keep distinct
identities. Edmonds' theorem that the polytope is the convex hull of the spanning-tree
indicator vectors is stated, with its proof deferred, in
`WantedExt.ComputerScience.SpanningTreePolytopeWanted`.

Fractional packings assign weights to whole spanning trees while enforcing a separate
capacity at each edge. Their feasible region is compact when every tree contains an edge.
The cut estimate follows by counting the load on crossing edges in two orders.
-/

@[expose] public section

open scoped BigOperators

namespace SimpleGraph.EdgeIndexedMultigraph

/-- The edge identities whose endpoints both belong to `S`. -/
def edgesWithin {V E : Type*} (G : EdgeIndexedMultigraph V E) (S : Set V) : Set E :=
  {e | ∀ v, G.Inc v e → v ∈ S}

/-- The sum of the coordinates of `z` over the finite edge set `F`. -/
noncomputable def edgeSum {E : Type*} [Fintype E] (z : E → ℝ) (F : Set E) : ℝ := by
  classical
  exact ∑ e ∈ F.toFinset, z e

/-- An indexed spanning tree has distinct endpoint pairs, forms a tree on all vertices,
and has exactly one fewer edge than vertices. -/
def IsSpanningTree {V E : Type*} [Fintype V] (G : EdgeIndexedMultigraph V E)
    (T : Set E) : Prop :=
  Set.InjOn G.ends T ∧ (fromEdgeSet (G.ends '' T)).IsTree ∧
    T.ncard = Fintype.card V - 1

/-- Nonnegative edge vectors of total weight `|V| - 1`, with weight at most `|S| - 1`
on the edges inside each nonempty proper vertex set `S`. -/
noncomputable def spanningTreePolytope {V E : Type*} [Fintype V] [Fintype E]
    (G : EdgeIndexedMultigraph V E) : Set (E → ℝ) :=
  {z | (∀ e, 0 ≤ z e) ∧ edgeSum z Set.univ = (Fintype.card V : ℝ) - 1 ∧
    ∀ S : Set V, S.Nonempty → S ⊂ Set.univ →
      edgeSum z (G.edgesWithin S) ≤ (S.ncard : ℝ) - 1}

end SimpleGraph.EdgeIndexedMultigraph

/-! ### Fractional spanning-tree packings -/

open scoped NNReal

-- Every coordinate is bounded by the capacity of any one edge of its tree. This also
-- works on an empty family of trees. An empty tree, in contrast, gives an unbounded ray.
open Classical in
private theorem greatestPacking {E T : Type*} [Finite T] (uses : T → Set E) (cap : E → ℝ≥0)
    (inh : ∀ t, (uses t).Nonempty) :
    ∃ m : ℝ≥0, IsGreatest {v | ∃ y : T → ℝ≥0,
      (∀ e, (∑' t, if e ∈ uses t then y t else 0) ≤ cap e) ∧ (∑' t, y t) = v} m := by
  classical
  let _ := Fintype.ofFinite T
  choose edge he using inh
  let feasible : Set (T → ℝ≥0) := {y | ∀ e, (∑ t, if e ∈ uses t then y t else 0) ≤ cap e}
  have closed : IsClosed feasible := by
    rw [show feasible = ⋂ e, {y : T → ℝ≥0 | (∑ t, if e ∈ uses t then y t else 0) ≤ cap e} by
      ext x; simp [feasible]]
    apply isClosed_iInter; intro e; apply isClosed_le _ continuous_const
    apply continuous_finsetSum; intro t _; by_cases h : e ∈ uses t
    · simpa [h] using (continuous_apply t : Continuous fun y : T → ℝ≥0 ↦ y t)
    · simpa [h] using (continuous_const : Continuous fun _ : T → ℝ≥0 ↦ (0 : ℝ≥0))
  have bound : feasible ⊆ Set.Icc 0 (cap ∘ edge) := by
    intro y hy; refine ⟨fun _ ↦ zero_le, fun t ↦ ?_⟩
    calc y t = (if edge t ∈ uses t then y t else 0) := by simp [he t]
         _ ≤ ∑ s, if edge t ∈ uses s then y s else 0 :=
           Finset.single_le_sum (f := fun s ↦ if edge t ∈ uses s then y s else 0)
             (fun _ _ ↦ zero_le) (Finset.mem_univ t)
         _ ≤ _ := hy (edge t)
  have compact := isCompact_Icc.of_isClosed_subset closed bound
  have ne : feasible.Nonempty := ⟨0, fun e ↦ by simp⟩
  obtain ⟨y, hy, best⟩ := compact.exists_isMaxOn ne
    (f := fun y : T → ℝ≥0 ↦ ∑ t, y t)
    (continuous_finsetSum _ (fun t _ ↦ continuous_apply t)).continuousOn
  simp only [tsum_fintype]
  refine ⟨_, ⟨y, hy, rfl⟩, ?_⟩
  rintro _ ⟨z, hz, rfl⟩; exact best hz

namespace SimpleGraph.EdgeIndexedMultigraph

open Classical in
/-- **Fractional spanning-tree packings.**
In a finite multigraph, a nonnegative weight on each spanning tree is feasible if, for every
edge, the weights of trees containing that edge sum to at most its capacity. Parallel edges
have separate budgets.

Source: D. R. Karger, [*Minimum Cuts in Near-Linear Time*, §2.1, Definition 2.2, p. 5](https://arxiv.org/pdf/cs/9812007#page=5). -/
def IsFractionalTreePacking {V E : Type*} [Fintype V] [Finite E] (G : EdgeIndexedMultigraph V E)
    (w : E → ℝ≥0) (y : {T : Set E // G.IsSpanningTree T} → ℝ≥0) : Prop := by
  classical
  let _ := Fintype.ofFinite {T : Set E // G.IsSpanningTree T}
  exact ∀ e, (∑ T, if e ∈ T.val then y T else 0) ≤ w e

open Classical in
private theorem packing_iff {V E : Type*} [Fintype V] [Finite E] (G : EdgeIndexedMultigraph V E)
    (w : E → ℝ≥0) (y : {T : Set E // G.IsSpanningTree T} → ℝ≥0) : G.IsFractionalTreePacking w y ↔
      ∀ e, (∑' T, if e ∈ T.val then y T else 0) ≤ w e := by
  classical
  let _ := Fintype.ofFinite {T : Set E // G.IsSpanningTree T}
  simp only [IsFractionalTreePacking, tsum_fintype]

/-- **Attainment of the fractional spanning-tree packing number.**
On at least two vertices with finitely many edge identities, the total weight of a feasible
fractional spanning-tree packing has a greatest value. Zero capacities and disconnected
graphs are allowed.

Source: Karger, [§2.1, Definition 2.2 and Corollary 2.4, p. 5](https://arxiv.org/pdf/cs/9812007#page=5),
for packing values and the use of maximum packings. Attainment with degenerate capacities
or no spanning trees is not stated there and is proved here. -/
theorem exists_greatest_treePackingValue {V E : Type*} [Fintype V] [Finite E]
    (G : EdgeIndexedMultigraph V E) (w : E → ℝ≥0) (hn : 2 ≤ Fintype.card V) :
    ∃ m : ℝ≥0, IsGreatest {v | ∃ y, G.IsFractionalTreePacking w y ∧ (∑' T, y T) = v} m := by
  classical
  simp_rw [packing_iff]
  apply greatestPacking (fun T : {T : Set E // G.IsSpanningTree T} ↦ T.val) w
  intro T; apply (Set.ncard_pos (Set.toFinite _)).mp; rw [T.property.2.2]; omega

open Classical in
/-- **One vertex admits fractional spanning-tree packings of unbounded value.**
For a finite loopless multigraph with one vertex and any nonnegative edge capacities,
a feasible packing has total weight greater than any prescribed nonnegative bound.

Source: D. R. Karger, [§2.1, Definition 2.2, p. 5](https://arxiv.org/pdf/cs/9812007#page=5),
for feasibility and value. This one-vertex consequence is proved here. -/
theorem exists_treePackingValue_gt_of_card_one {V E : Type*} [Fintype V] [Finite E]
    (G : EdgeIndexedMultigraph V E) (w : E → ℝ≥0) (hn : Fintype.card V = 1) (B : ℝ≥0) :
    ∃ y, G.IsFractionalTreePacking w y ∧ B < ∑' T, y T := by
  classical
  obtain ⟨u⟩ := Fintype.card_eq_one_iff_nonempty_unique.mp hn
  let _ := u
  let t : {T : Set E // G.IsSpanningTree T} :=
    ⟨∅, Set.injOn_empty _, SimpleGraph.IsTree.of_subsingleton, by simp⟩
  let _ := Fintype.ofFinite {T : Set E // G.IsSpanningTree T}
  refine ⟨fun s ↦ if s = t then B + 1 else 0, (packing_iff G _ _).mpr ?_, by simp [tsum_fintype]⟩
  intro e
  rw [tsum_fintype, Finset.sum_eq_zero]
  · exact zero_le
  · intro s _; by_cases eqn : s = t
    · subst s; simp [t]
    · simp [eqn]

open Classical in
/-- **The maximum packing value is zero when there are no spanning trees.**
If a finite multigraph has no spanning tree, the greatest total weight of a feasible
fractional spanning-tree packing is zero for any nonnegative edge capacities.

Source: D. R. Karger, [§2.1, Definition 2.2, p. 5](https://arxiv.org/pdf/cs/9812007#page=5),
for the packing value. The empty-family case is proved here. -/
theorem isGreatest_treePackingValue_zero_of_no_tree {V E : Type*} [Fintype V] [Finite E]
    (G : EdgeIndexedMultigraph V E) (w : E → ℝ≥0) (empty : ∀ T, ¬ G.IsSpanningTree T) :
    IsGreatest {v | ∃ y, G.IsFractionalTreePacking w y ∧ (∑' T, y T) = v} 0 := by
  classical
  let _ : IsEmpty {T : Set E // G.IsSpanningTree T} := ⟨fun t ↦ empty _ t.2⟩
  refine ⟨⟨0, (packing_iff G _ _).mpr (fun _ ↦ by simp), by simp⟩, ?_⟩
  rintro _ ⟨y, _, rfl⟩; simp

-- The family index counts repeated trees separately, and distinct parallel edges remain distinct.
/-- **Unit-capacity integral tree packings are edge-disjoint families.** For a finite indexed family
of spanning trees of a multigraph on a finite vertex set, each edge occurs in at most one member
exactly when the edge sets of distinct members are disjoint.

Source: Karger, [§2, p. 4 and Definition 2.2, p. 5](https://arxiv.org/pdf/cs/9812007#page=4),
for unweighted tree packings and the integral interpretation of weighted packings. -/
theorem unit_treeLoads_iff_pairwiseDisjoint {V E I : Type*} [Fintype V] [Finite I]
    (G : EdgeIndexedMultigraph V E) (tree : I → {T : Set E // G.IsSpanningTree T}) :
    (∀ e, Nat.card {i : I // e ∈ (tree i).val} ≤ 1) ↔
      Pairwise fun i j ↦ Disjoint (tree i).val (tree j).val := by
  change (∀ e, {i | e ∈ (tree i).val}.ncard ≤ 1) ↔ _
  simpa only [Set.ncard_le_one_iff_subsingleton] using
    (subsingleton_setOfPred_mem_iff_pairwise_disjoint (f := fun i ↦ (tree i).val))

/-- **Total edge capacity bounds the value of a spanning-tree packing.**
Each unit of packed tree weight uses $|V|-1$ units of edge capacity, counted over all edge
identities. Thus $(|V|-1)P$ is at most the sum of the capacities for any packing of value $P$.

Source: Karger, §2, the Nash-Williams–Tutte formula for the maximum tree-packing value
(not read; unverified), applied to the partition of $V$ into single vertices, with
[§2.1, Definition 2.2, p. 5](https://arxiv.org/pdf/cs/9812007#page=5), for weighted packings. -/
theorem packingValue_mul_treeSize_le {V E : Type*} [Fintype V] [Fintype E]
    (G : EdgeIndexedMultigraph V E) {w : E → ℝ≥0}
    {y : {T : Set E // G.IsSpanningTree T} → ℝ≥0} (pack : G.IsFractionalTreePacking w y) :
    (Fintype.card V - 1 : ℕ) * (∑' T, y T) ≤ ∑ e, w e := by
  classical
  let Tree := {T : Set E // G.IsSpanningTree T}
  let _ := Fintype.ofFinite Tree
  rw [tsum_fintype, Finset.mul_sum]
  calc _ = ∑ T : Tree, ∑ e : E, if e ∈ T.val then y T else 0 := by
           apply Finset.sum_congr rfl; intro T _
           rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← T.property.2.2]
           congr 2; rw [Set.ncard_eq_toFinset_card]
           congr 1; ext; simp
       _ = ∑ e, ∑ T : Tree, if e ∈ T.val then y T else 0 := Finset.sum_comm
       _ ≤ _ := Finset.sum_le_sum fun e _ ↦ by
           simpa only [tsum_fintype] using (packing_iff G _ _).mp pack e

open Classical in
-- Edge identities are used in both counts and capacities.
/-- **Cut capacity bounds the mass of trees crossing more than twice.** For a weighted tree packing
of value $P$, a nontrivial cut of capacity $C$ has weight $Q$ on trees with at most two crossing
edges satisfying $3P\le C+2Q$. The inequality also holds for a zero-valued packing.

Source: Karger, [§2.1, Lemma 2.3, p. 5](https://arxiv.org/pdf/cs/9812007#page=5), for the fraction
of packing weight on trees crossing at most twice. This is Lemma 2.3 multiplied through by $2P$; it
also holds when $P = 0$. -/
theorem three_mul_packingValue_le_cut_add_twice {V E : Type*} [Fintype V] [Finite E]
    (G : EdgeIndexedMultigraph V E) {w : E → ℝ≥0}
    {y : {T : Set E // G.IsSpanningTree T} → ℝ≥0} (pack : G.IsFractionalTreePacking w y)
    (X : V → Bool) (a b : V) (hab : X a ≠ X b) (F : Finset E)
    (cut : ∀ e, e ∈ F ↔ ∃ u v, G.ends e = s(u, v) ∧ X u ≠ X v) :
    3 * (∑' T, y T) ≤ (∑ e ∈ F, w e) +
      2 * ∑' T, if (F.filter fun e ↦ e ∈ T.val).card ≤ 2 then y T else 0 := by
  classical
  let Tree := {T : Set E // G.IsSpanningTree T}
  let _ := Fintype.ofFinite Tree
  let count := fun T : Tree ↦ (F.filter fun e ↦ e ∈ T.val).card
  have one (T : Tree) : 1 ≤ count T := by
    by_contra! h
    have empty : (F.filter fun e ↦ e ∈ T.val) = ∅ := Finset.card_eq_zero.mp
      (show count T = 0 by omega)
    let H := fromEdgeSet (G.ends '' T.val)
    have same {u v} (adj : H.Adj u v) : X u = X v := by
      obtain ⟨e, he, eq⟩ := ((fromEdgeSet_adj ..).mp adj).1
      by_contra ne
      have hf := Finset.mem_filter.mpr ⟨(cut e).mpr ⟨u, v, eq, ne⟩, he⟩
      rw [empty] at hf; exact Finset.notMem_empty _ hf
    have path := (H.reachable_iff_reflTransGen a b).mp (T.property.2.1.connected.preconnected a b)
    apply hab
    simpa only [Relation.reflTransGen_eq_self] using
      (Relation.ReflTransGen.lift (p := Eq) X (fun _ _ h ↦ same h) a b path)
  have load : (∑ T : Tree, (count T : ℝ≥0) * y T) ≤ ∑ e ∈ F, w e := by
    calc _ = ∑ T : Tree, ∑ e ∈ F, if e ∈ T.val then y T else 0 := by
           apply Finset.sum_congr rfl; intro T _
           rw [← Finset.sum_filter]; simp [count]
         _ = ∑ e ∈ F, ∑ T : Tree, if e ∈ T.val then y T else 0 := Finset.sum_comm
         _ ≤ _ := Finset.sum_le_sum fun e _ ↦ by
           simpa only [tsum_fintype] using (packing_iff G _ _).mp pack e
  let good := fun T : Tree ↦ if count T ≤ 2 then y T else 0
  have pointwise (T : Tree) : 3 * y T ≤ (count T : ℝ≥0) * y T + 2 * good T := by
    by_cases small : count T ≤ 2
    · rw [show good T = y T by simp [good, small]]
      have h : (1 : ℝ≥0) ≤ count T := by exact_mod_cast one T
      calc 3 * y T = (1 : ℝ≥0) * y T + 2 * y T := by ring
           _ ≤ _ := add_le_add_left (mul_le_mul_of_nonneg_right h zero_le) _
    · rw [show good T = 0 by simp [good, small], mul_zero, add_zero]
      apply mul_le_mul_of_nonneg_right _ zero_le
      exact_mod_cast (by omega : 3 ≤ count T)
  simp only [tsum_fintype]
  change 3 * (∑ T : Tree, y T) ≤ _ + 2 * ∑ T : Tree, good T
  calc _ ≤ ∑ T : Tree, ((count T : ℝ≥0) * y T + 2 * good T) := by
         rw [Finset.mul_sum]; exact Finset.sum_le_sum fun T _ ↦ pointwise T
       _ ≤ _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]; exact add_le_add_left load _

end SimpleGraph.EdgeIndexedMultigraph

namespace MathlibExt.Combinatorics.SimpleGraph.FractionalSpanningTreePackingsWanted

open MatrixTreeWanted
open scoped NNReal

open Classical in
private theorem positiveMaximum {V : Type*} [Fintype V] (G : _root_.SimpleGraph V)
    (w : G.edgeSet → ℝ≥0) (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) (hw : ∀ e, 0 < w e) :
    ∃ m : ℝ≥0, IsGreatest {v | ∃ y : {T : G.Subgraph // IsSpanningTree T} → ℝ≥0,
      (∀ e : G.edgeSet, (∑' T, if e.val ∈ T.val.edgeSet then y T else 0) ≤ w e) ∧
        (∑' T, y T) = v} m ∧ 0 < m := by
  classical
  let Tree := {T : G.Subgraph // IsSpanningTree T}
  let uses := fun T : Tree ↦ {e : G.edgeSet | e.val ∈ T.val.edgeSet}
  have hit (T : Tree) : (uses T).Nonempty := by
    have ht := ((_root_.SimpleGraph.Iso.isTree_iff
      (T.val.spanningCoeEquivCoeOfSpanning T.property.1)).mpr T.property.2).ncard_edgeSet_add_one
    rw [T.val.edgeSet_spanningCoe, Nat.card_eq_fintype_card] at ht
    obtain ⟨e, he⟩ := (Set.ncard_pos (Set.toFinite _)).mp (by omega : 0 < T.val.edgeSet.ncard)
    exact ⟨⟨e, T.val.edgeSet_subset he⟩, he⟩
  obtain ⟨m, hm⟩ := greatestPacking uses w hit
  refine ⟨m, hm, ?_⟩
  obtain ⟨H, hle, hTree⟩ := hconn.exists_isTree_le
  let t : Tree := (spanningTreeSubgraphEquiv G).symm ⟨H, hle, hTree⟩
  obtain ⟨e, _⟩ := hit t
  obtain ⟨a, _, hmin⟩ := Finset.univ.exists_min_image w ⟨e, Finset.mem_univ e⟩
  apply (hw a).trans_le
  apply hm.2
  let _ := Fintype.ofFinite Tree
  refine ⟨fun k ↦ if k = t then w a else 0, ?_, by simp [tsum_fintype]⟩
  intro k; rw [tsum_fintype]
  calc (∑ j : Tree, if k ∈ uses j then (if j = t then w a else 0) else 0) ≤
      ∑ j : Tree, if j = t then w a else 0 := by
        apply Finset.sum_le_sum; intro i hi; split <;> simp
    _ = w a := by simp
    _ ≤ w k := hmin k (Finset.mem_univ k)

open Classical in
/-- **Fractional spanning-tree packing number.**
For a finite connected simple graph $G$ on at least two vertices with strictly positive edge
capacities, $\tau(G)$ is the greatest achievable total weight of a fractional spanning-tree
packing. Such a packing assigns nonnegative weights to spanning trees; for each edge, the
sum of weights of trees containing it is at most its capacity.

Source: D. R. Karger, *Minimum Cuts in Near-Linear Time*,
[§2.1, Definition 2.2, p. 5](https://arxiv.org/pdf/cs/9812007#page=5), for the capacity
constraints and packing value. Attainment in the stated setting is proved here. -/
noncomputable def treePackingNumber {V : Type*} [Fintype V] (G : _root_.SimpleGraph V)
    (w : G.edgeSet → ℝ≥0) (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V)
    (hw : ∀ e, 0 < w e) :
    {τ : ℝ≥0 // IsGreatest
      {v | ∃ y : {T : G.Subgraph // IsSpanningTree T} → ℝ≥0,
        (∀ e : G.edgeSet, (∑' T, if e.val ∈ T.val.edgeSet then y T else 0) ≤ w e) ∧
          (∑' T, y T) = v} τ} :=
  ⟨sSup {v | ∃ y : {T : G.Subgraph // IsSpanningTree T} → ℝ≥0,
    (∀ e : G.edgeSet, (∑' T, if e.val ∈ T.val.edgeSet then y T else 0) ≤ w e) ∧
        (∑' T, y T) = v}, by
    obtain ⟨m, hm, _⟩ := positiveMaximum G w hconn hcard hw
    rwa [hm.csSup_eq]⟩

/-- **Positive capacities give a positive spanning-tree packing number.** For a finite connected
simple graph on at least two vertices with strictly positive edge capacities, the packing number
$\tau(G)$ is positive.

Source: Karger, §2, Theorem 2.1 (Nash-Williams), extended to weighted packings in §2.1
(not read; unverified): a tree packing of value at least half the minimum cut, which is positive
under these hypotheses. Karger,
[§2.1, Definition 2.2, p. 5](https://arxiv.org/pdf/cs/9812007#page=5), for the capacity
inequalities. -/
theorem treePackingNumber_pos {V : Type*} [Fintype V] (G : _root_.SimpleGraph V)
    (w : G.edgeSet → ℝ≥0) (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) (hw : ∀ e, 0 < w e) :
    0 < (treePackingNumber G w hconn hcard hw).val := by
  obtain ⟨m, hm, pos⟩ := positiveMaximum G w hconn hcard hw
  rwa [(treePackingNumber G w hconn hcard hw).property.unique hm]

end MathlibExt.Combinatorics.SimpleGraph.FractionalSpanningTreePackingsWanted
