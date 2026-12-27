/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all Domains.Biology.Phylogenetics.UnrootedSplitBalance

/-!
# Tests for split sizes and the balance of unrooted trees

The six- and eight-taxon trees of the first two sections are built from their clusters seen from
taxon `0` (a binary hierarchy on the other taxa), the trees of the last two sections from explicit
graphs.

* Six taxa: the tree whose clusters form the chain `{1, …, 5} ⊃ {2, …, 5} ⊃ {3, 4, 5} ⊃ {4, 5}`
  (the caterpillar with spine from leaf `0` to leaf `5`) has the split size sequence `(2, 2, 3)`,
  the caterpillar sequence `⌊(i + 3)/2⌋`.
* Eight taxa: the two trees of Example 2 of M. Fischer and V. Liebscher, *On the Balance of
  Unrooted Trees*, arXiv:1510.07882v1 (2015), p. 9, one balanced on the edge `0123 | 4567` with
  sequence `(2, 2, 2, 2, 4)`, the other balanced on a vertex with sequence `(2, 2, 2, 3, 3)`.
  Neither is more balanced than the other, the threshold functionals at `3` and at `4` order them
  in opposite ways, they have `8 - 3 = 5` non-trivial splits, and their largest split sizes `4` and
  `3` attain the two bounds `⌊8/2⌋` and `⌈8/3⌉`.
* Six taxa again: a graph with spine `6 – 7 – 8 – 9` is a binary phylogenetic tree, its distances
  are checked against a table, and it is a caterpillar (`IsCaterpillar`), so
  `splitSizeSeq_of_isCaterpillar` gives its split size sequence `(2, 2, 3)` and
  `splitFunctional_le_of_isCaterpillar` makes it a maximizer, among binary trees on six taxa, of
  every non-decreasing split-size functional. It is not semi-regular (`IsSemiRegular`): at the two
  middle vertices of the spine, each side has a single leaf and a cherry.
* Unresolved trees: as unrooted phylogenetic trees (`UnrootedPhyloTree`), that caterpillar is a
  binary caterpillar (`IsBinaryCaterpillar`) with three non-trivial splits, of sizes `2, 3, 2`,
  while the tree with two inner vertices of degree four, joined by an edge and carrying the leaves
  `0, 1, 2` and `3, 4, 5`, has the single non-trivial split `{0, 1, 2} | {3, 4, 5}` and is not a
  binary caterpillar. For `f` with `f(2) = 0` and `f(3) = 1`, non-negative and strictly increasing
  on `{2, 3}`, both trees have `Φ_f = 1`.
-/

namespace DomainsTest.Biology.Phylogenetics.UnrootedSplitBalance

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits
open Domains.Biology.Phylogenetics.UnrootedSplitBalance

-- The trees of the first two sections are built from their clusters with `exists_clusterSet_eq`,
-- the construction used in the tests of `Splits` and `MultipleConsensusTrees`.

/-! ### A caterpillar on six taxa -/

/-- The clusters, seen from taxon `0`, of the caterpillar with spine from leaf `0` to leaf `5`:
the other taxa, the tails `{k, …, 5}` for `k = 2, 3, 4`, and the singletons. -/
def chainClusters : Finset (Finset (Fin 6)) :=
  insert (Finset.univ.erase 0) ((({2, 3, 4} : Finset (Fin 6)).image fun k =>
    Finset.univ.filter (k ≤ ·)) ∪ (Finset.univ.erase 0).image ({·}))

/-- The tree with the clusters `chainClusters` seen from taxon `0`; they form a binary
hierarchy on the other taxa, which the kernel checks. -/
noncomputable def chainTree : UnrootedBinaryTree (Fin 6) :=
  (exists_clusterSet_eq 0 chainClusters (by
    unfold IsBinaryHierarchy
    and_intros <;> decide +kernel)).choose

theorem clusterSet_chainTree : clusterSet chainTree 0 = chainClusters :=
  Exists.choose_spec (p := fun T => clusterSet T 0 = chainClusters) _

-- Its split size sequence is the caterpillar sequence on six taxa.
theorem splitSizeSeq_chainTree : splitSizeSeq chainTree = [2, 2, 3] := by
  rw [splitSizeSeq_eq_sort_clusterSet chainTree 0, clusterSet_chainTree]
  have h : (chainClusters.filter fun C => 2 ≤ C.card ∧ 2 ≤ Cᶜ.card).val.map
      (fun C => min C.card Cᶜ.card) = ↑[2, 2, 3] := by
    decide +kernel
  rw [h, Multiset.coe_sort, List.mergeSort_eq_self _ (by simp)]

example : splitSizeSeq chainTree = (List.range (6 - 3)).map fun i => (i + 4) / 2 := by
  rw [splitSizeSeq_chainTree]
  decide

/-! ### The two trees of Example 2 on eight taxa -/

/-- Clusters seen from taxon `0` of the tree balanced on the edge `0123 | 4567`, with cherries
`01`, `23`, `45` and `67`: the other taxa, five larger clusters and the singletons. -/
def edgeClusters : Finset (Finset (Fin 8)) :=
  insert (Finset.univ.erase 0) ({{2, 3, 4, 5, 6, 7}, {2, 3}, {4, 5, 6, 7}, {4, 5}, {6, 7}} ∪
    (Finset.univ.erase 0).image ({·}))

/-- Clusters seen from taxon `0` of the tree balanced on the vertex joining `012`, `34` and
`567`: the other taxa, five larger clusters and the singletons. -/
def vertexClusters : Finset (Finset (Fin 8)) :=
  insert (Finset.univ.erase 0) ({{2, 3, 4, 5, 6, 7}, {3, 4, 5, 6, 7}, {3, 4}, {5, 6, 7}, {5, 6}} ∪
    (Finset.univ.erase 0).image ({·}))

theorem isBinaryHierarchy_example2 :
    IsBinaryHierarchy (Finset.univ.erase (0 : Fin 8)) edgeClusters ∧
      IsBinaryHierarchy (Finset.univ.erase (0 : Fin 8)) vertexClusters := by
  unfold IsBinaryHierarchy
  and_intros <;> decide +kernel

/-- The tree balanced on an edge. -/
noncomputable def edgeTree : UnrootedBinaryTree (Fin 8) :=
  (exists_clusterSet_eq 0 edgeClusters isBinaryHierarchy_example2.1).choose

/-- The tree balanced on a vertex. -/
noncomputable def vertexTree : UnrootedBinaryTree (Fin 8) :=
  (exists_clusterSet_eq 0 vertexClusters isBinaryHierarchy_example2.2).choose

theorem clusterSet_edgeTree : clusterSet edgeTree 0 = edgeClusters :=
  Exists.choose_spec (p := fun T => clusterSet T 0 = edgeClusters) _

theorem clusterSet_vertexTree : clusterSet vertexTree 0 = vertexClusters :=
  Exists.choose_spec (p := fun T => clusterSet T 0 = vertexClusters) _

theorem splitSizeSeq_edgeTree : splitSizeSeq edgeTree = [2, 2, 2, 2, 4] := by
  rw [splitSizeSeq_eq_sort_clusterSet edgeTree 0, clusterSet_edgeTree]
  have h : (edgeClusters.filter fun C => 2 ≤ C.card ∧ 2 ≤ Cᶜ.card).val.map
      (fun C => min C.card Cᶜ.card) = ↑[2, 2, 2, 2, 4] := by
    decide +kernel
  rw [h, Multiset.coe_sort, List.mergeSort_eq_self _ (by simp)]

theorem splitSizeSeq_vertexTree : splitSizeSeq vertexTree = [2, 2, 2, 3, 3] := by
  rw [splitSizeSeq_eq_sort_clusterSet vertexTree 0, clusterSet_vertexTree]
  have h : (vertexClusters.filter fun C => 2 ≤ C.card ∧ 2 ≤ Cᶜ.card).val.map
      (fun C => min C.card Cᶜ.card) = ↑[2, 2, 2, 3, 3] := by
    decide +kernel
  rw [h, Multiset.coe_sort, List.mergeSort_eq_self _ (by simp)]

-- Neither tree is more balanced than the other: the sequences cross.
example : ¬ MoreBalanced edgeTree vertexTree ∧ ¬ MoreBalanced vertexTree edgeTree := by
  unfold MoreBalanced
  rw [splitSizeSeq_edgeTree, splitSizeSeq_vertexTree]
  simp

-- The threshold functional at `4` is larger on the edge-balanced tree, the one at `3` on the
-- vertex-balanced tree (the values `1 > 0` and `1 < 2` of Example 2).
example : splitFunctional (fun k => if 4 ≤ k then 1 else 0) edgeTree = 1 ∧
    splitFunctional (fun k => if 4 ≤ k then 1 else 0) vertexTree = 0 ∧
    splitFunctional (fun k => if 3 ≤ k then 1 else 0) edgeTree = 1 ∧
    splitFunctional (fun k => if 3 ≤ k then 1 else 0) vertexTree = 2 := by
  simp only [splitFunctional_eq_sum, splitSizeSeq_edgeTree, splitSizeSeq_vertexTree]
  norm_num

-- So no non-negative non-decreasing functional comparison can hold both ways, as Theorem 2 says.
example : ∃ f : ℕ → ℝ, (∀ k ∈ Set.Icc 2 (Fintype.card (Fin 8) / 2), 0 ≤ f k) ∧
    MonotoneOn f (Set.Icc 2 (Fintype.card (Fin 8) / 2)) ∧
      splitFunctional f vertexTree < splitFunctional f edgeTree := by
  refine ⟨fun k => if 4 ≤ k then 1 else 0, fun k _ => by dsimp only; split_ifs <;> norm_num,
    fun a _ b _ hab => ?_, ?_⟩
  · dsimp only
    split_ifs with h1 h2 h2
    · exact le_rfl
    · omega
    · norm_num
    · exact le_rfl
  · simp only [splitFunctional_eq_sum, splitSizeSeq_edgeTree, splitSizeSeq_vertexTree]
    norm_num

-- Both trees have `8 - 3 = 5` non-trivial splits.
example : (nontrivialSplits edgeTree).card = 5 := card_nontrivialSplits edgeTree

-- The largest split sizes attain the bounds of Lemma 5: `⌊8/2⌋ = 4` and `⌈8/3⌉ = 3`.
example : (splitSizeSeq edgeTree).getLast? = some (8 / 2) ∧
    (splitSizeSeq vertexTree).getLast? = some 3 ∧ 8 ≤ 3 * 3 := by
  rw [splitSizeSeq_edgeTree, splitSizeSeq_vertexTree]
  simp

/-! ### An explicit caterpillar on six taxa -/

/-- The edges of a caterpillar on the vertices `Fin 10`: the leaves `0, …, 5` and the spine
`6 – 7 – 8 – 9`, with the leaves `0, 1` at `6`, `2` at `7`, `3` at `8` and `4, 5` at `9`. -/
def caterpillarEdges : List (Fin 10 × Fin 10) :=
  [(0, 6), (1, 6), (6, 7), (2, 7), (7, 8), (3, 8), (8, 9), (4, 9), (5, 9)]

/-- The caterpillar graph with the edges `caterpillarEdges`. -/
def caterpillarGraph : SimpleGraph (Fin 10) :=
  SimpleGraph.fromRel fun a b => (a, b) ∈ caterpillarEdges

instance instDecidableRelCaterpillarGraphAdj : DecidableRel caterpillarGraph.Adj := fun a b =>
  decidable_of_iff (a ≠ b ∧ ((a, b) ∈ caterpillarEdges ∨ (b, a) ∈ caterpillarEdges))
    (SimpleGraph.fromRel_adj (fun a b => (a, b) ∈ caterpillarEdges) a b).symm

/-- The position on the spine of a spine vertex, or of the spine vertex carrying a leaf. -/
def spinePosition (v : Fin 10) : ℕ := [0, 0, 1, 2, 3, 3, 0, 1, 2, 3].getD v 0

/-- The distances of `caterpillarGraph`: the gap along the spine, plus one step at each end that
is a leaf. -/
def caterpillarDist (u v : Fin 10) : ℕ :=
  if u = v then 0 else
    (max (spinePosition u) (spinePosition v) - min (spinePosition u) (spinePosition v)) +
      (if u.val < 6 then 1 else 0) + (if v.val < 6 then 1 else 0)

-- A table in which every vertex other than `u` has a neighbour one step closer to `u` gives
-- paths from `u`, so it bounds the distance from above.
private theorem reachable_and_dist_le_of_table {V : Type} {G : SimpleGraph V} (D : V → V → ℕ)
    (hstep : ∀ u v, u ≠ v → ∃ w, G.Adj w v ∧ D u w + 1 = D u v) (u v : V) :
    G.Reachable u v ∧ G.dist u v ≤ D u v := by
  induction hk : D u v using Nat.strong_induction_on generalizing v with
  | _ k ih =>
    by_cases huv : u = v
    · subst huv
      exact ⟨.rfl, by simp⟩
    · obtain ⟨w, hw, hd⟩ := hstep u v huv
      obtain ⟨hr, hle⟩ := ih (D u w) (by omega) w rfl
      obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
      refine ⟨hr.trans hw.reachable, (SimpleGraph.dist_le (p.concat hw)).trans ?_⟩
      rw [SimpleGraph.Walk.length_concat, hp]
      omega

-- A function vanishing at `u` that grows by at most one along each edge bounds the distance
-- from `u` from below.
private theorem le_dist_of_step_le {V : Type} {G : SimpleGraph V} (hG : G.Connected)
    (φ : V → ℕ) {u : V} (hu : φ u = 0) (hφ : ∀ a b, G.Adj a b → φ b ≤ φ a + 1) (v : V) :
    φ v ≤ G.dist u v := by
  have key : ∀ w (p : G.Walk w v), φ v ≤ φ w + p.length := by
    intro w p
    induction p with
    | nil => simp
    | cons h q ih =>
      rw [SimpleGraph.Walk.length_cons]
      have := hφ _ _ h
      omega
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist u v
  have := key u p
  omega

theorem caterpillarGraph_connected : caterpillarGraph.Connected :=
  ⟨fun u v => (reachable_and_dist_le_of_table caterpillarDist (by decide) u v).1⟩

theorem caterpillarGraph_dist (u v : Fin 10) : caterpillarGraph.dist u v = caterpillarDist u v := by
  have hstep : ∀ u a b : Fin 10, caterpillarGraph.Adj a b →
      caterpillarDist u b ≤ caterpillarDist u a + 1 := by
    decide
  exact le_antisymm (reachable_and_dist_le_of_table caterpillarDist (by decide) u v).2
    (le_dist_of_step_le caterpillarGraph_connected (caterpillarDist u) (by simp [caterpillarDist])
      (hstep u) v)

theorem caterpillarGraph_isBinaryPhylogeneticTree :
    Cslib.Bioinformatics.Phylogenetics.NeighborJoining.IsBinaryPhylogeneticTree caterpillarGraph
      (Fin.castLE (by norm_num) : Fin 6 → Fin 10) := by
  refine ⟨?_, Fin.castLE_injective _, fun v => ?_, fun v hv => ?_⟩
  · rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨caterpillarGraph_connected, ?_⟩
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
    decide
  · constructor
    · intro h
      fin_cases v <;> first
        | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩ | exact ⟨4, rfl⟩
        | exact ⟨5, rfl⟩ | exact absurd h (by decide)
    · rintro ⟨i, rfl⟩
      fin_cases i <;> decide
  · fin_cases v <;> first
      | exact absurd ⟨0, rfl⟩ hv | exact absurd ⟨1, rfl⟩ hv | exact absurd ⟨2, rfl⟩ hv
      | exact absurd ⟨3, rfl⟩ hv | exact absurd ⟨4, rfl⟩ hv | exact absurd ⟨5, rfl⟩ hv | decide

/-- The caterpillar on the taxa `Fin 6`, taxon `x` on the vertex `x`. -/
noncomputable def caterpillarTree : UnrootedBinaryTree (Fin 6) :=
  Cslib.Bioinformatics.Phylogenetics.TreeBridge.toUnrootedBinaryTree
    caterpillarGraph_isBinaryPhylogeneticTree

-- It is a caterpillar: every vertex lies on the path `0 – 6 – 7 – 8 – 9 – 5` or next to it.
theorem isCaterpillar_caterpillarTree : IsCaterpillar caterpillarTree := by
  refine ⟨0, 5, by decide, ?_⟩
  change ∀ v : Fin 10,
    caterpillarGraph.dist 0 v + caterpillarGraph.dist v 5 = caterpillarGraph.dist 0 5 ∨
      ∃ u : Fin 10, caterpillarGraph.dist 0 u + caterpillarGraph.dist u 5 =
        caterpillarGraph.dist 0 5 ∧ caterpillarGraph.Adj u v
  simp only [caterpillarGraph_dist]
  decide

-- Its split size sequence is the caterpillar sequence `(2, 2, 3)` on six taxa.
example : splitSizeSeq caterpillarTree = [2, 2, 3] := by
  rw [splitSizeSeq_of_isCaterpillar caterpillarTree isCaterpillar_caterpillarTree,
    Fintype.card_fin]
  decide

-- No binary tree on six taxa has a larger value of a non-decreasing split-size functional.
example (T : UnrootedBinaryTree (Fin 6)) (f : ℕ → ℝ)
    (hf : MonotoneOn f (Set.Icc 2 (Fintype.card (Fin 6) / 2))) :
    splitFunctional f T ≤ splitFunctional f caterpillarTree :=
  splitFunctional_le_of_isCaterpillar isCaterpillar_caterpillarTree hf

-- It is not semi-regular: at the spine vertices `7` and `8`, the far sides of the edges to the
-- leaf `2` and to `6` hold `1` and `2` taxa, and those of the edges to the leaf `3` and to `9`
-- hold `1` and `2` taxa, so neither `2 ≤ 1` nor `2 ≤ 1` holds.
theorem not_isSemiRegular_caterpillarTree : ¬ IsSemiRegular caterpillarTree := by
  intro h
  have key : ∀ u w a b c e : Fin 10, u ≠ w →
      caterpillarGraph.Adj u a → caterpillarGraph.Adj u b → a ≠ b →
      caterpillarGraph.dist a w = caterpillarGraph.dist u w + 1 →
      caterpillarGraph.dist b w = caterpillarGraph.dist u w + 1 →
      caterpillarGraph.Adj w c → caterpillarGraph.Adj w e → c ≠ e →
      caterpillarGraph.dist c u = caterpillarGraph.dist w u + 1 →
      caterpillarGraph.dist e u = caterpillarGraph.dist w u + 1 →
      (edgeSide caterpillarTree u a).card ≤ (edgeSide caterpillarTree u b).card →
      (edgeSide caterpillarTree w c).card ≤ (edgeSide caterpillarTree w e).card →
      (edgeSide caterpillarTree u b).card ≤ (edgeSide caterpillarTree w c).card ∨
        (edgeSide caterpillarTree w e).card ≤ (edgeSide caterpillarTree u a).card := h
  have hs : ∀ p v : Fin 10, (edgeSide caterpillarTree p v).card =
      (Finset.univ.filter fun x : Fin 6 => caterpillarDist (Fin.castLE (by norm_num) x) v <
        caterpillarDist (Fin.castLE (by norm_num) x) p).card := by
    intro p v
    show (Finset.univ.filter fun x : Fin 6 => caterpillarGraph.dist (Fin.castLE (by norm_num) x) v <
      caterpillarGraph.dist (Fin.castLE (by norm_num) x) p).card = _
    simp only [caterpillarGraph_dist]
  have := key 7 8 2 6 3 9 (by decide) (by decide) (by decide) (by decide)
    (by rw [caterpillarGraph_dist, caterpillarGraph_dist]; decide)
    (by rw [caterpillarGraph_dist, caterpillarGraph_dist]; decide) (by decide) (by decide)
    (by decide) (by rw [caterpillarGraph_dist, caterpillarGraph_dist]; decide)
    (by rw [caterpillarGraph_dist, caterpillarGraph_dist]; decide) (by rw [hs, hs]; decide)
    (by rw [hs, hs]; decide)
  rw [hs, hs, hs, hs] at this
  revert this
  decide

/-! ### An unresolved tree that ties the caterpillar when `f(2) = 0` -/

open WantedExt.Biology.ComputationalBiology.NoCommonMechanismParsimonyWanted (UnrootedPhyloTree)

/-- The caterpillar graph of the previous section as an unrooted phylogenetic tree on the taxa
`Fin 6`, taxon `x` on the vertex `x`. -/
def caterpillarPhyloTree : UnrootedPhyloTree (Fin 6) where
  V := Fin 10
  G := caterpillarGraph
  isTree := caterpillarGraph_isBinaryPhylogeneticTree.1
  label := Fin.castLE (by norm_num)
  label_injective := caterpillarGraph_isBinaryPhylogeneticTree.2.1
  degree_eq_one_iff := caterpillarGraph_isBinaryPhylogeneticTree.2.2.1
  three_le_degree v hv := (caterpillarGraph_isBinaryPhylogeneticTree.2.2.2 v hv).ge

/-- The edges of an unresolved tree on the vertices `Fin 8`: the leaves `0, …, 5` and the inner
vertices `6` and `7`, joined by an edge, with the leaves `0, 1, 2` at `6` and `3, 4, 5` at `7`. -/
def unresolvedEdges : List (Fin 8 × Fin 8) :=
  [(0, 6), (1, 6), (2, 6), (6, 7), (3, 7), (4, 7), (5, 7)]

/-- The unresolved graph with the edges `unresolvedEdges`. -/
def unresolvedGraph : SimpleGraph (Fin 8) :=
  SimpleGraph.fromRel fun a b => (a, b) ∈ unresolvedEdges

instance instDecidableRelUnresolvedGraphAdj : DecidableRel unresolvedGraph.Adj := fun a b =>
  decidable_of_iff (a ≠ b ∧ ((a, b) ∈ unresolvedEdges ∨ (b, a) ∈ unresolvedEdges))
    (SimpleGraph.fromRel_adj (fun a b => (a, b) ∈ unresolvedEdges) a b).symm

/-- The inner vertex (`6` or `7`) on the side of a vertex. -/
def unresolvedCenter (v : Fin 8) : Fin 8 := if v.val < 3 ∨ v = 6 then 6 else 7

/-- The distances of `unresolvedGraph`: one step between the two inner vertices when the ends lie
on different sides, plus one step at each end that is a leaf. -/
def unresolvedDist (u v : Fin 8) : ℕ :=
  if u = v then 0 else
    (if unresolvedCenter u = unresolvedCenter v then 0 else 1) + (if u.val < 6 then 1 else 0) +
      (if v.val < 6 then 1 else 0)

theorem unresolvedGraph_connected : unresolvedGraph.Connected :=
  ⟨fun u v => (reachable_and_dist_le_of_table unresolvedDist (by decide) u v).1⟩

theorem unresolvedGraph_dist (u v : Fin 8) : unresolvedGraph.dist u v = unresolvedDist u v := by
  have hstep : ∀ u a b : Fin 8, unresolvedGraph.Adj a b →
      unresolvedDist u b ≤ unresolvedDist u a + 1 := by
    decide
  exact le_antisymm (reachable_and_dist_le_of_table unresolvedDist (by decide) u v).2
    (le_dist_of_step_le unresolvedGraph_connected (unresolvedDist u) (by simp [unresolvedDist])
      (hstep u) v)

/-- The unresolved tree on the taxa `Fin 6`, taxon `x` on the vertex `x`. -/
def unresolvedTree : UnrootedPhyloTree (Fin 6) where
  V := Fin 8
  G := unresolvedGraph
  isTree := by
    rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨unresolvedGraph_connected, ?_⟩
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
    decide
  label := Fin.castLE (by norm_num)
  label_injective := Fin.castLE_injective _
  degree_eq_one_iff v := by
    constructor
    · intro h
      fin_cases v <;> first
        | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩ | exact ⟨4, rfl⟩
        | exact ⟨5, rfl⟩ | exact absurd h (by decide)
    · rintro ⟨i, rfl⟩
      fin_cases i <;> decide
  three_le_degree v hv := by
    fin_cases v <;> first
      | exact absurd ⟨0, rfl⟩ hv | exact absurd ⟨1, rfl⟩ hv | exact absurd ⟨2, rfl⟩ hv
      | exact absurd ⟨3, rfl⟩ hv | exact absurd ⟨4, rfl⟩ hv | exact absurd ⟨5, rfl⟩ hv | decide

-- The unresolved tree has the single non-trivial split `{0, 1, 2} | {3, 4, 5}`.
theorem phyloNontrivialSplits_unresolvedTree :
    phyloNontrivialSplits unresolvedTree = {s({0, 1, 2}, {3, 4, 5})} := by
  have hd : ∀ u v : unresolvedTree.V, unresolvedTree.G.dist u v = unresolvedDist u v :=
    unresolvedGraph_dist
  rw [phyloNontrivialSplits_def]
  simp only [hd]
  decide +kernel

-- The caterpillar has the non-trivial splits `{0, 1} | {2, 3, 4, 5}`, `{0, 1, 2} | {3, 4, 5}`
-- and `{0, 1, 2, 3} | {4, 5}`.
theorem phyloNontrivialSplits_caterpillarPhyloTree :
    phyloNontrivialSplits caterpillarPhyloTree =
      {s({0, 1}, {2, 3, 4, 5}), s({0, 1, 2}, {3, 4, 5}), s({0, 1, 2, 3}, {4, 5})} := by
  have hd : ∀ u v : caterpillarPhyloTree.V,
      caterpillarPhyloTree.G.dist u v = caterpillarDist u v :=
    caterpillarGraph_dist
  rw [phyloNontrivialSplits_def]
  simp only [hd]
  decide +kernel

-- The caterpillar is a binary caterpillar.
theorem isBinaryCaterpillar_caterpillarPhyloTree : IsBinaryCaterpillar caterpillarPhyloTree := by
  refine ⟨caterpillarGraph_isBinaryPhylogeneticTree.2.2.2, 0, 5, by decide, ?_⟩
  change ∀ v : Fin 10,
    caterpillarGraph.dist 0 v + caterpillarGraph.dist v 5 = caterpillarGraph.dist 0 5 ∨
      ∃ u : Fin 10, caterpillarGraph.dist 0 u + caterpillarGraph.dist u 5 =
        caterpillarGraph.dist 0 5 ∧ caterpillarGraph.Adj u v
  simp only [caterpillarGraph_dist]
  decide

-- The unresolved tree is not a binary caterpillar: its inner vertex `6` has degree four.
theorem not_isBinaryCaterpillar_unresolvedTree : ¬ IsBinaryCaterpillar unresolvedTree := by
  rintro ⟨hbin, -⟩
  have h6 : (6 : Fin 8) ∉ Set.range (Fin.castLE (by norm_num) : Fin 6 → Fin 8) := by
    rintro ⟨i, hi⟩
    fin_cases i <;> simp [Fin.ext_iff] at hi
  exact absurd (hbin (6 : Fin 8) h6) (by decide)

-- For `f` with `f(2) = 0` and `f(3) = 1`, non-negative and strictly increasing on `{2, 3}`, the
-- unresolved tree and the binary caterpillar have the same value `Φ_f = 1`.
example : (∀ k ∈ Set.Icc 2 (6 / 2), 0 ≤ (fun k : ℕ => if k = 3 then (1 : ℝ) else 0) k) ∧
    StrictMonoOn (fun k : ℕ => if k = 3 then (1 : ℝ) else 0) (Set.Icc 2 (6 / 2)) ∧
    phyloSplitFunctional (fun k => if k = 3 then 1 else 0) unresolvedTree = 1 ∧
    phyloSplitFunctional (fun k => if k = 3 then 1 else 0) caterpillarPhyloTree = 1 ∧
    IsBinaryCaterpillar caterpillarPhyloTree ∧ ¬ IsBinaryCaterpillar unresolvedTree := by
  refine ⟨fun k _ => by dsimp only; split_ifs <;> norm_num, fun a ha b hb hab => ?_, ?_, ?_,
    isBinaryCaterpillar_caterpillarPhyloTree, not_isBinaryCaterpillar_unresolvedTree⟩
  · obtain ⟨ha2, ha3⟩ := ha
    obtain ⟨hb2, hb3⟩ := hb
    have ha' : a = 2 := by omega
    have hb' : b = 3 := by omega
    subst ha' hb'
    norm_num
  · have h3 : min ({0, 1, 2} : Finset (Fin 6)).card ({3, 4, 5} : Finset (Fin 6)).card = 3 := by
      decide
    rw [phyloSplitFunctional_def, phyloNontrivialSplits_unresolvedTree, Finset.sum_singleton,
      splitSize_mk, h3]
    norm_num
  · have h2 : min ({0, 1} : Finset (Fin 6)).card ({2, 3, 4, 5} : Finset (Fin 6)).card = 2 := by
      decide
    have h3 : min ({0, 1, 2} : Finset (Fin 6)).card ({3, 4, 5} : Finset (Fin 6)).card = 3 := by
      decide
    have h2' : min ({0, 1, 2, 3} : Finset (Fin 6)).card ({4, 5} : Finset (Fin 6)).card = 2 := by
      decide
    rw [phyloSplitFunctional_def, phyloNontrivialSplits_caterpillarPhyloTree,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      splitSize_mk, splitSize_mk, splitSize_mk, h2, h3, h2']
    norm_num

end DomainsTest.Biology.Phylogenetics.UnrootedSplitBalance
