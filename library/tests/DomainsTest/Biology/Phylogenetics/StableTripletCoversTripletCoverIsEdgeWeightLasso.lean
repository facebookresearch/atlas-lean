/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

-- The definitions in the statement are not exposed, so checking them on a concrete tree needs
-- their bodies.
import all Domains.Biology.Phylogenetics.StableTripletCoversTripletCoverIsEdgeWeightLasso
import CSLibExt.Bioinformatics.Phylogenetics.TreeBridge

/-!
# Tests for triplet covers as edge-weight lassos

The main instance is the caterpillar on five taxa with the splits `01 | 234` and `012 | 34`. Its
transversal picks `3` from `{2, 3, 4}` but `4` from `{3, 4}`, so it is not stable. The induced
triplet cover has seven cords, one for each edge of the tree.

* The theorem recovers all seven edge weights from the distances on the seven cords, and with them
  the distances on the three pairs that are not cords.
* Without the cord `13` the other six cords no longer determine the weights, so the hypothesis on
  the cord set matters.
* On two taxa the other hypotheses hold and the conclusion fails, so the bound `3 ≤ Nat.card X`
  matters.
-/

namespace DomainsTest.Biology.Phylogenetics.StableTripletCoversTripletCoverIsEdgeWeightLasso

open Cslib.Bioinformatics.Phylogenetics.NeighborJoining (IsBinaryPhylogeneticTree)
open Cslib.Bioinformatics.Phylogenetics.Splits
open Cslib.Bioinformatics.Phylogenetics.TreeBridge (toUnrootedBinaryTree)
open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount (UnrootedBinaryTree)
open WantedExt.Biology.Phylogenetics.Lassos

/-! ### Distances in a tree -/

/-- Every weighting positive on all unordered vertex pairs `Sym2 T.V` induces a proper path
metric on a binary phylogenetic tree `T`. -/
theorem exists_isProperPathMetric {X : Type} (T : UnrootedBinaryTree X) {w : Sym2 T.V → ℝ}
    (hw : ∀ e, 0 < w e) : ∃ d, IsProperPathMetric T.G (fun x => T.label x) w d := by
  choose p hp using fun x y : X => T.isTree.connected.exists_isPath (T.label x) (T.label y)
  refine ⟨fun x y => ((p x y).edges.map w).sum, fun e _ => hw e, fun x y q hq => ?_⟩
  have h := (T.isTree.isAcyclic.subsingleton_path (T.label x) (T.label y)).elim
    ⟨p x y, hp x y⟩ ⟨q, hq⟩
  exact congrArg (fun r => (r.edges.map w).sum) (Subtype.mk.inj h)

/-- The distance function of a weighting is symmetric. -/
theorem symm_of_isProperPathMetric {X : Type} (T : UnrootedBinaryTree X) {w : Sym2 T.V → ℝ}
    {d : X → X → ℝ} (h : IsProperPathMetric T.G (fun x => T.label x) w d) (x y : X) :
    d x y = d y x := by
  obtain ⟨p, hp⟩ := T.isTree.connected.exists_isPath (T.label x) (T.label y)
  rw [h.2 x y p hp, h.2 y x p.reverse hp.reverse, SimpleGraph.Walk.edges_reverse, List.map_reverse,
    List.sum_reverse]

/-! ### A caterpillar on five taxa -/

/-- The edges of the caterpillar with the leaves `0, …, 4` and the spine `5 – 6 – 7`: the leaves
`0, 1` are at `5`, the leaf `2` is at `6` and the leaves `3, 4` are at `7`. -/
def edges : List (Fin 8 × Fin 8) := [(0, 5), (1, 5), (5, 6), (2, 6), (6, 7), (3, 7), (4, 7)]

/-- The caterpillar graph on the leaves and the spine. -/
def graph : SimpleGraph (Fin 8) := SimpleGraph.fromRel fun a b => (a, b) ∈ edges

instance : DecidableRel graph.Adj := fun a b =>
  decidable_of_iff (a ≠ b ∧ ((a, b) ∈ edges ∨ (b, a) ∈ edges))
    (SimpleGraph.fromRel_adj (fun a b => (a, b) ∈ edges) a b).symm

/-- The table of the distances in the caterpillar graph. -/
def distTable (u v : Fin 8) : ℕ :=
  (([[0, 2, 3, 4, 4, 1, 2, 3], [2, 0, 3, 4, 4, 1, 2, 3], [3, 3, 0, 3, 3, 2, 1, 2],
    [4, 4, 3, 0, 2, 3, 2, 1], [4, 4, 3, 2, 0, 3, 2, 1], [1, 1, 2, 3, 3, 0, 1, 2],
    [2, 2, 1, 2, 2, 1, 0, 1], [3, 3, 2, 1, 1, 2, 1, 0]] : List (List ℕ)).getD u []).getD v 0

theorem reachable_and_dist_le (u v : Fin 8) :
    graph.Reachable u v ∧ graph.dist u v ≤ distTable u v := by
  have hstep : ∀ u v, u ≠ v → ∃ w, graph.Adj w v ∧ distTable u w + 1 = distTable u v := by decide
  induction hk : distTable u v using Nat.strong_induction_on generalizing v with
  | _ k ih =>
    by_cases huv : u = v
    · subst huv
      exact ⟨.rfl, by simp⟩
    · obtain ⟨w, hw, hd⟩ := hstep u v huv
      obtain ⟨hr, hle⟩ := ih (distTable u w) (by omega) w rfl
      obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
      refine ⟨hr.trans hw.reachable, (SimpleGraph.dist_le (p.concat hw)).trans ?_⟩
      rw [SimpleGraph.Walk.length_concat, hp]
      omega

theorem graph_connected : graph.Connected := ⟨fun u v => (reachable_and_dist_le u v).1⟩

theorem graph_dist (u v : Fin 8) : graph.dist u v = distTable u v := by
  refine le_antisymm (reachable_and_dist_le u v).2 ?_
  have hstep : ∀ u a b, graph.Adj a b → distTable u b ≤ distTable u a + 1 := by decide
  have h0 : ∀ u, distTable u u = 0 := by decide
  have key : ∀ a (p : graph.Walk a v), distTable u v ≤ distTable u a + p.length := by
    intro a p
    induction p with
    | nil => simp
    | cons h q ih =>
      rw [SimpleGraph.Walk.length_cons]
      have := hstep u _ _ h
      omega
  obtain ⟨p, hp⟩ := graph_connected.exists_walk_length_eq_dist u v
  have := key u p
  rw [h0, hp] at this
  omega

theorem isBinaryPhylogeneticTree :
    IsBinaryPhylogeneticTree graph (Fin.castLE (by norm_num) : Fin 5 → Fin 8) := by
  refine ⟨?_, Fin.castLE_injective _, by decide, by decide⟩
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨graph_connected, ?_⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
  decide

/-- The caterpillar on the taxa `Fin 5`, taxon `x` on the vertex `x`. -/
noncomputable def tree : UnrootedBinaryTree (Fin 5) := toUnrootedBinaryTree isBinaryPhylogeneticTree

/-- The sides of the edges of the caterpillar, computed from the distance table. -/
def side (p v : Fin 8) : Finset (Fin 5) :=
  Finset.univ.filter fun x => distTable (x.castLE (by norm_num)) v <
    distTable (x.castLE (by norm_num)) p

theorem edgeSide_tree (p v : Fin 8) : edgeSide tree p v = side p v := by
  change (Finset.univ.filter fun x : Fin 5 => graph.dist (x.castLE (by norm_num)) v <
    graph.dist (x.castLE (by norm_num)) p) = _
  simp only [graph_dist, side]

/-! ### An unstable transversal and its triplet cover -/

/-- The transversal that picks `3` from `{2, 3, 4}`, `4` from `{3, 4}` and the least member of
every other cluster. -/
def pick (A : Finset (Fin 5)) : Fin 5 :=
  if A = {2, 3, 4} then 3 else if A = {3, 4} then 4 else
    ((List.finRange 5).find? (· ∈ A)).getD 0

theorem isClusterTransversal_pick : IsClusterTransversal tree pick := by
  intro A hA
  obtain ⟨⟨p, v⟩, he, rfl⟩ := Finset.mem_image.mp hA
  have key : ∀ p v : Fin 8, graph.Adj p v → pick (edgeSide tree p v) ∈ edgeSide tree p v := by
    simp only [edgeSide_tree]
    decide +kernel
  exact key p v (Finset.mem_filter.mp he).2

-- The transversal is not stable: `{3, 4} ⊆ {2, 3, 4}` are clusters of the tree, the choice `3` from
-- the larger one lies in the smaller one, and the choice from the smaller one is different.
example : side 5 6 = {2, 3, 4} ∧ side 6 7 = {3, 4} ∧ graph.Adj 5 6 ∧ graph.Adj 6 7 ∧
    side 6 7 ⊆ side 5 6 ∧ pick (side 5 6) ∈ side 6 7 ∧
    pick (side 6 7) ≠ pick (side 5 6) := by
  decide +kernel

/-- The seven cords: `01, 03, 13` from the vertex `5`, `02, 04, 24` from `6` and `03, 04, 34`
from `7`. -/
def cordList : List (Fin 5 × Fin 5) := [(0, 1), (0, 2), (0, 3), (0, 4), (1, 3), (2, 4), (3, 4)]

/-- The graph of the seven cords. -/
def cords : SimpleGraph (Fin 5) := SimpleGraph.fromRel fun x y => (x, y) ∈ cordList

theorem cords_adj (x y : Fin 5) :
    cords.Adj x y ↔ x ≠ y ∧ ((x, y) ∈ cordList ∨ (y, x) ∈ cordList) :=
  SimpleGraph.fromRel_adj _ x y

theorem inducesTripletCover_cords : InducesTripletCover tree pick cords := by
  have key : ∀ x y : Fin 5, (x ≠ y ∧ ((x, y) ∈ cordList ∨ (y, x) ∈ cordList)) ↔
      ∃ v a b : Fin 8, graph.degree v = 3 ∧ graph.Adj v a ∧ graph.Adj v b ∧ a ≠ b ∧
        pick (side v a) = x ∧ pick (side v b) = y := by
    decide +kernel
  intro x y
  rw [cords_adj, key]
  simp only [← edgeSide_tree]
  rfl

/-- The cord set induced by the unstable transversal is an edge-weight lasso. -/
theorem isEdgeWeightLasso_cords : IsEdgeWeightLasso tree cords :=
  tripletCover_isEdgeWeightLasso tree cords pick (by simp) isClusterTransversal_pick
    inducesTripletCover_cords

/-! ### Recovering the weights -/

/-- The distances of a weighting of the caterpillar, as sums over the explicit paths. -/
theorem dist_eq {w : Sym2 (Fin 8) → ℝ} {d : Fin 5 → Fin 5 → ℝ}
    (h : IsProperPathMetric tree.G (fun x => tree.label x) w d) :
    d 0 1 = w s(0, 5) + w s(5, 1) ∧
    d 0 2 = w s(0, 5) + (w s(5, 6) + w s(6, 2)) ∧
    d 0 3 = w s(0, 5) + (w s(5, 6) + (w s(6, 7) + w s(7, 3))) ∧
    d 0 4 = w s(0, 5) + (w s(5, 6) + (w s(6, 7) + w s(7, 4))) ∧
    d 1 3 = w s(1, 5) + (w s(5, 6) + (w s(6, 7) + w s(7, 3))) ∧
    d 2 4 = w s(2, 6) + (w s(6, 7) + w s(7, 4)) ∧
    d 3 4 = w s(3, 7) + w s(7, 4) ∧
    d 1 2 = w s(1, 5) + (w s(5, 6) + w s(6, 2)) ∧
    d 1 4 = w s(1, 5) + (w s(5, 6) + (w s(6, 7) + w s(7, 4))) ∧
    d 2 3 = w s(2, 6) + (w s(6, 7) + w s(7, 3)) := by
  have path : ∀ (x y : Fin 5) (p : graph.Walk (x.castLE (by norm_num)) (y.castLE (by norm_num))),
      p.IsPath → d x y = (p.edges.map w).sum := h.2
  have two : ∀ (x y : Fin 5) (a : Fin 8) (h₁ : graph.Adj (x.castLE (by norm_num)) a)
      (h₂ : graph.Adj a (y.castLE (by norm_num))), x ≠ y →
      d x y = w s(x.castLE (by norm_num), a) + w s(a, y.castLE (by norm_num)) := by
    intro x y a h₁ h₂ hxy
    have hp : (SimpleGraph.Walk.cons h₁ (.cons h₂ .nil)).IsPath := by
      simp [h₁.ne, h₂.ne, hxy]
    simpa using path x y _ hp
  have three : ∀ (x y : Fin 5) (a b : Fin 8) (h₁ : graph.Adj (x.castLE (by norm_num)) a)
      (h₂ : graph.Adj a b) (h₃ : graph.Adj b (y.castLE (by norm_num))),
      [x.castLE (by norm_num), a, b, y.castLE (by norm_num)].Nodup →
      d x y = w s(x.castLE (by norm_num), a) + (w s(a, b) + w s(b, y.castLE (by norm_num))) := by
    intro x y a b h₁ h₂ h₃ hn
    have hp : (SimpleGraph.Walk.cons h₁ (.cons h₂ (.cons h₃ .nil))).IsPath := .mk' hn
    simpa using path x y _ hp
  have four : ∀ (x y : Fin 5) (a b c : Fin 8) (h₁ : graph.Adj (x.castLE (by norm_num)) a)
      (h₂ : graph.Adj a b) (h₃ : graph.Adj b c) (h₄ : graph.Adj c (y.castLE (by norm_num))),
      [x.castLE (by norm_num), a, b, c, y.castLE (by norm_num)].Nodup →
      d x y = w s(x.castLE (by norm_num), a) +
        (w s(a, b) + (w s(b, c) + w s(c, y.castLE (by norm_num)))) := by
    intro x y a b c h₁ h₂ h₃ h₄ hn
    have hp : (SimpleGraph.Walk.cons h₁ (.cons h₂ (.cons h₃ (.cons h₄ .nil)))).IsPath := .mk' hn
    simpa using path x y _ hp
  exact ⟨two 0 1 5 (by decide) (by decide) (by decide),
    three 0 2 5 6 (by decide) (by decide) (by decide) (by decide),
    four 0 3 5 6 7 (by decide) (by decide) (by decide) (by decide) (by decide),
    four 0 4 5 6 7 (by decide) (by decide) (by decide) (by decide) (by decide),
    four 1 3 5 6 7 (by decide) (by decide) (by decide) (by decide) (by decide),
    three 2 4 6 7 (by decide) (by decide) (by decide) (by decide),
    two 3 4 7 (by decide) (by decide) (by decide),
    three 1 2 5 6 (by decide) (by decide) (by decide) (by decide),
    four 1 4 5 6 7 (by decide) (by decide) (by decide) (by decide) (by decide),
    three 2 3 6 7 (by decide) (by decide) (by decide) (by decide)⟩

/-- The weighting with the values `a, b, c` on the edges `05`, `15`, `56`, and `3, 7, 4, 5` on the
edges `26`, `67`, `37`, `47`. -/
def weightNat (a b c : ℕ) (e : Sym2 (Fin 8)) : ℕ :=
  if e = s(0, 5) then a else if e = s(1, 5) then b else if e = s(5, 6) then c else
    if e = s(2, 6) then 3 else if e = s(6, 7) then 7 else if e = s(3, 7) then 4 else 5

/-- The weighting with the values `a, b, c` on the edges `05`, `15`, `56`, and `3, 7, 4, 5` on the
edges `26`, `67`, `37`, `47`, has a distance function when `a, b, c` are positive. -/
theorem exists_dist (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ∃ d, IsProperPathMetric tree.G (fun x => tree.label x)
      (fun e => (weightNat a b c e : ℝ)) d := by
  refine exists_isProperPathMetric tree fun e => Nat.cast_pos.mpr ?_
  unfold weightNat
  split_ifs <;> omega

/-- Distance functions that agree on the listed pairs agree on the cords in both directions. -/
theorem isLIsometric_of_list {L : SimpleGraph (Fin 5)} {l : List (Fin 5 × Fin 5)}
    (hL : ∀ x y, L.Adj x y → (x, y) ∈ l ∨ (y, x) ∈ l) {w w' : Sym2 (Fin 8) → ℝ}
    {d d' : Fin 5 → Fin 5 → ℝ} (h : IsProperPathMetric tree.G (fun x => tree.label x) w d)
    (h' : IsProperPathMetric tree.G (fun x => tree.label x) w' d')
    (hl : ∀ p ∈ l, d p.1 p.2 = d' p.1 p.2) : IsLIsometric L d d' := by
  intro x y hxy
  rcases hL x y hxy with hm | hm
  · exact hl _ hm
  · rw [symm_of_isProperPathMetric tree h, symm_of_isProperPathMetric tree h']
    exact hl _ hm

/-- The seven cord distances of the weighting `1, 2, 6, 3, 7, 4, 5` determine all seven weights,
and with them the distances of the three pairs `12`, `14` and `23` that are not cords. -/
theorem weights_recovered {w : Sym2 (Fin 8) → ℝ} {d : Fin 5 → Fin 5 → ℝ}
    (h : IsProperPathMetric tree.G (fun x => tree.label x) w d) (h01 : d 0 1 = 3)
    (h02 : d 0 2 = 10) (h03 : d 0 3 = 18) (h04 : d 0 4 = 19) (h13 : d 1 3 = 19)
    (h24 : d 2 4 = 15) (h34 : d 3 4 = 9) :
    (w s(0, 5) = 1 ∧ w s(1, 5) = 2 ∧ w s(5, 6) = 6 ∧ w s(2, 6) = 3 ∧ w s(6, 7) = 7 ∧
      w s(3, 7) = 4 ∧ w s(4, 7) = 5) ∧ d 1 2 = 11 ∧ d 1 4 = 20 ∧ d 2 3 = 14 := by
  obtain ⟨d', h'⟩ := exists_dist 1 2 6 (by norm_num) (by norm_num) (by norm_num)
  have hiso : IsLIsometric cords d d' := by
    refine isLIsometric_of_list (l := cordList) (fun x y hxy => ((cords_adj x y).mp hxy).2) h h' ?_
    obtain ⟨e01, e02, e03, e04, e13, e24, e34, -⟩ := dist_eq h'
    simp only [cordList, List.forall_mem_cons, h01, h02, h03, h04, h13, h24, h34, e01, e02, e03,
      e04, e13, e24, e34]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, by simp⟩ <;> norm_num [weightNat]
  have hw := isEdgeWeightLasso_cords w _ d d' h h' hiso
  have hedge : ∀ u v : Fin 8, graph.Adj u v → w s(u, v) = weightNat 1 2 6 s(u, v) :=
    fun u v huv => hw (show s(u, v) ∈ graph.edgeSet from huv)
  have value : ∀ (u v : Fin 8) (n : ℕ), graph.Adj u v → weightNat 1 2 6 s(u, v) = n →
      w s(u, v) = n := fun u v n huv hn => by rw [hedge u v huv, hn]
  obtain ⟨-, -, -, -, -, -, -, e12, e14, e23⟩ := dist_eq h
  rw [e12, e14, e23, value 0 5 1 (by decide) (by decide), value 1 5 2 (by decide) (by decide),
    value 5 6 6 (by decide) (by decide), value 2 6 3 (by decide) (by decide),
    value 6 2 3 (by decide) (by decide), value 6 7 7 (by decide) (by decide),
    value 3 7 4 (by decide) (by decide), value 7 3 4 (by decide) (by decide),
    value 4 7 5 (by decide) (by decide), value 7 4 5 (by decide) (by decide)]
  norm_num

-- The distances assumed in `weights_recovered` do occur.
example : ∃ (w : Sym2 (Fin 8) → ℝ) (d : Fin 5 → Fin 5 → ℝ),
    IsProperPathMetric tree.G (fun x => tree.label x) w d ∧ d 0 1 = 3 ∧ d 0 2 = 10 ∧
      d 0 3 = 18 ∧ d 0 4 = 19 ∧ d 1 3 = 19 ∧ d 2 4 = 15 ∧ d 3 4 = 9 := by
  obtain ⟨d, h⟩ := exists_dist 1 2 6 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨e01, e02, e03, e04, e13, e24, e34, -⟩ := dist_eq h
  refine ⟨_, d, h, ?_⟩
  rw [e01, e02, e03, e04, e13, e24, e34]
  norm_num [weightNat]

/-! ### The hypotheses matter -/

/-- Without the cord `13`, the weights are no longer determined: the weightings with `2, 2, 6` and
`1, 3, 7` on the edges `05`, `15`, `56` agree on the other six cords. -/
theorem not_isEdgeWeightLasso_deleteEdges :
    ¬ IsEdgeWeightLasso tree (cords.deleteEdges {s(1, 3)}) := by
  intro hlasso
  obtain ⟨d, h⟩ := exists_dist 2 2 6 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨d', h'⟩ := exists_dist 1 3 7 (by norm_num) (by norm_num) (by norm_num)
  have hiso : IsLIsometric (cords.deleteEdges {s(1, 3)}) d d' := by
    refine isLIsometric_of_list (l := [(0, 1), (0, 2), (0, 3), (0, 4), (2, 4), (3, 4)]) ?_ h h' ?_
    · intro x y hxy
      rw [SimpleGraph.deleteEdges_adj, cords_adj, Set.mem_singleton_iff] at hxy
      revert x y
      decide
    · obtain ⟨e01, e02, e03, e04, -, e24, e34, -⟩ := dist_eq h
      obtain ⟨e01', e02', e03', e04', -, e24', e34', -⟩ := dist_eq h'
      simp only [List.forall_mem_cons, e01, e02, e03, e04, e24, e34, e01', e02', e03', e04', e24',
        e34']
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, by simp⟩ <;> norm_num [weightNat]
  have hw := hlasso _ _ d d' h h' hiso
    (show s(0, 5) ∈ graph.edgeSet from (by decide : graph.Adj 0 5))
  norm_num [weightNat] at hw

/-- The tree on two taxa: a single edge between the two leaves. -/
noncomputable def twoTaxa : UnrootedBinaryTree (Fin 2) :=
  toUnrootedBinaryTree (G := (⊤ : SimpleGraph (Fin 2))) (ι := id) (by
    refine ⟨?_, Function.injective_id, by decide, by decide⟩
    rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨SimpleGraph.connected_top, ?_⟩
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
    decide)

/-- On two taxa there is a cluster transversal, and it induces the empty cord set because there is
no interior vertex, but the empty cord set does not determine the weight of the edge. -/
theorem not_isEdgeWeightLasso_twoTaxa : ∃ f, IsClusterTransversal twoTaxa f ∧
    InducesTripletCover twoTaxa f ⊥ ∧ ¬ IsEdgeWeightLasso twoTaxa ⊥ := by
  refine ⟨fun A => if 0 ∈ A then 0 else 1, ?_, ?_, ?_⟩
  · intro A hA
    obtain ⟨⟨p, v⟩, he, rfl⟩ := Finset.mem_image.mp hA
    have hadj : (⊤ : SimpleGraph (Fin 2)).Adj v p := (Finset.mem_filter.mp he).2.symm
    have hlt : ∀ p v : Fin 2, (⊤ : SimpleGraph (Fin 2)).Adj v p →
        (⊤ : SimpleGraph (Fin 2)).dist v v < (⊤ : SimpleGraph (Fin 2)).dist v p := by
      intro p v h
      rw [SimpleGraph.dist_self, SimpleGraph.dist_eq_one_iff_adj.mpr h]
      exact one_pos
    have hv : v ∈ edgeSide twoTaxa p v :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt p v hadj⟩
    have key : ∀ (A : Finset (Fin 2)) (v : Fin 2), v ∈ A → (if 0 ∈ A then 0 else 1) ∈ A := by
      decide
    exact key _ v hv
  · have hdeg : ∀ v : Fin 2, (⊤ : SimpleGraph (Fin 2)).degree v ≠ 3 := by decide
    exact fun x y => ⟨fun h => h.elim, fun ⟨v, _, _, hv, _⟩ => (hdeg v hv).elim⟩
  · intro hlasso
    obtain ⟨d, h⟩ := exists_isProperPathMetric twoTaxa (w := fun _ => 1) fun _ => one_pos
    obtain ⟨d', h'⟩ := exists_isProperPathMetric twoTaxa (w := fun _ => 2) fun _ => two_pos
    have hw := hlasso _ _ d d' h h' (fun x y hxy => hxy.elim)
      (show s(0, 1) ∈ (⊤ : SimpleGraph (Fin 2)).edgeSet from (by decide : (0 : Fin 2) ≠ 1))
    norm_num at hw

end DomainsTest.Biology.Phylogenetics.StableTripletCoversTripletCoverIsEdgeWeightLasso
