/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Phylogenetics.Splits
public import Mathlib.Basic.Real.Basic
import CSLibExt.Bioinformatics.Phylogenetics.BranchLengthScore
import Mathlib.Tactic.Linarith

/-!
# Triplet covers determine the edge weights

A cord set on $X$ is a simple graph on $X$: an edge is an unordered pair of distinct
labels. A transversal of the clusters of a binary tree picks a representative in each branch at
each interior vertex, and the cords between the three representatives at every interior vertex form
the induced triplet cover. On at least three leaves, the distances on these cords determine every
positive edge weighting of the tree. The transversal need not be stable.

The proof fixes two weightings that agree on the cords. At an interior vertex $v$ the three cords
fix the weight of the path from $v$ to the representative of each of its branches. Strong
induction on the size of the cluster on the $a$ side of an edge $va$ with $v$ interior then gives
equal weights on $va$, since the later edges of the path from $v$ to that cluster's representative
leave interior vertices towards strictly smaller clusters. On at least three leaves every edge has
an interior endpoint, so all edges are covered.

## Main definitions

* `WantedExt.Biology.Phylogenetics.Lassos.IsProperPathMetric`: a distance function is given by the
  path sums of a weighting that is positive on every edge.
* `WantedExt.Biology.Phylogenetics.Lassos.IsLIsometric`: two distance functions agree on the cords.
* `WantedExt.Biology.Phylogenetics.Lassos.IsEdgeWeightLasso`: the cords distinguish all positive
  edge weightings of the tree.
* `WantedExt.Biology.Phylogenetics.Lassos.IsClusterTransversal`: a choice of a member of each
  cluster.
* `WantedExt.Biology.Phylogenetics.Lassos.InducesTripletCover`: the cords are the pairs of
  representatives of different branches at an interior vertex.

## Main results

* `WantedExt.Biology.Phylogenetics.Lassos.tripletCover_isEdgeWeightLasso`: on a binary tree with at
  least three leaves, the triplet cover induced by any cluster transversal is an edge-weight lasso.

## References

* [K. T. Huber and M. Steel, *Reconstructing fully-resolved trees from triplet cover
  distances* (§§2–5) (not read; unverified)][hubersteel2012triplet].
-/

public section

namespace WantedExt.Biology.Phylogenetics.Lassos

open Cslib.Bioinformatics.Phylogenetics.BranchLengthScore (edgeSide_mem_edgeSplits
  edgeSide_of_leaf)
open Cslib.Bioinformatics.Phylogenetics.Splits (compl_edgeSide dist_add_dist_le_length edgeSide
  edgeSplits)
open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount (UnrootedBinaryTree)

variable {X : Type}

/-- The weighting $w$ is positive on every edge of $G$, including pendant edges,
and $d$ gives the sum of the weights along every simple path between the
corresponding labelled vertices. Only values of $w$ on edges matter. -/
def IsProperPathMetric {V : Type} (G : SimpleGraph V) (label : X → V)
    (w : Sym2 V → ℝ) (d : X → X → ℝ) : Prop :=
  (∀ e ∈ G.edgeSet, 0 < w e) ∧
    ∀ x y (p : G.Walk (label x) (label y)), p.IsPath → d x y = (p.edges.map w).sum

/-- Two leaf distance functions are $L$-isometric if they agree on the cords in $L$. -/
def IsLIsometric (L : SimpleGraph X) (d d' : X → X → ℝ) : Prop :=
  ∀ x y, L.Adj x y → d x y = d' x y

/-- An edge-weight lasso distinguishes all positive edge weightings on the fixed tree. -/
def IsEdgeWeightLasso (T : UnrootedBinaryTree X) (L : SimpleGraph X) : Prop :=
  ∀ w w' d d', IsProperPathMetric T.G (fun x => T.label x) w d →
    IsProperPathMetric T.G (fun x => T.label x) w' d' →
    IsLIsometric L d d' → Set.EqOn w w' T.G.edgeSet

variable [Fintype X] [DecidableEq X]

/-- A transversal selects a member of each cluster, including both sides of every
pendant or internal edge. Its values outside the cluster family are ignored. -/
def IsClusterTransversal (T : UnrootedBinaryTree X) (f : Finset X → X) : Prop :=
  ∀ A ∈ edgeSplits T, f A ∈ A

/-- The cords in $L$ are exactly the pairs selected by $f$ from different branches
at some interior vertex. For a neighbour $a$ of $v$, the cluster on the $a$ side
of the edge $va$ is the leaf set of that branch of $T-v$. -/
def InducesTripletCover (T : UnrootedBinaryTree X) (f : Finset X → X)
    (L : SimpleGraph X) : Prop :=
  ∀ x y, L.Adj x y ↔ ∃ v a b : T.V, T.G.degree v = 3 ∧ T.G.Adj v a ∧ T.G.Adj v b ∧
    a ≠ b ∧ f (edgeSide T v a) = x ∧ f (edgeSide T v b) = y

/-! ### Paths in the tree -/

omit [DecidableEq X] in
/-- The path from a vertex `v` to a leaf on the `a` side of the edge `va` starts with that
edge. -/
private theorem path_eq_cons (T : UnrootedBinaryTree X) {v a : T.V} (h : T.G.Adj v a) {x : X}
    (hx : x ∈ edgeSide T v a) {p : T.G.Walk v (T.label x)} (hp : p.IsPath) :
    ∃ q : T.G.Walk a (T.label x), p = .cons h q := by
  obtain ⟨q, hq, hl⟩ := T.isTree.connected.exists_path_of_dist a (T.label x)
  have hv : v ∉ q.support := by
    intro hm
    have h1 := dist_add_dist_le_length q hm
    have h2 := (Finset.mem_filter.mp hx).2
    have e1 : T.G.dist (T.label x) a = T.G.dist a (T.label x) := SimpleGraph.dist_comm
    have e2 : T.G.dist (T.label x) v = T.G.dist v (T.label x) := SimpleGraph.dist_comm
    omega
  exact ⟨q, congrArg Subtype.val
    ((T.isTree.isAcyclic.subsingleton_path v (T.label x)).elim ⟨p, hp⟩ ⟨_, hq.cons hv⟩)⟩

omit [DecidableEq X] in
/-- The branches of the tree at a vertex have disjoint leaf sets. -/
private theorem eq_of_mem_edgeSide (T : UnrootedBinaryTree X) {v a b : T.V} (ha : T.G.Adj v a)
    (hb : T.G.Adj v b) {x : X} (hxa : x ∈ edgeSide T v a) (hxb : x ∈ edgeSide T v b) :
    a = b := by
  obtain ⟨p, hp, -⟩ := T.isTree.connected.exists_path_of_dist v (T.label x)
  obtain ⟨q, hq⟩ := path_eq_cons T ha hxa hp
  obtain ⟨r, hr⟩ := path_eq_cons T hb hxb hp
  simpa using congrArg SimpleGraph.Walk.snd (hq.symm.trans hr)

omit [DecidableEq X] in
/-- The paths from `v` to leaves of two different branches at `v` join to a path. -/
private theorem isPath_reverse_append (T : UnrootedBinaryTree X) {v a b : T.V}
    (ha : T.G.Adj v a) (hb : T.G.Adj v b) (hab : a ≠ b) {x y : X} (hx : x ∈ edgeSide T v a)
    (hy : y ∈ edgeSide T v b) {p : T.G.Walk v (T.label x)} {q : T.G.Walk v (T.label y)}
    (hp : p.IsPath) (hq : q.IsPath) : (p.reverse.append q).IsPath := by
  classical
  refine SimpleGraph.Walk.isPath_append_of_isPath hp.reverse hq fun u hu hu' => ?_
  rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hu
  by_contra huv
  obtain ⟨r, rfl⟩ := path_eq_cons T ha hx hp
  obtain ⟨s, rfl⟩ := path_eq_cons T hb hy hq
  have hr : u ∈ r.support := by simpa [huv] using hu
  have hs : u ∈ s.support := by simpa [huv] using hu'
  obtain ⟨hr1, hr2⟩ := (SimpleGraph.Walk.cons_isPath_iff ha r).mp hp
  obtain ⟨hs1, hs2⟩ := (SimpleGraph.Walk.cons_isPath_iff hb s).mp hq
  have e := congrArg (fun t : T.G.Path v u => t.1.snd)
    ((T.isTree.isAcyclic.subsingleton_path v u).elim
      ⟨.cons ha (r.takeUntil u hr),
        (hr1.takeUntil hr).cons fun h => hr2 (r.support_takeUntil_subset_support hr h)⟩
      ⟨.cons hb (s.takeUntil u hs),
        (hs1.takeUntil hs).cons fun h => hs2 (s.support_takeUntil_subset_support hs h)⟩)
  exact hab (by simpa using e)

/-! ### The distance from an interior vertex to its three representatives -/

omit [Fintype X] [DecidableEq X] in
/-- A neighbour of a vertex of degree three comes with two further neighbours. -/
private theorem exists_other_neighbors (T : UnrootedBinaryTree X) {v a : T.V}
    (hv : T.G.degree v = 3) (ha : T.G.Adj v a) :
    ∃ b c, T.G.Adj v b ∧ T.G.Adj v c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  classical
  have hcard : ((T.G.neighborFinset v).erase a).card = 2 := by
    rw [Finset.card_erase_of_mem ((T.G.mem_neighborFinset v a).mpr ha),
      SimpleGraph.card_neighborFinset_eq_degree, hv]
  obtain ⟨b, c, hbc, he⟩ := Finset.card_eq_two.mp hcard
  have hb : b ∈ (T.G.neighborFinset v).erase a := by simp [he]
  have hc : c ∈ (T.G.neighborFinset v).erase a := by simp [he]
  rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hb hc
  exact ⟨b, c, hb.2, hc.2, hb.1.symm, hc.1.symm, hbc⟩

/-- Two weightings that agree on the cords give the path from an interior vertex to the
representative of any of its three branches the same weight. With `α`, `β`, `γ` the weights of the
three paths, the cords fix `α + β`, `α + γ` and `β + γ`, hence `α`. -/
private theorem sum_edges_eq (T : UnrootedBinaryTree X) {L : SimpleGraph X} {f : Finset X → X}
    (hf : IsClusterTransversal T f) (hL : InducesTripletCover T f L) {w w' : Sym2 T.V → ℝ}
    {d d' : X → X → ℝ} (hw : IsProperPathMetric T.G (fun x => T.label x) w d)
    (hw' : IsProperPathMetric T.G (fun x => T.label x) w' d') (hd : IsLIsometric L d d')
    {v a : T.V} (hv : T.G.degree v = 3) (ha : T.G.Adj v a)
    {p : T.G.Walk v (T.label (f (edgeSide T v a)))} (hp : p.IsPath) :
    (p.edges.map w).sum = (p.edges.map w').sum := by
  have key : ∀ {b c : T.V} (_ : T.G.Adj v b) (_ : T.G.Adj v c), b ≠ c →
      ∀ {q : T.G.Walk v (T.label (f (edgeSide T v b)))}
        {r : T.G.Walk v (T.label (f (edgeSide T v c)))}, q.IsPath → r.IsPath →
      (q.edges.map w).sum + (r.edges.map w).sum = (q.edges.map w').sum + (r.edges.map w').sum := by
    intro b c hb hc hbc q r hq hr
    have hqr := isPath_reverse_append T hb hc hbc (hf _ (edgeSide_mem_edgeSplits T hb))
      (hf _ (edgeSide_mem_edgeSplits T hc)) hq hr
    have h1 := hw.2 _ _ _ hqr
    have h2 := hw'.2 _ _ _ hqr
    have h3 := hd _ _ ((hL _ _).mpr ⟨v, b, c, hv, hb, hc, hbc, rfl, rfl⟩)
    simp only [SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_reverse, List.map_append,
      List.map_reverse, List.sum_append, List.sum_reverse] at h1 h2
    linarith
  obtain ⟨b, c, hb, hc, hab, hac, hbc⟩ := exists_other_neighbors T hv ha
  obtain ⟨q, hq, -⟩ := T.isTree.connected.exists_path_of_dist v (T.label (f (edgeSide T v b)))
  obtain ⟨r, hr, -⟩ := T.isTree.connected.exists_path_of_dist v (T.label (f (edgeSide T v c)))
  linarith [key ha hb hab hp hq, key ha hc hac hp hr, key hb hc hbc hq hr]

/-! ### Clusters shrink along a path -/

/-- If a path continues from the edge `va` with an edge `ab`, then `a` is an interior vertex and
the cluster on the `b` side of `ab` is strictly inside the cluster on the `a` side of `va`. -/
private theorem edgeSide_ssubset (T : UnrootedBinaryTree X) {f : Finset X → X}
    (hf : IsClusterTransversal T f) {v a b : T.V} (hva : T.G.Adj v a) (hab : T.G.Adj a b)
    (hvb : v ≠ b) : T.G.degree a = 3 ∧ edgeSide T a b ⊂ edgeSide T v a := by
  classical
  have hdeg : T.G.degree a = 3 := by
    refine T.degree_eq_three a fun h1 => hvb ?_
    rw [← SimpleGraph.card_neighborFinset_eq_degree] at h1
    exact Finset.card_le_one.mp h1.le v ((T.G.mem_neighborFinset a v).mpr hva.symm) b
      ((T.G.mem_neighborFinset a b).mpr hab)
  have hsub : ∀ c, T.G.Adj a c → v ≠ c → edgeSide T a c ⊆ edgeSide T v a := by
    intro c hac hvc y hy
    by_contra hn
    refine hvc (eq_of_mem_edgeSide T hva.symm hac ?_ hy)
    rw [← compl_edgeSide T hva]
    exact Finset.mem_compl.mpr hn
  obtain ⟨c, hac, hvc, hbc⟩ : ∃ c, T.G.Adj a c ∧ v ≠ c ∧ b ≠ c := by
    obtain ⟨c, e, hc, he, hvc, hve, hce⟩ := exists_other_neighbors T hdeg hva.symm
    by_cases hbc : b = c
    · exact ⟨e, he, hve, hbc.trans_ne hce⟩
    · exact ⟨c, hc, hvc, hbc⟩
  have hmem := hf _ (edgeSide_mem_edgeSplits T hac)
  exact ⟨hdeg, hsub b hab hvb, fun h =>
    hbc (eq_of_mem_edgeSide T hab hac (h (hsub c hac hvc hmem)) hmem)⟩

/-- Every later edge on a path that starts with the edge `va` leaves an interior vertex, towards a
cluster strictly inside the cluster on the `a` side of `va`. -/
private theorem edgeSide_ssubset_of_mem_darts (T : UnrootedBinaryTree X) {f : Finset X → X}
    (hf : IsClusterTransversal T f) {a z : T.V} (q : T.G.Walk a z) :
    ∀ {v : T.V} (h : T.G.Adj v a), (SimpleGraph.Walk.cons h q).IsPath → ∀ e ∈ q.darts,
      T.G.degree e.fst = 3 ∧ edgeSide T e.fst e.snd ⊂ edgeSide T v a := by
  induction q with
  | nil => simp
  | cons h' q ih =>
    intro v h hp e he
    have hvb : v ≠ _ := fun hvb => ((SimpleGraph.Walk.cons_isPath_iff h _).mp hp).2 (by
      rw [SimpleGraph.Walk.support_cons, hvb]
      exact List.mem_cons_of_mem _ q.start_mem_support)
    obtain ⟨hdeg, hs⟩ := edgeSide_ssubset T hf h h' hvb
    rw [SimpleGraph.Walk.darts_cons, List.mem_cons] at he
    rcases he with rfl | he
    · exact ⟨hdeg, hs⟩
    · obtain ⟨hdeg', hs'⟩ := ih h' hp.of_cons e he
      exact ⟨hdeg', hs'.trans hs⟩

/-! ### Recovering the weights -/

/-- Two weightings that agree on the cords agree on every edge `va` with `v` interior, by strong
induction on the size of the cluster on the `a` side: the path from `v` to the representative of
that cluster has the same total weight for both, and its edges after `va` lead to smaller
clusters. -/
private theorem weight_eq_of_degree_eq_three (T : UnrootedBinaryTree X) {L : SimpleGraph X}
    {f : Finset X → X} (hf : IsClusterTransversal T f) (hL : InducesTripletCover T f L)
    {w w' : Sym2 T.V → ℝ} {d d' : X → X → ℝ}
    (hw : IsProperPathMetric T.G (fun x => T.label x) w d)
    (hw' : IsProperPathMetric T.G (fun x => T.label x) w' d') (hd : IsLIsometric L d d')
    {v a : T.V} (hv : T.G.degree v = 3) (ha : T.G.Adj v a) : w s(v, a) = w' s(v, a) := by
  induction hn : (edgeSide T v a).card using Nat.strong_induction_on generalizing v a with
  | _ n ih =>
    obtain ⟨p, hp, -⟩ := T.isTree.connected.exists_path_of_dist v (T.label (f (edgeSide T v a)))
    have hsum := sum_edges_eq T hf hL hw hw' hd hv ha hp
    obtain ⟨q, rfl⟩ := path_eq_cons T ha (hf _ (edgeSide_mem_edgeSplits T ha)) hp
    have hq : q.edges.map w = q.edges.map w' := by
      refine List.map_congr_left fun e he => ?_
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp he
      obtain ⟨hdeg, hs⟩ := edgeSide_ssubset_of_mem_darts T hf q ha hp t ht
      exact ih _ (hn ▸ Finset.card_lt_card hs) hdeg t.adj rfl
    rw [SimpleGraph.Walk.edges_cons, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons,
      hq] at hsum
    exact add_right_cancel hsum

omit [Fintype X] [DecidableEq X] in
/-- On at least three leaves, every edge has an interior endpoint. -/
private theorem degree_eq_three_or (T : UnrootedBinaryTree X) (hX : 3 ≤ Nat.card X) {u v : T.V}
    (huv : T.G.Adj u v) : T.G.degree u = 3 ∨ T.G.degree v = 3 := by
  classical
  have : Finite X := Nat.finite_of_card_ne_zero (by omega)
  have : Fintype X := Fintype.ofFinite X
  by_contra! hdeg
  have hleaf : ∀ z : T.V, T.G.degree z ≠ 3 → ∃ x, (T.label x : T.V) = z := fun z hz =>
    ⟨T.label.symm ⟨z, not_imp_comm.mp (T.degree_eq_three z) hz⟩, by simp⟩
  obtain ⟨x, rfl⟩ := hleaf u hdeg.1
  obtain ⟨y, rfl⟩ := hleaf v hdeg.2
  have h := Finset.card_add_card_compl (edgeSide T (T.label x) (T.label y))
  rw [compl_edgeSide T huv, edgeSide_of_leaf T huv, edgeSide_of_leaf T huv.symm,
    Finset.card_singleton, Finset.card_singleton] at h
  rw [Nat.card_eq_fintype_card] at hX
  omega

/-- For a binary tree on at least three leaves, a triplet cover induced by any
cluster transversal determines the positive edge weights on the given topology.

Source: [K. T. Huber and M. Steel, *Reconstructing fully-resolved trees from triplet
cover distances* (§2) (not read; unverified)][hubersteel2012triplet]. -/
theorem tripletCover_isEdgeWeightLasso (T : UnrootedBinaryTree X) (L : SimpleGraph X)
    (f : Finset X → X) :
    3 ≤ Nat.card X → IsClusterTransversal T f → InducesTripletCover T f L →
      IsEdgeWeightLasso T L := by
  intro hX hf hL w w' d d' hw hw' hd e
  induction e using Sym2.ind with
  | _ u v =>
    intro he
    have huv : T.G.Adj u v := he
    rcases degree_eq_three_or T hX huv with h | h
    · exact weight_eq_of_degree_eq_three T hf hL hw hw' hd h huv
    · rw [Sym2.eq_swap]
      exact weight_eq_of_degree_eq_three T hf hL hw hw' hd h huv.symm

end WantedExt.Biology.Phylogenetics.Lassos
