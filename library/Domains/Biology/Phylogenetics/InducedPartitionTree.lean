/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Phylogenetics.TaxonCoverageDecisiveness
public import MathlibExt.Combinatorics.SimpleGraph.TreeSuppression

/-!
# Induced partition trees and their edge maps

The edges are unordered pairs of vertices. Restriction keeps a split precisely when both
sides meet the retained taxa; reversing the endpoints does not change its image edge.
-/

public section

namespace WantedExt.Biology.InducedPartitionTreeWanted

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits
open Domains.Biology.Phylogenetics.TaxonCoverageDecisiveness
  (induced subtype_mem_edgeSplits_induced)

/-- The vertices of the minimal subtree spanning the leaves in `Y`. In a tree, the distance
equality means that `v` lies on the path between the two selected leaves, which may coincide.

Sources: Chernomor, von Haeseler and Minh (2016), Background,
https://doi.org/10.1093/sysbio/syw037. -/
@[expose, nolint unusedArguments]
def partitionHull {X : Type} [DecidableEq X] (T : UnrootedBinaryTree X) (Y : Finset X) :
    Set T.V :=
  {v | ∃ x ∈ Y, ∃ y ∈ Y,
    T.G.dist (T.label x) v + T.G.dist v (T.label y) = T.G.dist (T.label x) (T.label y)}

/-- For an unrooted binary tree `T` and a finite set `Y` of taxa, the hull of `Y` is the path hull
of the leaves labelled by `Y`: a tree is connected, so the reachability conditions in
`SimpleGraph.pathHull` always hold.

Sources: derived here from the two definitions. -/
theorem partitionHull_eq_pathHull {X : Type} [DecidableEq X] (T : UnrootedBinaryTree X)
    (Y : Finset X) :
    partitionHull T Y = T.G.pathHull fun y : Y => (T.label y.val).val := by
  ext v
  constructor
  · rintro ⟨x, hx, y, hy, h⟩
    exact ⟨⟨x, hx⟩, ⟨y, hy⟩, T.isTree.connected _ v, T.isTree.connected v _, h⟩
  · rintro ⟨x, y, -, -, h⟩
    exact ⟨x.val, x.property, y.val, y.property, h⟩

/-- Given an unrooted binary tree `T` on decidably distinguishable taxa, a finite set `Y`, and
an unrooted binary tree `S` on `Y`, `S` is a pruning and suppression of `T` if its vertices
correspond bijectively to the non-degree-two vertices of the hull, with matching leaf labels.
Two vertices of `S` are adjacent exactly when they are distinct and joined in the hull by a
path all of whose internal vertices have degree two there.

Sources: Chernomor, von Haeseler and Minh (2016), Background,
https://doi.org/10.1093/sysbio/syw037. -/
@[expose] def IsInducedPartitionTree {X : Type} [DecidableEq X] (T : UnrootedBinaryTree X)
    (Y : Finset X) (S : UnrootedBinaryTree Y) : Prop := by
  classical
  let H := T.G.induce (partitionHull T Y)
  exact ∃ e : S.V ≃ {v : partitionHull T Y // H.degree v ≠ 2},
    (∀ y : Y, (e (S.label y)).1.1 = T.label y.1) ∧
    ∀ u v : S.V, S.G.Adj u v ↔ u ≠ v ∧
      ∃ p : H.Walk (e u).1 (e v).1, p.IsPath ∧
        ∀ w ∈ p.support, w ≠ (e u).1 → w ≠ (e v).1 → H.degree w = 2

/-- Given a binary tree `T` on finite taxa with decidable equality, a subset `Y`, a binary
tree `S` on `Y`, and a function `f` from unordered edges of `T` to optional edges of `S`,
consider an edge `u – v` of `T`. Its sides `A` (taxa nearer `v`) and `B` (taxa nearer `u`) are
nonempty, disjoint and cover the taxa. Its image is `none` exactly when a side misses `Y`;
otherwise it is an edge `p – q` of `S` whose side nearer `q` is `A ∩ Y` and whose side nearer
`p` is `B ∩ Y`.

Sources: Chernomor, von Haeseler and Minh (2016), equation (2),
https://doi.org/10.1093/sysbio/syw037. -/
@[expose] def IsPartitionEdgeMap {X : Type} [Fintype X] [DecidableEq X] (T : UnrootedBinaryTree X)
    (Y : Finset X) (S : UnrootedBinaryTree Y)
    (f : T.G.edgeSet → Option S.G.edgeSet) : Prop :=
  ∀ (u v : T.V) (huv : T.G.Adj u v),
    let A := edgeSide T u v
    let B := edgeSide T v u
    let AY := A.subtype (fun x => x ∈ Y)
    let BY := B.subtype (fun x => x ∈ Y)
    A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ A ∪ B = Finset.univ ∧
      (f ⟨s(u, v), huv⟩ = none ↔ ¬AY.Nonempty ∨ ¬BY.Nonempty) ∧
      (AY.Nonempty → BY.Nonempty → ∃ (p q : S.V) (hpq : S.G.Adj p q),
        f ⟨s(u, v), huv⟩ = some ⟨s(p, q), hpq⟩ ∧
          edgeSide S p q = AY ∧ edgeSide S q p = BY)

private theorem edgeSide_mem {X : Type} [Fintype X] [DecidableEq X] (T : UnrootedBinaryTree X)
    {u v : T.V} (h : T.G.Adj u v) : edgeSide T u v ∈ edgeSplits T := by
  apply Finset.mem_image_of_mem (a := (u, v))
  simp [h]

private theorem side_nonempty {X : Type} [Fintype X] [DecidableEq X] (T : UnrootedBinaryTree X)
    (a : X) {A : Finset X} (ha : A ∈ edgeSplits T) : A.Nonempty := by
  rw [← splitSet_eq_edgeSplits T a, splitSet, Finset.mem_union] at ha
  rcases ha with ha | ha
  · exact ((isBinaryHierarchy_clusterSet T a).2.1 _ ha).1
  · obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp ha
    exact ⟨a, Finset.mem_compl.mpr (notMem_of_mem_clusterSet T a hB)⟩

private theorem sub_compl {X : Type} [Fintype X] [DecidableEq X] (A Y : Finset X) :
    (A.subtype (· ∈ Y))ᶜ = Aᶜ.subtype (· ∈ Y) := by ext; simp

private theorem oriented_image {X : Type} [Fintype X] [DecidableEq X] (T : UnrootedBinaryTree X)
    (Y : Finset X) (hY : 2 ≤ Y.card) {u v : T.V} (h : T.G.Adj u v)
    (ha : ((edgeSide T u v).subtype (· ∈ Y)).Nonempty)
    (hb : ((edgeSide T v u).subtype (· ∈ Y)).Nonempty) :
    ∃ (p q : (induced T Y hY).V), (induced T Y hY).G.Adj p q ∧
      edgeSide (induced T Y hY) p q = (edgeSide T u v).subtype (· ∈ Y) ∧
      edgeSide (induced T Y hY) q p = (edgeSide T v u).subtype (· ∈ Y) := by
  obtain ⟨a, ha⟩ := ha
  obtain ⟨b, hb⟩ := hb
  have h₁ := Finset.mem_subtype.mp ha
  have h₂ := Finset.mem_subtype.mp hb
  rw [← compl_edgeSide T h, Finset.mem_compl] at h₂
  have hproper : edgeSide T u v ∩ Y ≠ Y := by
    intro he
    exact h₂ (Finset.mem_inter.mp (show b.val ∈ edgeSide T u v ∩ Y by rw [he]; exact b.2)).1
  have hm := subtype_mem_edgeSplits_induced T Y hY (edgeSide_mem T h)
    ⟨a.1, Finset.mem_inter.mpr ⟨h₁, a.2⟩⟩ hproper
  rcases Finset.mem_image.mp hm with ⟨⟨p, q⟩, hpq, he⟩
  have hp : (induced T Y hY).G.Adj p q := (Finset.mem_filter.mp hpq).2
  refine ⟨p, q, hp, he, ?_⟩
  rw [← compl_edgeSide _ hp, he, sub_compl, compl_edgeSide T h]

private def Carries {X : Type} [Fintype X] [DecidableEq X] (T : UnrootedBinaryTree X)
    (Y : Finset X) (S : UnrootedBinaryTree Y) (e : T.G.edgeSet) (d : S.G.edgeSet) : Prop :=
  ∀ u v, e.val = s(u, v) → ∃ (p q : S.V), S.G.Adj p q ∧ d.val = s(p, q) ∧
    edgeSide S p q = (edgeSide T u v).subtype (· ∈ Y) ∧
    edgeSide S q p = (edgeSide T v u).subtype (· ∈ Y)

private theorem carries_mk_iff {X : Type} [Fintype X] [DecidableEq X]
    (T : UnrootedBinaryTree X) (Y : Finset X) (S : UnrootedBinaryTree Y)
    {u v : T.V} (h : T.G.Adj u v) (d : S.G.edgeSet) :
    Carries T Y S ⟨s(u, v), h⟩ d ↔ ∃ p q, S.G.Adj p q ∧ d.val = s(p, q) ∧
      edgeSide S p q = (edgeSide T u v).subtype (· ∈ Y) ∧
      edgeSide S q p = (edgeSide T v u).subtype (· ∈ Y) := by
  refine ⟨fun he => he u v rfl, ?_⟩
  rintro ⟨p, q, hpq, he, h₁, h₂⟩ x y hxy
  rcases Sym2.eq_iff.mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨p, q, hpq, he, h₁, h₂⟩
  · exact ⟨q, p, hpq.symm, he.trans Sym2.eq_swap, h₂, h₁⟩

/-- For a finite set of taxa with decidable equality, an unrooted binary tree `T` and a
partition `Y` containing at least two taxa, return an edge of the induced tree displaying the
restricted sides (in either orientation), or `none` if there is no such edge.

Sources: Chernomor, von Haeseler and Minh (2016), equation (2),
https://doi.org/10.1093/sysbio/syw037. -/
noncomputable def partitionEdgeMap {X : Type} [Fintype X] [DecidableEq X]
    (T : UnrootedBinaryTree X) (Y : Finset X) (hY : 2 ≤ Y.card) (e : T.G.edgeSet) :
    Option (induced T Y hY).G.edgeSet := by
  classical
  exact if h : ∃ d, Carries T Y (induced T Y hY) e d then some h.choose else none

/-- For `T` an unrooted binary tree on finite taxa with decidable equality and `Y` retaining at
least two taxa, `partitionEdgeMap` satisfies the split restriction formula on unoriented edges.

Sources: Chernomor, von Haeseler and Minh (2016), equation (2),
https://doi.org/10.1093/sysbio/syw037. -/
theorem partitionEdgeMap_spec {X : Type} [Fintype X] [DecidableEq X]
    (T : UnrootedBinaryTree X) (Y : Finset X) (hY : 2 ≤ Y.card) :
    IsPartitionEdgeMap T Y (induced T Y hY) (partitionEdgeMap T Y hY) := by
  classical
  let S := induced T Y hY
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < Y.card)
  intro u v huv
  dsimp only
  have hc := compl_edgeSide T huv
  let e : T.G.edgeSet := ⟨s(u, v), huv⟩
  have exists_image (h₁ : ((edgeSide T u v).subtype (· ∈ Y)).Nonempty)
      (h₂ : ((edgeSide T v u).subtype (· ∈ Y)).Nonempty) : ∃ d, Carries T Y S e d := by
    obtain ⟨p, q, hpq, h₃, h₄⟩ := oriented_image T Y hY huv h₁ h₂
    exact ⟨⟨s(p, q), hpq⟩, (carries_mk_iff T Y S huv _).mpr ⟨p, q, hpq, rfl, h₃, h₄⟩⟩
  refine ⟨side_nonempty T a (edgeSide_mem T huv), side_nonempty T a (edgeSide_mem T huv.symm),
    hc ▸ disjoint_compl_right, hc ▸ sup_compl_eq_top, ?_, ?_⟩
  · change (partitionEdgeMap T Y hY e = none) ↔ _
    unfold partitionEdgeMap
    split_ifs with hex
    · obtain ⟨p, q, hpq, -, h₁, h₂⟩ := hex.choose_spec u v rfl
      have h₃ := side_nonempty S ⟨a, ha⟩ (edgeSide_mem S hpq)
      have h₄ := side_nonempty S ⟨a, ha⟩ (edgeSide_mem S hpq.symm)
      rw [h₁] at h₃
      rw [h₂] at h₄
      simp [h₃, h₄]
    · simp only [true_iff]
      by_contra! h
      exact hex (exists_image h.1 h.2)
  · intro h₁ h₂
    have hex := exists_image h₁ h₂
    obtain ⟨p, q, hpq, he, h₃, h₄⟩ := hex.choose_spec u v rfl
    refine ⟨p, q, hpq, ?_, h₃, h₄⟩
    change partitionEdgeMap T Y hY e = _
    rw [partitionEdgeMap, dite_eq_left hex]
    exact congrArg some (Subtype.ext he)

/-- On a finite set of decidably distinguishable taxa, take any two edges of the same unrooted
binary tree, oriented so that their forward sides agree when restricted to a partition of at
least two taxa. Their unordered images in the induced tree are equal, including the case where
both images are absent.

Sources: Chernomor, von Haeseler and Minh (2016), equation (2),
https://doi.org/10.1093/sysbio/syw037; equality of images derived here. -/
theorem partitionEdgeMap_eq_of_side_eq {X : Type} [Fintype X] [DecidableEq X]
    (T : UnrootedBinaryTree X) (Y : Finset X) (hY : 2 ≤ Y.card) {u v x y : T.V}
    (huv : T.G.Adj u v) (hxy : T.G.Adj x y)
    (he : (edgeSide T u v).subtype (· ∈ Y) = (edgeSide T x y).subtype (· ∈ Y)) :
    partitionEdgeMap T Y hY ⟨s(u, v), huv⟩ = partitionEdgeMap T Y hY ⟨s(x, y), hxy⟩ := by
  classical
  let S := induced T Y hY
  have he' := congrArg (fun A : Finset Y => Aᶜ) he
  simp only [sub_compl, compl_edgeSide T huv, compl_edgeSide T hxy] at he'
  have hpred : Carries T Y S ⟨s(u, v), huv⟩ = Carries T Y S ⟨s(x, y), hxy⟩ := by
    funext d
    exact propext (by rw [carries_mk_iff, carries_mk_iff, he, he'])
  let pick (P : S.G.edgeSet → Prop) : Option S.G.edgeSet :=
    if h : ∃ d, P d then some h.choose else none
  exact congrArg pick hpred

section Hull

attribute [local instance] Classical.propDecidable

variable {X : Type} [DecidableEq X] (T : UnrootedBinaryTree X) (Y : Finset X)

private abbrev H := T.G.induce (partitionHull T Y)
private abbrev R := {v : partitionHull T Y // (H T Y).degree v ≠ 2}

private def mark (y : Y) : partitionHull T Y :=
  ⟨(T.label y.val).val, y.val, y.property, y.val, y.property, by simp⟩

private theorem mark_inj : Function.Injective (mark T Y) :=
  fun _ _ h => Subtype.ext (T.label.injective (Subtype.ext
    (congrArg (fun v : partitionHull T Y => v.val) h)))

private theorem hull_tree (hY : 2 ≤ Y.card) : (H T Y).IsTree := by
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < Y.card)
  let _ : Nonempty Y := ⟨⟨a, ha⟩⟩
  change (T.G.induce (partitionHull T Y)).IsTree
  rw [partitionHull_eq_pathHull]
  exact T.isTree.induce_pathHull _

private theorem hull_degree_le (v : partitionHull T Y) : (H T Y).degree v ≤ T.G.degree v.val := by
  classical
  have h := congrArg Finset.card (SimpleGraph.map_neighborFinset_induce (G := T.G) v)
  rw [Finset.card_map] at h
  exact h.le.trans (Finset.card_le_card Finset.inter_subset_left)

private theorem hull_pos (hY : 2 ≤ Y.card) (v : partitionHull T Y) : 0 < (H T Y).degree v := by
  let _ : Nontrivial Y := Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_coe]; omega)
  let _ : Nontrivial (partitionHull T Y) := (mark_inj T Y).nontrivial
  exact ((H T Y).degree_pos_iff_exists_adj v).mpr
    ((hull_tree T Y hY).connected.preconnected.exists_adj_of_nontrivial v)

private theorem mark_degree (hY : 2 ≤ Y.card) (y : Y) : (H T Y).degree (mark T Y y) = 1 := by
  have h := hull_degree_le T Y (mark T Y y)
  change (H T Y).degree (mark T Y y) ≤ T.G.degree (T.label y.val) at h
  rw [(T.label y.val).property] at h
  have := hull_pos T Y hY (mark T Y y)
  omega

private theorem two_le_hull_degree (v : partitionHull T Y)
    (hv : ∀ y : Y, v.val ≠ (T.label y.val).val) : 2 ≤ (H T Y).degree v := by
  have key : ∀ s : Set T.V, s = T.G.pathHull (fun y : Y => (T.label y.val).val) → ∀ w : s,
      (∀ y : Y, w.val ≠ (T.label y.val).val) → 2 ≤ (T.G.induce s).degree w := by
    rintro _ rfl w hw
    exact T.isTree.two_le_degree_pathHull_of_not_marked _ w hw
  exact key _ (partitionHull_eq_pathHull T Y) v hv

private theorem hull_leaf (v : partitionHull T Y) (hv : (H T Y).degree v = 1) :
    ∃ y, mark T Y y = v := by
  by_contra! hn
  have h := two_le_hull_degree T Y v (fun i hi => hn i (Subtype.ext hi.symm))
  omega

private def retainedMark (hY : 2 ≤ Y.card) (y : Y) : R T Y :=
  ⟨mark T Y y, by rw [mark_degree T Y hY]; decide⟩

private noncomputable def hullTree (hY : 2 ≤ Y.card) (K : SimpleGraph (R T Y)) (ht : K.IsTree)
    (hd : ∀ v, K.degree v = (H T Y).degree v.val) : UnrootedBinaryTree Y := by
  let lab (y : Y) : {v : R T Y // K.degree v = 1} :=
    ⟨retainedMark T Y hY y, (hd _).trans (mark_degree T Y hY y)⟩
  refine { V := R T Y, G := K, isTree := ht, label := Equiv.ofBijective lab ⟨?_, ?_⟩,
           degree_eq_three := ?_ }
  · exact fun _ _ h => mark_inj T Y
      (congrArg (fun v : {r : R T Y // K.degree r = 1} => v.val.val) h)
  · rintro ⟨v, hv⟩
    obtain ⟨y, hy⟩ := hull_leaf T Y v.val ((hd v).symm.trans hv)
    exact ⟨y, Subtype.ext (Subtype.ext hy)⟩
  · intro v hv
    have h₀ := hull_pos T Y hY v.val
    have h₂ := v.property
    have hle := hull_degree_le T Y v.val
    have h3 : T.G.degree v.val.val ≤ 3 := by
      by_cases he : T.G.degree v.val.val = 1
      · omega
      · exact (T.degree_eq_three _ he).le
    rw [hd] at hv ⊢
    omega

private abbrev retained : Set (partitionHull T Y) := {v | (H T Y).degree v ≠ 2}

private theorem geometric_induced [Fintype X] (hY : 2 ≤ Y.card) :
    IsInducedPartitionTree T Y (induced T Y hY) := by
  classical
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < Y.card)
  let b : Y := ⟨a, ha⟩
  -- Build the tree directly on the branch vertices and leaves of the marked hull.
  let P := retained T Y
  let K := (H T Y).pathTrace P
  have ht := hull_tree T Y hY
  have omitted (v : partitionHull T Y) (hv : v ∉ P) : (H T Y).degree v = 2 := not_not.mp hv
  have hne : P.Nonempty := ⟨(retainedMark T Y hY b).val, (retainedMark T Y hY b).property⟩
  have hk := ht.pathTrace P hne omitted
  have hd (v : R T Y) : K.degree v = (H T Y).degree v.val := by
    let degree (d : Fintype (K.neighborSet v)) := @SimpleGraph.degree _ K v d
    exact (congrArg degree (Subsingleton.elim _ _)).trans (ht.degree_pathTrace P omitted v)
  let U := hullTree T Y hY K hk hd
  have hdist (v w : partitionHull T Y) := T.isTree.dist_induce_of_connected ht.connected v w
  -- Each edge of the trace starts with a hull edge separating the same retained taxa.
  have hsub : edgeSplits U ⊆ edgeSplits (induced T Y hY) := by
    intro A hA
    obtain ⟨⟨p, q⟩, hmem, rfl⟩ := Finset.mem_image.mp hA
    have hpq : K.Adj p q := (Finset.mem_filter.mp hmem).2
    obtain ⟨n, hpn, hside⟩ := ht.exists_adj_same_side_pathTrace hk hpq
    have hadj : T.G.Adj p.val.val n.val := hpn
    have eq : edgeSide U p q = (edgeSide T p.val.val n.val).subtype (· ∈ Y) := by
      ext t
      simp only [edgeSide, Finset.mem_subtype, Finset.mem_filter, Finset.mem_univ, true_and]
      change K.dist (retainedMark T Y hY t) q < K.dist (retainedMark T Y hY t) p ↔
        T.G.dist (mark T Y t).val n.val < T.G.dist (mark T Y t).val p.val.val
      rw [← hdist (mark T Y t) n, ← hdist (mark T Y t) p.val]
      exact hside (retainedMark T Y hY t)
    have he' := congrArg (fun C : Finset Y => Cᶜ) eq
    rw [compl_edgeSide U hpq, sub_compl, compl_edgeSide T hadj] at he'
    have hqn := side_nonempty U b (edgeSide_mem U (u := p) (v := q) hpq)
    have hpn' := side_nonempty U b (edgeSide_mem U (u := q) (v := p) hpq.symm)
    rw [eq] at hqn
    rw [he'] at hpn'
    obtain ⟨s, hs⟩ := hqn
    obtain ⟨t, ht'⟩ := hpn'
    have h₁ := Finset.mem_subtype.mp hs
    have h₂ := Finset.mem_subtype.mp ht'
    rw [← compl_edgeSide T hadj, Finset.mem_compl] at h₂
    rw [eq]
    apply subtype_mem_edgeSplits_induced T Y hY (edgeSide_mem T hadj)
      ⟨s.val, Finset.mem_inter.mpr ⟨h₁, s.property⟩⟩
    intro he
    exact h₂ (Finset.mem_inter.mp (show t.val ∈ edgeSide T p.val.val n.val ∩ Y by
      rw [he]; exact t.property)).1
  -- Split containment suffices for isomorphism because both trees are binary.
  obtain ⟨e, he⟩ := Domains.Biology.Phylogenetics.TaxonCoverageDecisiveness.iso_of_edgeSplits_subset
    b hsub
  refine ⟨e.symm.toEquiv, ?_, ?_⟩
  · intro t
    have ht' : e.symm ((induced T Y hY).label t) = U.label t := by rw [← he, e.symm_apply_apply]
    exact congrArg (fun z : R T Y => z.val.val) ht'
  · intro u v
    rw [← e.symm.map_adj_iff]
    change K.Adj (e.symm u) (e.symm v) ↔ _
    change (_ ∧ _) ↔ _
    constructor
    · rintro ⟨hn, w, hw, hi⟩
      exact ⟨fun eq => hn (congrArg e.symm eq), w, hw, fun z hz hu hv =>
        not_not.mp (hi z hz hu hv)⟩
    · rintro ⟨hn, w, hw, hi⟩
      exact ⟨fun eq => hn (e.symm.injective eq), w, hw, fun z hz hu hv =>
        not_not.mpr (hi z hz hu hv)⟩

end Hull

/-- For a family `Y` of `k` subsets of a finite set `X` of decidably distinguishable taxa,
this data assigns a restricted tree and an optional-edge map to every unrooted binary tree
on `X` and every partition with at least two taxa. The tree realizes pruning and degree-two
suppression; the edge map realizes restriction of the two split sides. No size condition is
required of any other partition.

Sources: Chernomor, von Haeseler and Minh (2016), Background and equation (2),
https://doi.org/10.1093/sysbio/syw037. -/
structure SupermatrixPartitionTrees (X : Type) [Fintype X] [DecidableEq X] (k : ℕ)
    (Y : Fin k → Finset X) where
  /-- For each species tree `T` on `X` and each partition `i` containing at least two taxa, a
  binary tree on the taxa of `Y i`.

Sources: Chernomor, von Haeseler and Minh (2016), Background. -/
  induced : (T : UnrootedBinaryTree X) → (i : Fin k) →
    2 ≤ (Y i).card → UnrootedBinaryTree (Y i)
  /-- For every species tree `T` and eligible partition `i`, the assigned tree is obtained
  from the hull on `Y i` by suppressing degree-two vertices and retaining the leaf labels.

Sources: Chernomor, von Haeseler and Minh (2016), Background. -/
  prune_suppress : ∀ T i h, IsInducedPartitionTree T (Y i) (induced T i h)
  /-- For each species tree and each partition with at least two taxa, a function from edges
  of the species tree to optional edges of its assigned partition tree.

Sources: Chernomor, von Haeseler and Minh (2016), equation (2). -/
  edgeMap : (T : UnrootedBinaryTree X) → (i : Fin k) → (h : 2 ≤ (Y i).card) →
    T.G.edgeSet → Option (induced T i h).G.edgeSet
  /-- For every species tree and every eligible partition, the map discards exactly the edges
  with a side missing the partition and otherwise displays both restricted sides.

Sources: Chernomor, von Haeseler and Minh (2016), equation (2). -/
  edgeMap_spec : ∀ T i h, IsPartitionEdgeMap T (Y i) (induced T i h) (edgeMap T i h)

/-- For binary trees on finite, decidably distinguishable taxa with assigned partition trees
`D`, a partial terrace on `J` requires `J` nonempty and the two induced trees to be isomorphic
preserving labels for every partition in `J`; each selected partition must have at least two taxa.

Sources: Chernomor, von Haeseler and Minh (2016), Background,
https://doi.org/10.1093/sysbio/syw037. -/
@[expose] def PartialTerrace {X : Type} [Fintype X] [DecidableEq X] {k : ℕ}
    {Y : Fin k → Finset X} (D : SupermatrixPartitionTrees X k Y)
    (J : Finset (Fin k)) (hJ : ∀ j ∈ J, 2 ≤ (Y j).card)
    (T₁ T₂ : UnrootedBinaryTree X) : Prop :=
  J.Nonempty ∧ ∀ (j : Fin k) (hj : j ∈ J),
    (D.induced T₁ j (hJ j hj)).Iso (D.induced T₂ j (hJ j hj))

/-- For binary trees on finite, decidably distinguishable taxa with assigned partition trees
`D`, all `k` partitions containing at least two taxa, a full terrace means label-preserving
isomorphism of their induced trees on every partition. For an empty family this is vacuous.

Sources: Sanderson, McMahon and Steel (2011), *Terraces in phylogenetic tree space*;
Chernomor, von Haeseler and Minh (2016), Background, https://doi.org/10.1093/sysbio/syw037. -/
@[expose] def FullTerrace {X : Type} [Fintype X] [DecidableEq X] {k : ℕ}
    {Y : Fin k → Finset X} (D : SupermatrixPartitionTrees X k Y)
    (hY : ∀ i, 2 ≤ (Y i).card) (T₁ T₂ : UnrootedBinaryTree X) : Prop :=
  ∀ i : Fin k, (D.induced T₁ i (hY i)).Iso (D.induced T₂ i (hY i))

set_option linter.unusedVariables false in
/-- **Induced partition trees and the edge map of a supermatrix.** Given at least two
partitions of finite, decidably distinguishable taxa, assign to every unrooted binary species
tree and each partition with at least two taxa its pruned, degree-two-suppressed tree.
Map an original edge to the induced edge displaying its restricted split when both sides meet
the partition, and to `none` otherwise. Several original edges may map to the same edge after
suppression. `PartialTerrace` compares induced trees on a nonempty selection; `FullTerrace`
uses all partitions, with the same size condition wherever an induced tree is used. The lower
bound on the number of partitions is a supermatrix convention, not needed by the construction.

Sources: Chernomor, von Haeseler and Minh (2016), Background and equation (2),
https://doi.org/10.1093/sysbio/syw037. -/
noncomputable def inducedPartitionTrees (X : Type) [Fintype X] [DecidableEq X]
    (k : ℕ) (hk : 2 ≤ k) (Y : Fin k → Finset X) : SupermatrixPartitionTrees X k Y where
  induced T i h := induced T (Y i) h
  prune_suppress T i h := geometric_induced T (Y i) h
  edgeMap T i h := partitionEdgeMap T (Y i) h
  edgeMap_spec T i h := partitionEdgeMap_spec T (Y i) h

end WantedExt.Biology.InducedPartitionTreeWanted
