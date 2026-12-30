/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Digraph.FiniteDAG
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Multiset.Sort

/-!
# Clade size metaconcept of rooted tree balance

A rooted tree `RootedTree n` is a finite rooted tree with `n` leaves and no vertex with exactly
one child, and the clade size `cladeSize T v` of a vertex `v` is the number of leaves below it,
`v` itself included. Tree shapes `TreeShape n` are the classes of rooted trees under
root-preserving graph isomorphisms. For a function `f` on the reals at least `2`, the clade size
metaconcept of `f` sums `f` over the clade sizes of the internal vertices.

## Main results

* `cladeSizeMetaconcept`: for every `n ≥ 1`, the clade size metaconcept of rooted trees with `n`
  leaves. Every internal vertex has clade size at least `2`; the clade size sequence of a tree
  shape lists the clade sizes of the internal vertices of any of its trees in ascending order;
  the metaconcept of `f` is both the sum of `f` over the internal vertices and its sum over the
  sequence; and a tree with one leaf is a single vertex, with the empty sequence and the value
  `0`.

## Implementation notes

The definitions keep the names, the namespace and the docstrings they had as wanted statements;
`cladeSizeMetaconcept` is supplied as a structure whose fields hold its properties, and its
body is not exposed. The arguments are derived here. An internal vertex has at least two
children, which lie above two distinct leaves: every vertex reaches a leaf, along a topological
order, and two children of a vertex have no common descendant, as every vertex other than the
root has a single parent. A root-preserving isomorphism maps the leaves, the reachability
relation and the internal vertices of one tree to those of the other, so it preserves clade
sizes, and the clade size sequence, the sorted multiset of the clade sizes of the internal
vertices, depends only on the tree shape. A tree with one leaf has no internal vertex, since an
internal vertex lies above two leaves, so its vertices are all leaves and it has one vertex.

## References

* M. Fischer, T. N. Hamann and K. Wicke, "Metaconcepts of rooted tree balance", Bulletin of
  Mathematical Biology 87(9) (2025), 134, Section 2.1 (pp. 3–4), the clade size sequence
  (p. 7), the clade size metaconcept of order one (p. 8) and 2-positive functions (p. 9),
  https://doi.org/10.1007/s11538-025-01509-y.
-/

@[expose] public section

open scoped BigOperators

namespace WantedExt.Biology.CladeSizeMetaconceptWanted

noncomputable section

open Classical in
def children {m : ℕ} (G : Digraph (Fin m)) (v : Fin m) : Finset (Fin m) :=
  Finset.univ.filter (G.Adj v)

open Classical in
/-- A finite rooted tree with `n` leaves and no vertex having exactly one child. -/
structure RootedTree (n : ℕ) where
  /-- The number of vertices. -/
  vertexCount : ℕ
  /-- The directed graph on the vertices. -/
  graph : Digraph (Fin vertexCount)
  /-- The root. -/
  root : Fin vertexCount
  isRootedTree : graph.IsRootedTree root
  noUnary : ∀ v, (children graph v).card ≠ 1
  leafCount : graph.leaves.card = n

open Classical in
def internalVertices {n : ℕ} (T : RootedTree n) : Finset (Fin T.vertexCount) :=
  Finset.univ \ T.graph.leaves

open Classical in
/-- The number of actual descendant leaves; reachability includes the vertex itself. -/
def cladeSize {n : ℕ} (T : RootedTree n) (v : Fin T.vertexCount) : ℕ :=
  (T.graph.leaves.filter (Relation.ReflTransGen T.graph.Adj v)).card

def Isomorphic {n : ℕ} (T U : RootedTree n) : Prop :=
  ∃ e : Fin T.vertexCount ≃ Fin U.vertexCount,
    e T.root = U.root ∧ ∀ v w, T.graph.Adj v w ↔ U.graph.Adj (e v) (e w)

/-- Unlabelled, unordered tree shapes, identified by root-preserving graph isomorphisms. -/
def TreeShape (n : ℕ) : Type := Quot (Isomorphic (n := n))

def treeShape {n : ℕ} (T : RootedTree n) : TreeShape n := Quot.mk _ T

def IsBinary {n : ℕ} (T : RootedTree n) : Prop :=
  ∀ v ∈ internalVertices T, (children T.graph v).card = 2

def BinaryTreeShape (n : ℕ) : Type :=
  {q : TreeShape n // ∃ T : RootedTree n, treeShape T = q ∧ IsBinary T}

abbrev RealGeTwo : Type := {x : ℝ // 2 ≤ x}

def TwoPositive (f : RealGeTwo → ℝ) : Prop := ∀ x, 0 < f x

open Classical in
/- Data and defining identities for the first-order clade size statistic. -/
structure CladeSizeMetaconcept (n : ℕ) where
  cladeSize_ge_two : ∀ (T : RootedTree n) (v : Fin T.vertexCount),
    v ∈ internalVertices T → 2 ≤ (cladeSize T v : ℝ)
  /-- The sorted clade sizes of the internal vertices of each tree shape. -/
  sequence : TreeShape n → List RealGeTwo
  sequence_sorted : ∀ q, (sequence q).Pairwise (· ≤ ·)
  sequence_multiset : ∀ T : RootedTree n,
    (sequence (treeShape T) : Multiset RealGeTwo) =
      (internalVertices T).attach.val.map
        (fun v => ⟨(cladeSize T v : ℝ), cladeSize_ge_two T v v.property⟩)
  /-- The sum of a function over the clade sizes of the internal vertices of each tree shape. -/
  statistic : (RealGeTwo → ℝ) → TreeShape n → ℝ
  statistic_internal : ∀ (f : RealGeTwo → ℝ) (T : RootedTree n),
    statistic f (treeShape T) =
      ∑ v ∈ (internalVertices T).attach,
        f ⟨(cladeSize T v : ℝ), cladeSize_ge_two T v v.property⟩
  statistic_sequence : ∀ (f : RealGeTwo → ℝ) (q : TreeShape n),
    statistic f q = ((sequence q).map f).sum
  singleton : n = 1 → ∀ T : RootedTree n,
    T.vertexCount = 1 ∧ internalVertices T = ∅ ∧
      sequence (treeShape T) = [] ∧ ∀ f : RealGeTwo → ℝ, statistic f (treeShape T) = 0

def binaryStatistic {n : ℕ} (C : CladeSizeMetaconcept n) (f : RealGeTwo → ℝ)
    (T : BinaryTreeShape n) : ℝ := C.statistic f T.val

section Construction

open Classical in
-- Every vertex of a finite acyclic digraph reaches a leaf: following arcs increases the position
-- in a topological order.
private theorem exists_leaf_reach {V : Type*} [Fintype V] {G : Digraph V} (hG : G.IsAcyclic)
    (w : V) : ∃ l ∈ G.leaves, Relation.ReflTransGen G.Adj w l := by
  obtain ⟨σ, hσ⟩ := hG.exists_isTopologicalOrder
  suffices h : ∀ k, ∀ w : V, Fintype.card V - (σ w : ℕ) = k →
      ∃ l ∈ G.leaves, Relation.ReflTransGen G.Adj w l from h _ w rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro w hk
    by_cases hw : w ∈ G.leaves
    · exact ⟨w, hw, Relation.ReflTransGen.refl⟩
    · rw [Digraph.mem_leaves] at hw
      push Not at hw
      obtain ⟨w', hw'⟩ := hw
      have hlt : (σ w : ℕ) < σ w' := hσ hw'
      have hbound : (σ w' : ℕ) < Fintype.card V := (σ w').isLt
      obtain ⟨l, hl, hr⟩ := ih (Fintype.card V - σ w') (by omega) w' rfl
      exact ⟨l, hl, Relation.ReflTransGen.head hw' hr⟩

-- In a rooted tree, two vertices with a common descendant are comparable: going back from the
-- common descendant, each vertex other than the root has a single parent.
private theorem reach_comparable {V : Type*} {G : Digraph V} {r : V} (hG : G.IsRootedTree r)
    {a x : V} (ha : Relation.ReflTransGen G.Adj a x) :
    ∀ {b : V}, Relation.ReflTransGen G.Adj b x →
      Relation.ReflTransGen G.Adj a b ∨ Relation.ReflTransGen G.Adj b a := by
  induction ha with
  | refl => exact fun hb => Or.inr hb
  | @tail y x hay hyx ih =>
    intro b hb
    rcases hb.cases_tail with hbx | ⟨z, hbz, hzx⟩
    · subst hbx
      exact Or.inl (hay.tail hyx)
    · have hx : x ≠ r := fun h => hG.2.1 y (h ▸ hyx)
      obtain ⟨p, -, hp⟩ := hG.2.2.1 x hx
      have hzy : z = y := (hp z hzx).trans (hp y hyx).symm
      rw [hzy] at hbz
      exact ih hbz

-- In a rooted tree, a child of `v` does not reach another child of `v`: the last arc of such a
-- path would enter the second child from its single parent `v`, closing a cycle through `v`.
private theorem not_reach_sibling {V : Type*} {G : Digraph V} {r : V} (hG : G.IsRootedTree r)
    {v a b : V} (ha : G.Adj v a) (hb : G.Adj v b) (hab : a ≠ b)
    (h : Relation.ReflTransGen G.Adj a b) : False := by
  rcases h.cases_tail with h' | ⟨p, hap, hpb⟩
  · exact hab h'.symm
  · have hb_ne : b ≠ r := fun e => hG.2.1 v (e ▸ hb)
    obtain ⟨q, -, hq⟩ := hG.2.2.1 b hb_ne
    have hpv : p = v := (hq p hpb).trans (hq v hb).symm
    rw [hpv] at hap
    exact hG.1 v (Relation.TransGen.head' ha hap)

-- Two distinct children of a vertex of a rooted tree have no common descendant.
private theorem children_disjoint {V : Type*} {G : Digraph V} {r : V} (hG : G.IsRootedTree r)
    {v w₁ w₂ x : V} (h₁ : G.Adj v w₁) (h₂ : G.Adj v w₂) (hne : w₁ ≠ w₂)
    (hx₁ : Relation.ReflTransGen G.Adj w₁ x) (hx₂ : Relation.ReflTransGen G.Adj w₂ x) : False := by
  rcases reach_comparable hG hx₁ hx₂ with h | h
  · exact not_reach_sibling hG h₁ h₂ hne h
  · exact not_reach_sibling hG h₂ h₁ hne.symm h

open Classical in
-- **Internal clade sizes are at least two.** An internal vertex has a child, hence at least two
-- children, as no vertex has exactly one; they reach two leaves, which are distinct, as the two
-- children have no common descendant, and both lie below the vertex.
private theorem two_le_cladeSize {n : ℕ} (T : RootedTree n) {v : Fin T.vertexCount}
    (hv : v ∈ internalVertices T) : 2 ≤ cladeSize T v := by
  have hG := T.isRootedTree
  have hvl : v ∉ T.graph.leaves := by
    unfold internalVertices at hv
    exact (Finset.mem_sdiff.1 hv).2
  rw [Digraph.mem_leaves] at hvl
  push Not at hvl
  obtain ⟨w₁, h₁⟩ := hvl
  have hw₁ : w₁ ∈ children T.graph v := by
    unfold children
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h₁⟩
  have hcard : 1 < (children T.graph v).card := by
    have hpos : 0 < (children T.graph v).card := Finset.card_pos.2 ⟨w₁, hw₁⟩
    have := T.noUnary v
    omega
  obtain ⟨w₂, hw₂, hne⟩ := Finset.exists_mem_ne hcard w₁
  have h₂ : T.graph.Adj v w₂ := by
    unfold children at hw₂
    exact (Finset.mem_filter.1 hw₂).2
  obtain ⟨l₁, hl₁, hr₁⟩ := exists_leaf_reach hG.1 w₁
  obtain ⟨l₂, hl₂, hr₂⟩ := exists_leaf_reach hG.1 w₂
  have hl : l₁ ≠ l₂ := by
    rintro rfl
    exact children_disjoint hG h₁ h₂ hne.symm hr₁ hr₂
  unfold cladeSize
  refine Finset.one_lt_card.2 ⟨l₁, ?_, l₂, ?_, hl⟩
  · exact Finset.mem_filter.2 ⟨hl₁, Relation.ReflTransGen.head h₁ hr₁⟩
  · exact Finset.mem_filter.2 ⟨hl₂, Relation.ReflTransGen.head h₂ hr₂⟩

open Classical in
-- A root-preserving isomorphism maps leaves to leaves.
private theorem mem_leaves_iff_of_iso {n : ℕ} {T U : RootedTree n}
    {e : Fin T.vertexCount ≃ Fin U.vertexCount}
    (he : ∀ v w, T.graph.Adj v w ↔ U.graph.Adj (e v) (e w)) (v : Fin T.vertexCount) :
    v ∈ T.graph.leaves ↔ e v ∈ U.graph.leaves := by
  rw [Digraph.mem_leaves, Digraph.mem_leaves]
  constructor
  · intro h w' hw'
    apply h (e.symm w')
    rw [he, Equiv.apply_symm_apply]
    exact hw'
  · intro h w hw
    exact h (e w) ((he v w).1 hw)

-- A root-preserving isomorphism maps reachability to reachability.
private theorem reach_iff_of_iso {n : ℕ} {T U : RootedTree n}
    {e : Fin T.vertexCount ≃ Fin U.vertexCount}
    (he : ∀ v w, T.graph.Adj v w ↔ U.graph.Adj (e v) (e w)) (v x : Fin T.vertexCount) :
    Relation.ReflTransGen T.graph.Adj v x ↔ Relation.ReflTransGen U.graph.Adj (e v) (e x) := by
  constructor
  · exact fun h => Relation.ReflTransGen.lift e (fun a b hab => (he a b).1 hab) v x h
  · intro h
    have h' := Relation.ReflTransGen.lift e.symm (fun a b hab => by
      have := (he (e.symm a) (e.symm b)).2
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this
      exact this hab) (e v) (e x) h
    simpa only [Function.onFun, Equiv.symm_apply_apply] using h'

open Classical in
-- A root-preserving isomorphism preserves clade sizes.
private theorem cladeSize_eq_of_iso {n : ℕ} {T U : RootedTree n}
    {e : Fin T.vertexCount ≃ Fin U.vertexCount}
    (he : ∀ v w, T.graph.Adj v w ↔ U.graph.Adj (e v) (e w)) (v : Fin T.vertexCount) :
    cladeSize U (e v) = cladeSize T v := by
  unfold cladeSize
  symm
  refine Finset.card_equiv e fun x => ?_
  rw [Finset.mem_filter, Finset.mem_filter, mem_leaves_iff_of_iso he x, reach_iff_of_iso he v x]

open Classical in
-- A root-preserving isomorphism maps the internal vertices onto the internal vertices.
private theorem internalVertices_eq_map_of_iso {n : ℕ} {T U : RootedTree n}
    {e : Fin T.vertexCount ≃ Fin U.vertexCount}
    (he : ∀ v w, T.graph.Adj v w ↔ U.graph.Adj (e v) (e w)) :
    internalVertices U = (internalVertices T).map e.toEmbedding := by
  ext y
  rw [Finset.mem_map_equiv]
  unfold internalVertices
  rw [Finset.mem_sdiff, Finset.mem_sdiff, mem_leaves_iff_of_iso he (e.symm y),
    Equiv.apply_symm_apply]
  simp

-- The multiset of the clade sizes of the internal vertices.
private def cladeMultiset {n : ℕ} (T : RootedTree n) : Multiset RealGeTwo :=
  (internalVertices T).attach.val.map fun v : {x // x ∈ internalVertices T} =>
    ⟨(cladeSize T v : ℝ), by exact_mod_cast two_le_cladeSize T v.property⟩

-- The real clade sizes of the internal vertices.
private theorem map_val_cladeMultiset {n : ℕ} (T : RootedTree n) :
    (cladeMultiset T).map Subtype.val =
      (internalVertices T).val.map (fun v => (cladeSize T v : ℝ)) := by
  rw [cladeMultiset, Multiset.map_map, Finset.attach_val]
  exact Multiset.attach_map_val' _ (fun v => (cladeSize T v : ℝ))

-- Isomorphic rooted trees have the same clade-size multiset.
private theorem cladeMultiset_eq_of_isomorphic {n : ℕ} {T U : RootedTree n}
    (h : Isomorphic T U) : cladeMultiset T = cladeMultiset U := by
  obtain ⟨e, -, he⟩ := h
  apply Multiset.map_injective Subtype.val_injective
  rw [map_val_cladeMultiset, map_val_cladeMultiset, internalVertices_eq_map_of_iso he,
    Finset.map_val, Multiset.map_map]
  refine Multiset.map_congr rfl fun v _ => ?_
  simp [cladeSize_eq_of_iso he v]

-- The clade size sequence of a tree shape: the clade-size multiset of any of its trees, sorted.
private def cladeSequence {n : ℕ} : TreeShape n → List RealGeTwo :=
  Quot.lift (fun T => (cladeMultiset T).sort)
    (fun _ _ h => by rw [cladeMultiset_eq_of_isomorphic h])

private theorem cladeSequence_treeShape {n : ℕ} (T : RootedTree n) :
    cladeSequence (treeShape T) = (cladeMultiset T).sort := rfl

private theorem cladeSequence_sorted {n : ℕ} (q : TreeShape n) :
    (cladeSequence q).Pairwise (· ≤ ·) := by
  revert q
  change ∀ q : Quot (Isomorphic (n := n)), (cladeSequence q).Pairwise (· ≤ ·)
  refine Quot.ind fun T => ?_
  rw [show Quot.mk _ T = treeShape T from rfl, cladeSequence_treeShape]
  exact Multiset.pairwise_sort _ _

-- The sum of `f` over the clade size sequence is its sum over the internal vertices.
private theorem sum_map_cladeSequence {n : ℕ} (f : RealGeTwo → ℝ) (T : RootedTree n) :
    ((cladeSequence (treeShape T)).map f).sum =
      ∑ v ∈ (internalVertices T).attach,
        f ⟨(cladeSize T v : ℝ), by exact_mod_cast two_le_cladeSize T v.property⟩ := by
  rw [Finset.sum_eq_multiset_sum, cladeSequence_treeShape, ← Multiset.sum_coe,
    ← Multiset.map_coe, Multiset.sort_eq, cladeMultiset, Multiset.map_map]
  rfl

open Classical in
-- A rooted tree with one leaf has no internal vertex, as an internal vertex lies above two
-- leaves.
private theorem internalVertices_eq_empty {n : ℕ} (hn : n = 1) (T : RootedTree n) :
    internalVertices T = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro v hv
  have h2 := two_le_cladeSize T hv
  have hle : cladeSize T v ≤ T.graph.leaves.card := by
    unfold cladeSize
    exact Finset.card_filter_le _ _
  rw [T.leafCount] at hle
  omega

open Classical in
-- A rooted tree with one leaf has one vertex, as all its vertices are leaves.
private theorem vertexCount_eq_one {n : ℕ} (hn : n = 1) (T : RootedTree n) :
    T.vertexCount = 1 := by
  have h := internalVertices_eq_empty hn T
  unfold internalVertices at h
  rw [Finset.sdiff_eq_empty_iff_subset] at h
  have hl : T.graph.leaves = Finset.univ :=
    Finset.eq_univ_of_forall fun v => h (Finset.mem_univ v)
  have hcount := T.leafCount
  rw [hl, Finset.card_univ, Fintype.card_fin] at hcount
  omega

private theorem cladeMultiset_eq_zero {n : ℕ} {T : RootedTree n}
    (h : internalVertices T = ∅) : cladeMultiset T = 0 := by
  rw [← Multiset.card_eq_zero, cladeMultiset, Multiset.card_map, Finset.attach_val,
    Multiset.card_attach, h]
  rfl

end Construction

-- The structure's fields hold the properties of the metaconcept, so its body is not exposed; the
-- leaf count `n ≥ 1` is the definition's domain and is not needed to build it.
set_option linter.unusedVariables false in
/-- For each positive leaf count, the clade size sequence lists all internal-vertex
descendant-leaf counts in ascending order, preserving multiplicities. For arbitrary
`f : RealGeTwo → ℝ`, its first-order metaconcept is a statistic on isomorphism classes,
equal both to the internal-vertex sum and to the sum over this sequence. Its binary version
is `binaryStatistic`. At one leaf the tree has one vertex and both sums are empty and zero.
Finiteness is explicit in the vertex type `Fin vertexCount`. Two-positivity is the separate
property `TwoPositive`; order properties use the subtype order on `RealGeTwo`, and convexity
and concavity are understood on the real interval `[2, ∞)`.

Source: M. Fischer, T. N. Hamann, K. Wicke, "Metaconcepts of rooted tree balance",
Bulletin of Mathematical Biology 87(9) (2025), 134, Section 2.1 (pp. 3–4), clade size sequence
(p. 7), order-one metaconcept with `c = 2` (p. 8), and 2-positive functions (p. 9),
https://doi.org/10.1007/s11538-025-01509-y. -/
@[no_expose] def cladeSizeMetaconcept (n : ℕ) (hn : 1 ≤ n) : CladeSizeMetaconcept n where
  cladeSize_ge_two T v hv := by exact_mod_cast two_le_cladeSize T hv
  sequence := cladeSequence
  sequence_sorted := cladeSequence_sorted
  sequence_multiset T := by rw [cladeSequence_treeShape, Multiset.sort_eq]; rfl
  statistic f q := ((cladeSequence q).map f).sum
  statistic_internal f T := sum_map_cladeSequence f T
  statistic_sequence _ _ := rfl
  singleton hn1 T := by
    have h := internalVertices_eq_empty hn1 T
    have hseq : cladeSequence (treeShape T) = [] := by
      rw [cladeSequence_treeShape, cladeMultiset_eq_zero h, Multiset.sort_zero]
    refine ⟨vertexCount_eq_one hn1 T, h, hseq, fun f => ?_⟩
    rw [hseq]
    rfl

end
end WantedExt.Biology.CladeSizeMetaconceptWanted
