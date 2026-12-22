/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# The Helly property of subtrees

A finite family of pairwise intersecting connected induced subgraphs of a tree
has a common vertex. When adding a set to the family, move the previous common
vertex to a closest vertex of the added set.

The result is promoted from the private theorem `finite_tree_helly` in an earlier
FormalizedPapers formalization of Chudnovsky, E S, and Lokshtanov,
*(Treewidth, Clique)-Boundedness and Poly-logarithmic Tree-Independence*
(arXiv:2510.15074v1).
-/

namespace SimpleGraph

universe u

/-- Every path between vertices of a connected induced subgraph of a forest stays in it. -/
public theorem mem_of_path_of_connected_induce {V : Type u} {T : SimpleGraph V}
    (hT : T.IsAcyclic) {S : Set V} (hS : (T.induce S).Connected)
    {a b x : V} (ha : a ∈ S) (hb : b ∈ S)
    {p : T.Walk a b} (hp : p.IsPath) (hx : x ∈ p.support) : x ∈ S := by
  obtain ⟨q, hq⟩ := hS.exists_isPath ⟨a, ha⟩ ⟨b, hb⟩
  let f : T.induce S →g T := (Embedding.induce S).toHom
  have hSame : q.map f = p := congrArg Subtype.val
    ((hT.subsingleton_path a b).elim ⟨q.map f, hq.map Subtype.val_injective⟩ ⟨p, hp⟩)
  have hSupport : p.support = q.support.map f :=
    (congrArg (fun w : T.Walk a b ↦ w.support) hSame).symm.trans (Walk.support_map f q)
  obtain ⟨z, _, rfl⟩ := List.mem_map.mp (hSupport ▸ hx)
  exact z.property

/-- A vertex of a subtree nearest the root lies on the root path to every vertex of the subtree. -/
public theorem exists_isPath_mem_support_of_dist_min {V : Type u} {T : SimpleGraph V}
    (hT : T.IsTree) {S : Set V} (hS : (T.induce S).Connected) {r m t : V}
    (hm : m ∈ S) (ht : t ∈ S) (hMin : ∀ v ∈ S, T.dist r m ≤ T.dist r v) :
    ∃ p : T.Walk r t, p.IsPath ∧ m ∈ p.support := by
  classical
  obtain ⟨p, hpLen⟩ := hT.connected.exists_walk_length_eq_dist r m
  have hp := p.isPath_of_length_eq_dist hpLen
  obtain ⟨q, hq⟩ := hT.connected.exists_isPath m t
  refine ⟨p.append q, (Walk.isPath_append p q).mpr ⟨hp, hq.tail, ?_⟩, by simp⟩
  intro z hzp hzq
  -- An overlap past m would give a closer vertex of S.
  have hzS := mem_of_path_of_connected_induce hT.isAcyclic hS hm ht hq (List.mem_of_mem_tail hzq)
  have hzNe : z ≠ m := by
    rintro rfl
    have hNodup := hq.support_nodup
    have hCons := List.cons_head_tail (l := q.support) (by simp)
    rw [q.head_support] at hCons
    rw [← hCons] at hNodup
    exact (List.nodup_cons.mp hNodup).1 hzq
  have hSplit := congrArg Walk.length (p.take_spec hzp)
  rw [Walk.length_append] at hSplit
  have hPos : 0 < (p.dropUntil z hzp).length :=
    Walk.not_nil_iff_lt_length.mp (Walk.not_nil_of_ne hzNe)
  have hDist := T.dist_le (p.takeUntil z hzp)
  have hNear := hMin z hzS
  omega

/-- **Subtree Helly property.** A finite family of pairwise intersecting vertex sets
that induce connected subgraphs of a tree has a common vertex. -/
public theorem IsTree.exists_forall_mem_of_pairwise_inter_nonempty
    {V : Type u} {T : SimpleGraph V} (hT : T.IsTree) (F : Finset (Set V))
    (hConn : ∀ S ∈ F, (T.induce S).Connected)
    (hPair : ∀ S ∈ F, ∀ R ∈ F, (S ∩ R).Nonempty) :
    ∃ t : V, ∀ S ∈ F, t ∈ S := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    obtain ⟨r⟩ := hT.connected.nonempty
    exact ⟨r, by simp⟩
  | @insert S F _ ih =>
    have hConnF : ∀ R ∈ F, (T.induce R).Connected :=
      fun R hR ↦ hConn R (Finset.mem_insert_of_mem hR)
    obtain ⟨r, hr⟩ := ih hConnF fun R hR U hU ↦
      hPair R (Finset.mem_insert_of_mem hR) U (Finset.mem_insert_of_mem hU)
    have hS := hConn S (Finset.mem_insert_self S F)
    obtain ⟨⟨s, hs⟩⟩ := hS.nonempty
    have hExists : ∃ d : ℕ, ∃ v ∈ S, T.dist r v = d := ⟨_, s, hs, rfl⟩
    obtain ⟨m, hm, hmDist⟩ := Nat.find_spec hExists
    have hMin (v : V) (hv : v ∈ S) : T.dist r m ≤ T.dist r v :=
      hmDist.trans_le (Nat.find_min' hExists ⟨v, hv, rfl⟩)
    refine ⟨m, ?_⟩
    intro R hR
    rcases Finset.mem_insert.mp hR with rfl | hR
    · exact hm
    · obtain ⟨t, htS, htR⟩ := hPair S (Finset.mem_insert_self S F) R (Finset.mem_insert_of_mem hR)
      obtain ⟨p, hp, hmp⟩ := exists_isPath_mem_support_of_dist_min hT hS hm htS hMin
      exact mem_of_path_of_connected_induce hT.isAcyclic (hConnF R hR) (hr R hR) htR hp hmp

end SimpleGraph
