/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GraphTheory.PlanarQueueNumber.TripodForest

/-! # The mod-two edge chain of a graph walk -/

namespace PlanarQueueNumber.Geometry.Faces

open SimpleGraph

/-- **Edge chain modulo two.** The graph consisting of edges traversed an odd number of times by a
walk. -/
@[expose] public def walkChain {V : Type*} {G : SimpleGraph V} : ∀ {a b : V}, G.Walk a b →
    SimpleGraph V
  | _, _, .nil => ⊥
  | a, _, .cons (v := b) _ p => symmDiff (edge a b) (walkChain p)

/-- **Chain of a concatenation.** The edge chain of a concatenation is the symmetric difference of
the two chains. -/
public theorem walkChain_append {V : Type*} {G : SimpleGraph V} {a b c : V}
    (p : G.Walk a b) (q : G.Walk b c) : walkChain (p.append q) = symmDiff (walkChain p)
      (walkChain q) := by
  induction p with
  | nil => simp [walkChain]
  | cons h p ih => simp [walkChain,ih,symmDiff_assoc]

/-- **Chain of a reversed walk.** Traversing a walk in the reverse direction preserves its mod-two
chain. -/
public theorem walkChain_reverse {V : Type*} {G : SimpleGraph V} {a b : V} (p : G.Walk a b) :
    walkChain p.reverse = walkChain p := by
  induction p with
  | nil => rfl
  | cons h p ih => simp [Walk.reverse_cons,walkChain_append,walkChain,ih,edge_comm,symmDiff_comm]

-- Every edge remaining in the parity chain is an edge of the ambient graph.
public theorem walkChain_le {V : Type*} {G : SimpleGraph V} {a b : V} (p : G.Walk a b) : walkChain p
    ≤ G := by
  induction p with
  | nil => exact bot_le
  | cons e p ih =>
    intro x y hxy
    rw [walkChain] at hxy
    rw [symmDiff_def,sup_adj,sdiff_adj,sdiff_adj] at hxy
    rcases hxy with ⟨h,_⟩ | ⟨h,_⟩
    · rcases (edge_adj .. |>.mp h).1 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact e
      · exact e.symm
    · exact ih h

private theorem degreeSum {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) [DecidableRel G.Adj] :
    (Nat.card (G.neighborSet v) : ZMod 2) = ∑ w : V, (if G.Adj v w then (1 : ZMod 2) else 0) := by
  classical
  rw [Finset.sum_boole,Nat.card_eq_fintype_card,card_neighborSet_eq_degree,
    ← card_neighborFinset_eq_degree]
  congr 2
  ext w
  simp

private theorem degreeSum_add {V : Type*} [Finite V] (H K : SimpleGraph V) (v : V) :
    (Nat.card ((symmDiff H K).neighborSet v) : ZMod 2) =
      (Nat.card (H.neighborSet v) : ZMod 2) + (Nat.card (K.neighborSet v) : ZMod 2) := by
  classical
  let finiteV : Fintype V := Fintype.ofFinite V
  simp_rw [degreeSum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro w _
  by_cases ha : H.Adj v w <;> by_cases hb : K.Adj v w <;>
    simp [symmDiff_def,sup_adj,sdiff_adj,ha,hb,show (1:ZMod 2)+1=0 by decide]

private theorem degreeSum_edge {V : Type*} [DecidableEq V] (a b v : V) (hne : a ≠ b) :
    (Nat.card ((edge a b).neighborSet v) : ZMod 2) =
      (if v = a then (1 : ZMod 2) else 0) + (if v = b then 1 else 0) := by
  classical
  rcases eq_or_ne v a with rfl | ha
  · have hN : (edge v b).neighborSet v = {b} := by ext w; simp [mem_neighborSet,edge_adj,hne]; grind
    simp [hN,hne]
  rcases eq_or_ne v b with rfl | hb
  · have hN : (edge a v).neighborSet v = {a} := by ext w; simp [mem_neighborSet,edge_adj,ha]; grind
    simp [hN,ha]
  · have hN : (edge a b).neighborSet v = ∅ := by ext w; simp [mem_neighborSet,edge_adj,ha,hb]
    simp [hN,ha,hb]

private theorem walk_degree {V : Type*} [Finite V] [DecidableEq V] {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) (v : V) : (Nat.card ((walkChain p).neighborSet v) : ZMod 2) =
    (if v = a then (1 : ZMod 2) else 0) + (if v = b then 1 else 0) := by
  let finiteV : Fintype V := Fintype.ofFinite V
  induction p with
  | nil =>
    have h : ((⊥ : SimpleGraph V).neighborSet v) = ∅ := by ext; simp
    rw [walkChain,h,show Nat.card (∅ : Set V) = 0 by simp,Nat.cast_zero]
    split <;> decide
  | cons e p ih =>
    rw [walkChain,degreeSum_add,degreeSum_edge _ _ _ e.ne,ih]
    have cancel (x y z : ZMod 2) : (x+y)+(y+z)=x+z := by revert x y z; decide
    exact cancel _ _ _

/-- **Parity of a closed walk.** The parity chain of every closed walk is even, including the
empty walk and immediate backtracking. -/
public theorem even_walkChain {V : Type*} [Finite V] {G : SimpleGraph V} {a : V} (p : G.Walk a a) :
    EvenDegrees (walkChain p) := by
  classical
  let finiteV : Fintype V := Fintype.ofFinite V
  intro v
  apply ZMod.natCast_eq_zero_iff_even.mp
  rw [walk_degree p v]
  split <;> decide

/-- **Edge multiplicities in a chain.** The parity chain records exactly the unordered pairs
traversed an odd number of times. -/
public theorem walkChain_adj_iff {V : Type*} [DecidableEq V] {G : SimpleGraph V} {a b : V}
    {p : G.Walk a b} {u v : V} : (walkChain p).Adj u v ↔ Odd (p.edges.count s(u,v)) := by
  induction p with
  | nil => simp [walkChain]
  | @cons x y z h p ih =>
    have edge_eq : (edge x y).Adj u v ↔ s(x,y) = s(u,v) := by
      rw [edge_adj,Sym2.eq_iff]
      have hn := h.ne
      grind
    simp only [walkChain,symmDiff_def,sup_adj,sdiff_adj,edge_eq,ih,Walk.edges_cons,List.count_cons,
      beq_iff_eq]
    by_cases he : s(x,y) = s(u,v) <;> simp [he,Nat.odd_add_one]

/-- **Chain of a trail.** For a trail, no edge cancels and its parity chain is its ordinary
spanning edge graph. -/
public theorem walkChain_of_trail {V : Type*} {G : SimpleGraph V} {a b : V} {p : G.Walk a b}
    (ht : p.IsTrail) : walkChain p = p.toSubgraph.spanningCoe := by
  classical
  ext u v
  rw [walkChain_adj_iff,Subgraph.spanningCoe_adj,← Subgraph.mem_edgeSet,p.mem_edges_toSubgraph]
  by_cases hm : s(u,v) ∈ p.edges
  · simp [List.count_eq_one_of_mem ht.edges_nodup hm,hm]
  · simp [List.count_eq_zero.mpr hm,hm]

end PlanarQueueNumber.Geometry.Faces
