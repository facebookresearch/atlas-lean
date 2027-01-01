/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GraphTheory.PlanarQueueNumber.WalkChain

/-! # Edge chains of a boundary cycle divided by three legs and a triangle -/

namespace PlanarQueueNumber.Geometry.Faces

open SimpleGraph

/-- **Parent boundary walk.** The parent walk assembled from three consecutive boundary arcs. -/
@[expose] public def parentWalk {V : Type*} {G : SimpleGraph V} {s : Fin 3 → V}
    (P : ∀ i : Fin 3, G.Walk (s i) (s (i+1))) : G.Walk (s 0) (s 0) :=
  (P 0).append ((P 1).append (P 2))

/-- **Child boundary walk.** A closed child walk follows one leg to the boundary, one boundary
arc, the next leg in reverse, and finally the side of the central triangle back to its starting
point. -/
@[expose] public def childWalk {V : Type*} {G : SimpleGraph V} {s t : Fin 3 → V}
    (P : ∀ i : Fin 3, G.Walk (s i) (s (i+1))) (Q : ∀ i, G.Walk (t i) (s i))
    (h : ∀ i : Fin 3, G.Adj (t i) (t (i+1))) (i : Fin 3) : G.Walk (t i) (t i) :=
  (Q i).append ((P i).append ((Q (i+1)).reverse.concat (h i).symm))

-- The edge chain of each child is the mod-two sum of its arc, two legs and triangle side.
public theorem child_chain {V : Type*} {G : SimpleGraph V} {s t : Fin 3 → V}
    (P : ∀ i : Fin 3, G.Walk (s i) (s (i+1))) (Q : ∀ i, G.Walk (t i) (s i))
    (h : ∀ i : Fin 3, G.Adj (t i) (t (i+1))) (i : Fin 3) :
    walkChain (childWalk P Q h i) = symmDiff (walkChain (Q i)) (symmDiff (walkChain (P i))
      (symmDiff (walkChain (Q (i+1))) (edge (t i) (t (i+1))))) := by
  simp [childWalk, Walk.concat_eq_append, walkChain_append, walkChain_reverse, walkChain, edge_comm]

private theorem cancel_perimeters {L : Type*} [GeneralizedBooleanAlgebra L]
    (p q r a b c x y z : L) : let d := @symmDiff L _ _
    d p (d q r) = d (d x (d y z)) (d (d a (d p (d b x))) (d (d b (d q (d c y))) (d c (d r
      (d a z))))) := by
  dsimp only
  symm
  calc
    _ = symmDiff (symmDiff p (symmDiff q r)) (symmDiff (symmDiff a a) (symmDiff (symmDiff b b)
          (symmDiff (symmDiff c c) (symmDiff (symmDiff x x) (symmDiff (symmDiff y y)
            (symmDiff z z)))))) := by
            ac_rfl
    _ = _ := by simp

/-- **Tripod boundary identity.** The parent chain equals the sum of the central triangle's
perimeter and all three child chains; repeated legs cancel even when a child consists of a single
edge traversed twice. -/
public theorem tripod_chain_sum {V : Type*} {G : SimpleGraph V} {s t : Fin 3 → V}
    (P : ∀ i : Fin 3, G.Walk (s i) (s (i+1))) (Q : ∀ i, G.Walk (t i) (s i))
    (h : ∀ i : Fin 3, G.Adj (t i) (t (i+1))) :
    walkChain (parentWalk P) =
      symmDiff (symmDiff (edge (t 0) (t 1)) (symmDiff (edge (t 1) (t 2)) (edge (t 2) (t 0))))
        (symmDiff (walkChain (childWalk P Q h 0))
          (symmDiff (walkChain (childWalk P Q h 1)) (walkChain (childWalk P Q h 2)))) := by
  simp only [parentWalk,walkChain_append,child_chain,show (0:Fin 3)+1=1 by decide,
    show (1:Fin 3)+1=2 by decide,show (2:Fin 3)+1=0 by decide]
  exact cancel_perimeters ..

-- The cut of a singleton face is the mod-two sum of its three perimeter edges.
public theorem triangular_cut {V : Type*} [DecidableEq V] {G : SimpleGraph V} {f : V → ℝ × ℝ}
    (hs : Separated G f) (hgp : GeneralPosition f) {a b c : V} (ht : EmptyTri f G a b c) :
    edgeCut {some (cellOf ht)} = symmDiff (edge a b) (symmDiff (edge b c) (edge c a)) := by
  classical
  ext u v
  rw [edgeCut_singleton_adj hs hgp]
  have distinct := ht.distinct
  simp only [cellOf,Finset.mem_insert,Finset.mem_singleton,symmDiff_def,sup_adj,sdiff_adj,edge_adj]
  grind

-- The arcs of a simple parent walk have disjoint edge sets, all contained in the parent.
public theorem arc_chain_partition {V : Type*} {G : SimpleGraph V} {s : Fin 3 → V}
    (P : ∀ i : Fin 3, G.Walk (s i) (s (i+1))) (hp : (parentWalk P).IsCycle) :
    (∀ i, walkChain (P i) ≤ walkChain (parentWalk P)) ∧
      ∀ i j : Fin 3, i ≠ j → ∀ u v, (walkChain (P i)).Adj u v → ¬ (walkChain (P j)).Adj u v := by
  classical
  have hnd := hp.edges_nodup
  simp only [parentWalk,Walk.edges_append,List.nodup_append,List.mem_append] at hnd
  have hparent (u v : V) : (walkChain (parentWalk P)).Adj u v ↔
      s(u,v) ∈ (P 0).edges ∨ s(u,v) ∈ (P 1).edges ∨ s(u,v) ∈ (P 2).edges := by
    rw [walkChain_of_trail hp.isTrail,Subgraph.spanningCoe_adj,← Subgraph.mem_edgeSet,
      Walk.mem_edges_toSubgraph]
    simp [parentWalk]
  have edge_mem (i : Fin 3) {u v : V} (hadj : (walkChain (P i)).Adj u v) : s(u,v) ∈ (P i).edges :=
    by
    have ho := walkChain_adj_iff.mp hadj
    apply List.count_pos_iff.mp
    have hh := Nat.odd_iff.mp ho
    omega
  constructor
  · intro i u v h
    rw [hparent]
    have hi := edge_mem i h
    fin_cases i <;> tauto
  · intro i j hij u v hi hj
    have ha := edge_mem i hi
    have hb := edge_mem j hj
    fin_cases i <;> fin_cases j <;> simp at hij <;> grind

end PlanarQueueNumber.Geometry.Faces
