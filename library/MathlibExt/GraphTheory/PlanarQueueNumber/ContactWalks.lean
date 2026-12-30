/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GraphTheory.PlanarQueueNumber.CyclicWord

/-! # The three walks between marked vertices of cyclic boundary arcs -/

namespace PlanarQueueNumber

open SimpleGraph List Geometry.Faces

private theorem build_path {V : Type*} {G : SimpleGraph V} (a b : V) (mid : List V)
    (h : (a::(mid++[b])).IsChain G.Adj) : ∃ p : G.Walk a b, p.support = a::(mid++[b]) := by
  induction mid generalizing a with
  | nil => exact ⟨h.rel.toWalk,rfl⟩
  | cons z mid ih =>
    obtain ⟨p,hp⟩ := ih z h.of_cons
    exact ⟨.cons h.rel p,by simp [hp]⟩

private theorem dropLast_join {V : Type*} {G : SimpleGraph V} {a b c : V} (p : G.Walk a b)
    (q : G.Walk b c) :
    (p.append q).support.dropLast = p.support.dropLast ++ q.support.dropLast := by
  rw [Walk.support_append_eq_support_dropLast_append,List.dropLast_append_of_ne_nil
    q.support_ne_nil]

/-- **Boundary walks between successive contacts.** Reading three marked arcs gives directed graph
walks linking successive contacts. Their concatenation represents precisely the parent edge graph.
Each walk's support is a suffix of its starting arc followed by a prefix of its ending arc, both
contacts included. -/
public theorem contact_walks {V : Type*} {G K : SimpleGraph V} (R : Fin 3 → List V)
    (rep : Represents K (R 0 ++ R 1 ++ R 2)) (inc : K ≤ G) (s : Fin 3 → V) (mem : ∀ i, s i ∈ R i) :
    ∃ P : ∀ i : Fin 3, G.Walk (s i) (s (i+1)), (parentWalk P).IsCycle ∧
      K = (parentWalk P).toSubgraph.spanningCoe ∧ ∀ i, ∃ x y, (P i).support = (R i).drop x ++ (R
        (i+1)).take y := by
  choose pre post eq using fun i => List.append_of_mem (mem i)
  let mid (i : Fin 3) := post i ++ pre (i+1)
  let W i := s i :: mid i
  have perm : Represents K (W 0 ++ W 1 ++ W 2) := by
    have rot := (represents_swap (K := K) (u := pre 0)
      (v := s 0 :: (post 0 ++ pre 1 ++ s 1 :: (post 1 ++ pre 2 ++ s 2 :: post 2)))).mp
    apply (show (s 0 :: (post 0 ++ pre 1 ++ s 1 :: (post 1 ++ pre 2 ++ s 2 :: post 2))) ++ pre 0 =
        W 0 ++ W 1 ++ W 2 by simp [W,mid,List.append_assoc,Fin.isValue]) ▸ rot
    simpa only [eq 0,eq 1,eq 2,List.append_assoc,List.cons_append] using rep
  have adj := (rim_three (A := W) (fun _ => by simp [W])).mp ((perm.2.2 G).mpr inc)
  have chain (i : Fin 3) : ((W i)++[s (i+1)]).IsChain G.Adj := by
    apply (adj.1 i).append (.singleton _)
    simpa [List.getLast?_eq_some_getLast (show W i ≠ [] by simp [W]),W] using adj.2 i
  choose P hP using fun i => build_path (G := G) (s i) (s (i+1)) (mid i) (chain i)
  have word (i) : (P i).support.dropLast = W i := by
    rw [hP]
    change ((W i) ++ [s (i+1)]).dropLast = W i
    rw [List.dropLast_append_cons]
    simp
  have full : (parentWalk P).support.dropLast = W 0 ++ W 1 ++ W 2 := by
    simp [parentWalk,dropLast_join,word]
  have len : 3 ≤ (parentWalk P).length := by have h := full ▸ perm.2.1; simpa using h
  have hn : ¬ (parentWalk P).Nil := by rw [← Walk.length_eq_zero_iff]; omega
  have cyc : (parentWalk P).IsCycle := Walk.isCycle_iff_isPath_dropLast_and_le_length.mpr
    ⟨Walk.isPath_def _ |>.mpr (by rw [Walk.support_dropLast hn,full]; exact perm.1),len⟩
  have r2 := represents_walk (parentWalk P) cyc
  rw [full] at r2
  refine ⟨P,cyc,le_antisymm ((perm.2.2 _).mp ((r2.2.2 _).mpr le_rfl))
    ((r2.2.2 _).mp ((perm.2.2 _).mpr le_rfl)),fun i => ?_⟩
  refine ⟨(pre i).length,(pre (i+1)).length+1,?_⟩
  rw [hP i,eq i,eq (i+1)]
  simp [mid,List.take_append,List.append_assoc]

end PlanarQueueNumber
