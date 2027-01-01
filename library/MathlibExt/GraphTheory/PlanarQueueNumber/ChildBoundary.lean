/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GraphTheory.PlanarQueueNumber.ContactSplit

/-! # Nondegenerate child boundaries in a first-contact split -/

namespace PlanarQueueNumber.Geometry.Faces

open SimpleGraph Set

private theorem chain_support {V : Type*} {G : SimpleGraph V} {a b : V} (p : G.Walk a b)
    (hn : ¬p.Nil) {x : V} (hx : x ∈ p.support) : x ∈ p.toSubgraph.spanningCoe.support := by
  obtain ⟨e,he,hx⟩ := (Walk.mem_support_iff_exists_mem_edges_of_not_nil hn).mp hx
  induction e using Sym2.ind with
  | _ u v =>
    have ha : p.toSubgraph.spanningCoe.Adj u v := Subgraph.mem_edgeSet.mp
      (p.mem_edges_toSubgraph.mpr he)
    rcases Sym2.mem_iff.mp hx with rfl | rfl
    · exact ha.mem_support_left
    · exact ha.mem_support_right

private theorem arc_support {V : Type*} {G : SimpleGraph V} {s : Fin 3 → V}
    (P : ∀ i : Fin 3, G.Walk (s i) (s (i+1))) (i : Fin 3) {x : V} (hx : x ∈ (P i).support) :
    x ∈ (parentWalk P).support := by
  simp only [parentWalk,Walk.mem_support_append_iff]; fin_cases i <;> tauto

private theorem arc_path {V : Type*} {G : SimpleGraph V} {s : Fin 3 → V}
    (P : ∀ i : Fin 3, G.Walk (s i) (s (i+1))) (hs : Function.Injective s)
    (hc : (parentWalk P).IsCycle) (i : Fin 3) : (P i).IsPath := by
  have ne : ∀ i : Fin 3, s i ≠ s (i+1) := by intro j; apply hs.ne; fin_cases j <;> decide
  have right := hc.isPath_of_append_right ((P 0).not_nil_of_ne (ne 0))
  change ((P 1).append (P 2)).IsPath at right
  fin_cases i
  · exact hc.isPath_of_append_left (Walk.not_nil_of_ne (hs.ne (by decide : (1 : Fin 3) ≠ 0)))
  · exact right.of_append_left
  · exact right.of_append_right

private theorem prefix_off {V : Type*} {G : SimpleGraph V} {D : Set V} {a b : V} (p : G.Walk a b)
    (ha : Along (fun u _ => u ∉ D) p) {x : V} (hx : x ∈ p.support.dropLast) : x ∉ D := by
  induction p with
  | nil => simp at hx
  | cons e p ih =>
    rw [Walk.support_cons,List.dropLast_cons_of_ne_nil p.support_ne_nil] at hx
    exact (List.mem_cons.mp hx).elim (fun e => e ▸ ha.1) (ih ha.2)

private theorem path_closed_or_zero {V : Type*} {G : SimpleGraph V} {a b : V} (p : G.Walk a b)
    (h : G.Adj b a) (hp : p.IsPath) : (p.concat h).IsCycle ∨ walkChain (p.concat h) = ⊥ := by
  by_cases hl : 2 ≤ p.length
  · left
    apply Walk.isCycle_iff_isPath_dropLast_and_le_length.mpr
    constructor
    · rwa [Walk.dropLast_concat, Walk.isPath_copy]
    · rw [Walk.length_concat]; omega
  · right
    cases p with
    | nil => exact (h.ne rfl).elim
    | cons e p =>
      have zero : p.length = 0 := by simp only [Walk.length_cons] at hl; omega
      cases p with
      | nil => simp [Walk.concat_eq_append,walkChain,edge_comm]
      | cons _ _ => simp at zero

-- After removing the closing triangle edge, a child of disjoint first-contact legs is a path.
public theorem contact_child_open_path {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {f : V → ℝ × ℝ}
    {r : V} (T : BFSParents G r) {s t : Fin 3 → V} (hs : Function.Injective s)
    (P : ∀ i : Fin 3, G.Walk (s i) (s (i+1))) (Q : ∀ i, G.Walk (t i) (s i))
    (h : ∀ i : Fin 3, G.Adj (t i) (t (i+1))) (hp : (parentWalk P).IsCycle)
    {A : Set (Option (Cell G f))} (hcut : edgeCut A = (parentWalk P).toSubgraph.spanningCoe)
    (hup : ∀ i, T.Up (Q i)) (off : ∀ i, Along (fun u _ => u ∉ (edgeCut A).support) (Q i))
    (label : V → Fin 3) (paint : ∀ i v, v ∈ (Q i).support → label v = i) (i : Fin 3) :
    (childWalk P Q h i).dropLast.IsPath := by
  let j := i+1
  let U := (Q i).append ((P i).append (Q j).reverse)
  have heq : childWalk P Q h i = U.concat (h i).symm := by simp [childWalk,U,j,Walk.append_concat]
  rw [heq,Walk.dropLast_concat,Walk.isPath_copy]
  have neq : i ≠ j := by fin_cases i <;> decide
  have on (x : V) (hx : x ∈ (P i).support) : x ∈ (edgeCut A).support :=
    hcut ▸ chain_support _ hp.not_nil (arc_support P i hx)
  have sup : U.support = (Q i).support.dropLast ++ ((P i).support ++
    (Q j).support.dropLast.reverse) := by
    rw [show U = _ from rfl,Walk.support_append_eq_support_dropLast_append,Walk.support_append,
      Walk.support_reverse,List.tail_reverse]
  rw [Walk.isPath_def,sup,List.nodup_append,List.nodup_append]
  have nd (l : Fin 3) := (T.up_isPath (hup l)).support_nodup.sublist (Q l).support.dropLast_sublist
  refine ⟨nd i,⟨(arc_path P hs hp i).support_nodup,List.nodup_reverse.mpr (nd j),?_⟩,?_⟩
  · rintro x hx y hy rfl
    exact prefix_off _ (off j) (List.mem_reverse.mp hy) (on x hx)
  · rintro x hx y hy rfl
    rcases List.mem_append.mp hy with hy | hy
    · exact prefix_off _ (off i) hx (on x hy)
    · exact neq ((paint i x ((Q i).support.dropLast_subset hx)).symm.trans
        (paint j x ((Q j).support.dropLast_subset (List.mem_reverse.mp hy))))

/-- **Simple or degenerate child boundaries.** First-contact legs with distinct terminal colors
produce simple child cycles, except for a backtracking edge, whose chain is zero. The open part of
each leg has no vertex on the parent. -/
public theorem contact_child_cycle_or_zero {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {f : V → ℝ × ℝ}
    {r : V} (T : BFSParents G r) {s t : Fin 3 → V} (hs : Function.Injective s)
    (P : ∀ i : Fin 3, G.Walk (s i) (s (i+1))) (Q : ∀ i, G.Walk (t i) (s i))
    (h : ∀ i : Fin 3, G.Adj (t i) (t (i+1))) (hp : (parentWalk P).IsCycle)
    {A : Set (Option (Cell G f))} (hcut : edgeCut A = (parentWalk P).toSubgraph.spanningCoe)
    (hup : ∀ i, T.Up (Q i)) (off : ∀ i, Along (fun u _ => u ∉ (edgeCut A).support) (Q i))
    (label : V → Fin 3) (paint : ∀ i v, v ∈ (Q i).support → label v = i) (i : Fin 3) :
    (childWalk P Q h i).IsCycle ∨ walkChain (childWalk P Q h i) = ⊥ := by
  have hpath := contact_child_open_path T hs P Q h hp hcut hup off label paint i
  let U := (Q i).append ((P i).append (Q (i+1)).reverse)
  have heq : childWalk P Q h i = U.concat (h i).symm := by simp [childWalk,U,Walk.append_concat]
  rw [heq,Walk.dropLast_concat,Walk.isPath_copy] at hpath
  rw [heq]; exact path_closed_or_zero _ _ hpath

end PlanarQueueNumber.Geometry.Faces
