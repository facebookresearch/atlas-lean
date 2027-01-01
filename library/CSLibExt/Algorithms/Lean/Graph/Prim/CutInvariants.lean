/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Algorithms.Lean.Graph.Prim.Basic
import all CSLibExt.Algorithms.Lean.Graph.Prim.QueueInvariants
import all CSLibExt.Algorithms.Lean.Graph.Prim.ParentInvariants
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import CSLibExt.Algorithms.Lean.DataStructures.IndexedMinQueue
import CSLibExt.Algorithms.Lean.Graph.DirectedAdjacency
import Cslib.Algorithms.Lean.TimeM
import Mathlib.Data.Sym.Sym2

/-!
# Prim light cuts from the actual parent history

Adapted from CLRS, fourth edition, section 21.2, Prim's algorithm.
Proofs and executable code authored with Codex under Adam Kiezun's authorization.
-/

open Cslib.Algorithms.Lean

namespace Cslib.Algorithms.Lean.Prim

universe u

variable {W : Type u} {n : Nat}

private lemma prim_parent_total_of_connected [LinearOrder W] [Zero W] {n : Nat}
    (graph : DirectedAdjacency (Fin n)) (weight : Sym2 (Fin n) → W)
    (root : Fin n) (G : SimpleGraph (Fin n)) (hG : G.Connected)
    (hadj : ∀ u v : Fin n, v ∈ graph.adjacency u ↔ G.Adj u v) (v : Fin n) (hv : v ≠ root) :
    ∃ p : Fin n, (worker graph weight root).ret.parent[v] = some p := by
  refine (worker_spec graph weight root).2.2.2 (fun seen hr outside ho => ?_) v
    ((prim_extracted_once graph weight root).2 v) hv
  obtain ⟨walk⟩ := hG root outside
  obtain ⟨dart, _, hu, hv⟩ := walk.exists_boundary_dart {v | v ∈ seen} hr ho
  exact ⟨dart.fst, hu, dart.snd, hv, (hadj _ _).mpr dart.adj⟩

private lemma prim_parent_edges [LinearOrder W] [Zero W] {n : Nat}
    (graph : DirectedAdjacency (Fin n)) (weight : Sym2 (Fin n) → W) (root : Fin n) :
    ∀ v p, (worker graph weight root).ret.parent[v] = some p → v ∈ graph.adjacency p :=
  (worker_spec graph weight root).1.edges

private lemma prim_parent_graph_le [LinearOrder W] [Zero W] {n : Nat}
    (graph : DirectedAdjacency (Fin n)) (weight : Sym2 (Fin n) → W)
    (root : Fin n) (G : SimpleGraph (Fin n))
    (hadj : ∀ u v : Fin n, v ∈ graph.adjacency u ↔ G.Adj u v) :
    SimpleGraph.fromRel
      (fun u v : Fin n => (worker graph weight root).ret.parent[v] = some u) ≤ G := by
  intro u v h
  rw [SimpleGraph.fromRel_adj] at h
  rcases h.2 with h | h
  · exact (hadj u v).mp (prim_parent_edges graph weight root v u h)
  · exact ((hadj v u).mp (prim_parent_edges graph weight root u v h)).symm

private lemma prim_parent_safeCuts [LinearOrder W] [Zero W] {n : Nat}
    (graph : DirectedAdjacency (Fin n)) (weight : Sym2 (Fin n) → W) (root : Fin n) :
    parentSafeCuts graph weight (worker graph weight root).ret.parent
      ((worker graph weight root).ret.extracted.map Prod.snd) :=
  (worker_spec graph weight root).1.safe

private lemma parent_history_suffix_closed
    (parents : Vector (Option (Fin n)) n) (seen : List (Fin n))
    (hn : seen.Nodup) (hh : parentHistory parents seen)
    (before after : List (Fin n)) (hsplit : seen = before ++ after) :
    ∀ v ∈ after, ∀ p : Fin n, parents[v] = some p → p ∈ after := by
  intro v hv p hp
  subst hsplit
  obtain ⟨before', after', hsplit, hpmem⟩ := hh v p (List.mem_append_right before hv) hp
  rcases List.append_eq_append_iff.mp hsplit with ⟨c, -, rfl⟩ | ⟨c, rfl, hc⟩
  · exact List.mem_append_right c (List.mem_cons_of_mem v hpmem)
  · cases c with
    | nil => exact (show after = v :: after' by simpa using hc.symm) ▸ List.mem_cons_of_mem v hpmem
    | cons a c =>
      obtain ⟨rfl, -⟩ := List.cons.inj hc
      exact absurd rfl ((List.nodup_append.mp hn).2.2 v (by simp) v hv)

@[no_expose] private def parentGraphOn
    (parents : Vector (Option (Fin n)) n) (ids : List (Fin n)) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel (fun u v : Fin n => v ∈ ids ∧ parents[v] = some u)

private lemma parent_graph_on_respects_suffix
    (parents : Vector (Option (Fin n)) n) (seen : List (Fin n))
    (hn : seen.Nodup) (hh : parentHistory parents seen)
    (before after : List (Fin n)) (hsplit : seen = before ++ after) :
    ∀ u v : Fin n, (parentGraphOn parents after).Adj u v → (u ∈ after ↔ v ∈ after) := by
  intro u v h
  change (SimpleGraph.fromRel (fun a b : Fin n => b ∈ after ∧ parents[b] = some a)).Adj u v at h
  rw [SimpleGraph.fromRel_adj] at h
  rcases h.2 with h | h
  · exact iff_of_true (parent_history_suffix_closed parents seen hn hh before after hsplit
      v h.1 u h.2) h.1
  · exact iff_of_true h.1 (parent_history_suffix_closed parents seen hn hh before after hsplit
      u h.1 v h.2)

private lemma parent_safeCuts_tail [LE W] {n : Nat}
    (graph : DirectedAdjacency (Fin n)) (weight : Sym2 (Fin n) → W)
    (parents : Vector (Option (Fin n)) n) (v : Fin n) (tail : List (Fin n))
    (hn : (v :: tail).Nodup) (hs : parentSafeCuts graph weight parents (v :: tail)) :
    parentSafeCuts graph weight parents tail := by
  intro w p hw hp
  obtain ⟨before, after, hsplit, hpmem, hmin⟩ := hs w p (List.mem_cons_of_mem v hw) hp
  cases before with
  | nil =>
    obtain ⟨rfl, -⟩ := List.cons.inj hsplit
    exact absurd hw (List.nodup_cons.mp hn).1
  | cons a before => exact ⟨before, after, (List.cons.inj hsplit).2, hpmem, hmin⟩

private lemma parent_safeCuts_head [LE W] {n : Nat}
    (graph : DirectedAdjacency (Fin n)) (weight : Sym2 (Fin n) → W)
    (parents : Vector (Option (Fin n)) n) (v p : Fin n) (tail : List (Fin n))
    (hn : (v :: tail).Nodup) (hs : parentSafeCuts graph weight parents (v :: tail))
    (hp : parents[v] = some p) :
    p ∈ tail ∧ ∀ u ∈ tail, ∀ w : Fin n, w ∉ tail → w ∈ graph.adjacency u →
      weight (Sym2.mk p v) ≤ weight (Sym2.mk u w) := by
  obtain ⟨before, after, hsplit, hpmem, hmin⟩ := hs v p (by simp) hp
  cases before with
  | nil =>
    obtain ⟨-, rfl⟩ := List.cons.inj hsplit
    exact ⟨hpmem, hmin⟩
  | cons a before =>
    obtain ⟨rfl, rfl⟩ := List.cons.inj hsplit
    simp at hn

private lemma parent_graph_on_cons_some
    (parents : Vector (Option (Fin n)) n) (v p : Fin n) (tail : List (Fin n))
    (hp : parents[v] = some p) :
    parentGraphOn parents (v :: tail) = parentGraphOn parents tail ⊔ SimpleGraph.edge p v := by
  ext u w
  simp only [parentGraphOn, SimpleGraph.fromRel_adj, SimpleGraph.sup_adj,
    SimpleGraph.edge_adj, List.mem_cons]
  grind

private lemma parent_graph_on_cons_none
    (parents : Vector (Option (Fin n)) n) (v : Fin n) (tail : List (Fin n))
    (hp : parents[v] = none) :
    parentGraphOn parents (v :: tail) = parentGraphOn parents tail := by
  ext u w
  simp only [parentGraphOn, SimpleGraph.fromRel_adj, List.mem_cons]
  grind

end Cslib.Algorithms.Lean.Prim
