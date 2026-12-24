/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.RuralPostmanMemNP
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.NPComplete.HamiltonianPathUndirectedHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.FlatMapRange
import CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
import MathlibExt.Computability.TuringMachine.Composition

/-!
# SAT reduces to RURAL POSTMAN

This module proves `satDec_polyManyOneRed_ruralPostman`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.RuralPostman

section Helpers

open SimpleGraph (Walk)
open Cslib.Complexity.Karp (edgeGraph)
open MetaMathlibExt.BitstringEncoding
open scoped Sym2

private abbrev Edges := List (ℕ × ℕ)

-- The hub has label `n`. Each vertex through `n` has a required zero-cost leaf edge.
private def leaves (n : ℕ) : Edges :=
  (List.range (n + 1)).map fun i => (i, n + 1 + i)

private def spokes (n : ℕ) : Edges :=
  (List.range n).map fun i => (i, n)

private def weighted (w : ℕ) (es : Edges) : List (ℕ × ℕ × ℕ) :=
  es.map fun e => (e.1, e.2, w)

private abbrev instanceOf (n : ℕ) (es : Edges) : RuralPostmanInstance :=
  (2 * (n + 1), weighted 0 (leaves n) ++ weighted 1 (spokes n ++ es),
    leaves n, n + 1)

private theorem mem_leaves {n u v : ℕ} :
    (u, v) ∈ leaves n ↔ u ≤ n ∧ v = n + 1 + u := by
  simp only [leaves, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨i, hi, rfl, rfl⟩
    exact ⟨by omega, rfl⟩
  · rintro ⟨hu, rfl⟩
    exact ⟨u, by omega, rfl, rfl⟩

private theorem mem_spokes {n u v : ℕ} :
    (u, v) ∈ spokes n ↔ u < n ∧ v = n := by
  simp [spokes, Prod.mk.injEq, eq_comm]

private theorem ends_instance (n : ℕ) (es : Edges) :
    ((instanceOf n es).2.1.map fun e => (e.1, e.2.1)) =
      leaves n ++ (spokes n ++ es) := by
  simp [weighted, List.map_map, Function.comp_def]

private theorem wellFormed_instance {n : ℕ} {es : Edges}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    WellFormed (instanceOf n es) ↔
      es.Nodup ∧ ∀ e ∈ es, e.1 ≠ e.2 ∧ (e.2, e.1) ∉ es := by
  have listed {u v : ℕ} (h : (u, v) ∈ leaves n ++ (spokes n ++ es)) :
      (u ≤ n ∧ v = n + 1 + u) ∨ (u < n ∧ v = n) ∨ (u < n ∧ v < n) := by
    simp only [List.mem_append, mem_leaves, mem_spokes] at h
    exact h.imp_right (Or.imp_right (hb _))
  have bound {u v : ℕ} (h : (u, v) ∈ leaves n ++ (spokes n ++ es)) :
      u < 2 * (n + 1) ∧ v < 2 * (n + 1) := by
    rcases listed h with h' | h' | h' <;> omega
  have excluded {u v : ℕ} (h : (u, v) ∈ leaves n ++ (spokes n ++ es))
      (hne : u ≠ v) (hr : (v, u) ∉ es) : (v, u) ∉ leaves n ++ (spokes n ++ es) := by
    intro hm
    have h₁ := listed h
    simp only [List.mem_append, mem_leaves, mem_spokes, hr, or_false] at hm
    rcases h₁ with h₁ | h₁ | h₁ <;> rcases hm with hm | hm <;> omega
  unfold WellFormed
  rw [ends_instance]
  constructor
  · rintro ⟨⟨hd, hh⟩, _⟩
    refine ⟨((List.nodup_append.mp (List.nodup_append.mp hd).2.1).2.1), ?_⟩
    rintro ⟨u, v⟩ he
    have hw : (u, v, 1) ∈ (instanceOf n es).2.1 := by
      apply List.mem_append_right
      exact List.mem_map_of_mem (f := fun e : ℕ × ℕ => (e.1, e.2, 1))
        (List.mem_append_right _ he)
    have h := hh (u, v, 1) hw
    exact ⟨h.2.2.1, fun hr => h.2.2.2 (by simp [hr])⟩
  · rintro ⟨hd, hs⟩
    have hsp : (spokes n).Nodup :=
      List.nodup_range.map (fun _ _ h => congrArg Prod.fst h)
    have hl : (leaves n).Nodup :=
      List.nodup_range.map (fun _ _ h => congrArg Prod.fst h)
    refine ⟨⟨List.nodup_append.mpr ⟨hl, List.nodup_append.mpr ⟨hsp, hd, ?_⟩, ?_⟩,
      ?_⟩, ?_, Nat.zero_lt_succ _⟩
    · rintro ⟨u, v⟩ h₁ _ h₂ rfl
      have h := mem_spokes.mp h₁
      have h' := hb _ h₂
      omega
    · rintro ⟨u, v⟩ h₁ _ h₂ rfl
      have h := mem_leaves.mp h₁
      rcases List.mem_append.mp h₂ with h₂ | h₂
      · have h' := mem_spokes.mp h₂
        omega
      · have h' := hb _ h₂
        omega
    · intro e he
      have hm : (e.1, e.2.1) ∈ leaves n ++ (spokes n ++ es) := by
        rw [← ends_instance]
        exact List.mem_map_of_mem he
      have hne : e.1 ≠ e.2.1 := by
        rcases List.mem_append.mp hm with h | h
        · have := mem_leaves.mp h
          omega
        · rcases List.mem_append.mp h with h | h
          · have := mem_spokes.mp h
            omega
          · exact (hs _ h).1
      have hr : (e.2.1, e.1) ∉ es := by
        intro h
        have hh := hb _ h
        rcases List.mem_append.mp hm with h' | h'
        · have := mem_leaves.mp h'
          omega
        · rcases List.mem_append.mp h' with h' | h'
          · have := mem_spokes.mp h'
            omega
          · exact (hs _ h').2 h
      exact ⟨(bound hm).1, (bound hm).2, hne, excluded hm hne hr⟩
    · intro r hr
      exact .inl (List.mem_append_left _ hr)

private abbrev V (n : ℕ) := Fin (2 * (n + 1))

private def vertex (n i : ℕ) (hi : i ≤ n) : V n := ⟨i, by omega⟩

private def hub (n : ℕ) : V n := vertex n n le_rfl

private def leaf (n i : ℕ) (hi : i ≤ n) : V n := ⟨n + 1 + i, by omega⟩

private def collapse (n : ℕ) (v : V n) : V n :=
  ⟨if v.val ≤ n then v.val else v.val - (n + 1), by
    have := v.isLt
    split <;> omega⟩

private theorem collapse_vertex {n i : ℕ} (hi : i ≤ n) :
    collapse n (vertex n i hi) = vertex n i hi := by
  apply Fin.ext
  simp [collapse, vertex, hi]

private theorem collapse_leaf {n i : ℕ} (hi : i ≤ n) :
    collapse n (leaf n i hi) = vertex n i hi := by
  apply Fin.ext
  simp [collapse, leaf, vertex, show ¬ n + 1 + i ≤ n by omega]

private def core (n : ℕ) (es : Edges) : SimpleGraph (V n) :=
  edgeGraph (2 * (n + 1)) (spokes n ++ es)

private theorem adj_core_iff {n : ℕ} {es : Edges} {u v : V n} :
    (core n es).Adj u v ↔
      u ≠ v ∧ ((u.val, v.val) ∈ spokes n ++ es ∨ (v.val, u.val) ∈ spokes n ++ es) :=
  SimpleGraph.fromRel_adj _ _ _

private theorem adj_instance_iff {n : ℕ} {es : Edges} {u v : V n} :
    (Graph (instanceOf n es)).Adj u v ↔
      u ≠ v ∧ ((u.val, v.val) ∈ leaves n ++ (spokes n ++ es) ∨
        (v.val, u.val) ∈ leaves n ++ (spokes n ++ es)) := by
  unfold Graph edgeGraph
  rw [ends_instance]
  exact SimpleGraph.fromRel_adj _ _ _

private theorem core_bounds {n : ℕ} {es : Edges} (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n)
    {u v : V n} (h : (core n es).Adj u v) : u.val ≤ n ∧ v.val ≤ n := by
  rcases (adj_core_iff.mp h).2 with h' | h'
  · rcases List.mem_append.mp h' with h' | h'
    · have := mem_spokes.mp h'
      omega
    · have := hb _ h'
      omega
  · rcases List.mem_append.mp h' with h' | h'
    · have := mem_spokes.mp h'
      omega
    · have := hb _ h'
      omega

private theorem extend_adj {n : ℕ} {es : Edges} {u v : V n}
    (h : (core n es).Adj u v) : (Graph (instanceOf n es)).Adj u v := by
  obtain ⟨hne, h | h⟩ := adj_core_iff.mp h
  · exact adj_instance_iff.mpr ⟨hne, .inl (List.mem_append_right _ h)⟩
  · exact adj_instance_iff.mpr ⟨hne, .inr (List.mem_append_right _ h)⟩

private theorem leaf_adj {n : ℕ} {es : Edges} (i : ℕ) (hi : i ≤ n) :
    (Graph (instanceOf n es)).Adj (vertex n i hi) (leaf n i hi) :=
  adj_instance_iff.mpr ⟨fun h => by
    have he := congrArg Fin.val h
    change i = n + 1 + i at he
    omega,
    .inl (List.mem_append_left _ (mem_leaves.mpr ⟨hi, rfl⟩))⟩

private theorem length_of_listed {n : ℕ} {es : Edges} {u v : V n} {e : ℕ × ℕ × ℕ}
    (hw : WellFormed (instanceOf n es)) (he : e ∈ (instanceOf n es).2.1)
    (heq : s(u.val, v.val) = s(e.1, e.2.1)) :
    edgeLength (instanceOf n es) s(u, v) = e.2.2 := by
  let p : (ℕ × ℕ × ℕ) → Bool := fun a => decide (s(u.val, v.val) = s(a.1, a.2.1))
  have hp : ((instanceOf n es).2.1.find? p).isSome :=
    List.find?_isSome.mpr ⟨e, he, decide_eq_true heq⟩
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hp
  have ham := List.mem_of_find?_eq_some ha
  have hap : s(u.val, v.val) = s(a.1, a.2.1) := by
    have hp := List.find?_some ha
    exact of_decide_eq_true hp
  have hae : a = e := by
    rcases Sym2.eq_iff.mp (hap.symm.trans heq) with h | h
    · exact List.inj_on_of_nodup_map hw.1.1 ham he (Prod.ext h.1 h.2)
    · exact ((hw.1.2 e he).2.2.2 (List.mem_map.mpr ⟨a, ham, Prod.ext h.1 h.2⟩)).elim
  change (((instanceOf n es).2.1.find? p).map fun a => a.2.2).getD 0 = _
  rw [ha, hae]
  rfl

private theorem core_length {n : ℕ} {es : Edges} {u v : V n}
    (hw : WellFormed (instanceOf n es)) (h : (core n es).Adj u v) :
    edgeLength (instanceOf n es) s(u, v) = 1 := by
  rcases (adj_core_iff.mp h).2 with h' | h'
  · exact length_of_listed hw (List.mem_append_right _ (List.mem_map_of_mem h')) rfl
  · exact length_of_listed hw (List.mem_append_right _ (List.mem_map_of_mem h')) (Sym2.eq_swap)

private theorem leaf_length {n : ℕ} {es : Edges} (hw : WellFormed (instanceOf n es))
    (i : ℕ) (hi : i ≤ n) :
    edgeLength (instanceOf n es) s(vertex n i hi, leaf n i hi) = 0 :=
  length_of_listed hw (List.mem_append_left _
    (List.mem_map_of_mem (mem_leaves.mpr ⟨hi, rfl⟩))) rfl

private theorem step_cases {n : ℕ} {es : Edges} {u v : V n}
    (h : (Graph (instanceOf n es)).Adj u v) :
    (core n es).Adj u v ∨ ∃ (i : ℕ) (hi : i ≤ n),
      (u = vertex n i hi ∧ v = leaf n i hi) ∨ (v = vertex n i hi ∧ u = leaf n i hi) := by
  obtain ⟨hne, h | h⟩ := adj_instance_iff.mp h
  · rcases List.mem_append.mp h with h | h
    · obtain ⟨hi, he⟩ := mem_leaves.mp h
      exact .inr ⟨u.val, hi, .inl ⟨Fin.ext rfl, Fin.ext he⟩⟩
    · exact .inl (adj_core_iff.mpr ⟨hne, .inl h⟩)
  · rcases List.mem_append.mp h with h | h
    · obtain ⟨hi, he⟩ := mem_leaves.mp h
      exact .inr ⟨v.val, hi, .inr ⟨Fin.ext rfl, Fin.ext he⟩⟩
    · exact .inl (adj_core_iff.mpr ⟨hne, .inr h⟩)

private def cost {n : ℕ} {es : Edges} {u v : V n} (w : (Graph (instanceOf n es)).Walk u v) :=
  (w.edges.map (edgeLength (instanceOf n es))).sum

-- Contracting each leaf edge preserves the projected support and removes exactly the free steps.
private theorem project_walk {n : ℕ} {es : Edges}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) (hw : WellFormed (instanceOf n es))
    {u v : V n} (w : (Graph (instanceOf n es)).Walk u v) :
    ∃ q : (core n es).Walk (collapse n u) (collapse n v),
      q.length = cost w ∧ ∀ a ∈ w.support, collapse n a ∈ q.support := by
  induction w with
  | nil =>
    refine ⟨.nil, rfl, ?_⟩
    intro z hz
    obtain rfl := List.mem_singleton.mp hz
    exact List.mem_singleton_self _
  | @cons u a v h w ih =>
    obtain ⟨q, hq, hs⟩ := ih
    rcases step_cases h with hc | ⟨i, hi, h' | h'⟩
    · have b := core_bounds hb hc
      have hu : collapse n u = u := Fin.ext (ite_eq_left b.1)
      have ha : collapse n a = a := Fin.ext (ite_eq_left b.2)
      have hp : (core n es).Adj (collapse n u) (collapse n a) := by rwa [hu, ha]
      refine ⟨.cons hp q, ?_, ?_⟩
      · simp only [Walk.length_cons, hq, cost, Walk.edges_cons, List.map_cons, List.sum_cons,
          core_length hw hc, Nat.add_comm]
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hs _ hz)
    · obtain ⟨rfl, rfl⟩ := h'
      refine ⟨q.copy (by rw [collapse_leaf, collapse_vertex]) rfl, ?_, ?_⟩
      · simp only [Walk.length_copy, hq, cost, Walk.edges_cons, List.map_cons, List.sum_cons,
          leaf_length hw i hi, Nat.zero_add]
      · intro z hz
        rw [Walk.support_copy]
        rcases List.mem_cons.mp hz with rfl | hz
        · simpa [collapse_vertex, collapse_leaf] using q.start_mem_support
        · exact hs _ hz
    · obtain ⟨rfl, rfl⟩ := h'
      refine ⟨q.copy (by rw [collapse_vertex, collapse_leaf]) rfl, ?_, ?_⟩
      · simp only [Walk.length_copy, hq, cost, Walk.edges_cons, List.map_cons, List.sum_cons,
          Sym2.eq_swap (a := leaf n i hi), leaf_length hw i hi, Nat.zero_add]
      · intro z hz
        rw [Walk.support_copy]
        rcases List.mem_cons.mp hz with rfl | hz
        · simpa [collapse_vertex, collapse_leaf] using q.start_mem_support
        · exact hs _ hz

private theorem lift_walk {n : ℕ} {es : Edges}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) (hw : WellFormed (instanceOf n es))
    {u v : V n} (q : (core n es).Walk u v) (hu : u.val ≤ n) :
    ∃ w : (Graph (instanceOf n es)).Walk u v,
      cost w = q.length ∧ ∀ a ∈ q.support,
        s(a.val, n + 1 + a.val) ∈ w.edges.map (Sym2.map Fin.val) := by
  have addLeaf {a b : V n} (ha : a.val ≤ n) (w : (Graph (instanceOf n es)).Walk a b) :
      ∃ w' : (Graph (instanceOf n es)).Walk a b,
        cost w' = cost w ∧ s(a.val, n + 1 + a.val) ∈ w'.edges.map (Sym2.map Fin.val) ∧
        w.edges ⊆ w'.edges := by
    have h : (Graph (instanceOf n es)).Adj a (leaf n a.val ha) :=
      leaf_adj (es := es) a.val ha
    refine ⟨.cons h (.cons h.symm w), ?_, List.mem_cons_self, ?_⟩
    · have hz := leaf_length hw a.val ha
      change edgeLength (instanceOf n es) s(a, leaf n a.val ha) = 0 at hz
      simp only [cost, Walk.edges_cons, List.map_cons, List.sum_cons]
      rw [Sym2.eq_swap (a := leaf n a.val ha) (b := a), hz]
      simp
    · intro e he
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he)
  induction q with
  | nil =>
    obtain ⟨w, hc, hm, _⟩ := addLeaf hu .nil
    exact ⟨w, hc, by simpa using hm⟩
  | @cons u a v h q ih =>
    obtain ⟨w, hc, hs⟩ := ih (core_bounds hb h).2
    obtain ⟨w', hc', hm, hsub⟩ := addLeaf hu (.cons (extend_adj h) w)
    refine ⟨w', ?_, ?_⟩
    · rw [hc']
      change edgeLength (instanceOf n es) s(u, a) + cost w = q.length + 1
      rw [core_length hw h, hc, Nat.add_comm]
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hm
      · obtain ⟨e, he, heq⟩ := List.mem_map.mp (hs _ hz)
        exact List.mem_map.mpr ⟨e, hsub (List.mem_cons_of_mem _ he), heq⟩

private def embed {n : ℕ} (v : Fin n) : V n :=
  vertex n v.val v.isLt.le

private theorem hub_adj {n : ℕ} {es : Edges} (v : Fin n) :
    (core n es).Adj (embed v) (hub n) :=
  adj_core_iff.mpr ⟨fun h => v.isLt.ne (congrArg Fin.val h),
    .inl (List.mem_append_left _ (mem_spokes.mpr ⟨v.isLt, rfl⟩))⟩

private theorem original_adj {n : ℕ} {es : Edges} {u v : Fin n} :
    (core n es).Adj (embed u) (embed v) ↔
      (HamiltonianPathUndirected.Graph (n, es)).Adj u v := by
  rw [adj_core_iff]
  rw [HamiltonianPathUndirected.Graph, edgeGraph, SimpleGraph.fromRel_adj]
  have hne : embed u ≠ embed v ↔ u ≠ v := not_congr
    ⟨fun h => Fin.ext (congrArg (fun a : V n => a.val) h), fun h => congrArg embed h⟩
  change (embed u ≠ embed v ∧ ((u.val, v.val) ∈ spokes n ++ es ∨
    (v.val, u.val) ∈ spokes n ++ es)) ↔
    (u ≠ v ∧ ((u.val, v.val) ∈ es ∨ (v.val, u.val) ∈ es))
  simp only [List.mem_append, mem_spokes, v.isLt.ne, u.isLt.ne, and_false, false_or, hne]

private theorem feasible_forward {n : ℕ} {es : Edges}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) (hw : WellFormed (instanceOf n es))
    (hn : 0 < n) (h : HamiltonianPathUndirected.HamiltonianPathUndirectedFeasible (n, es)) :
    RuralPostmanFeasible (instanceOf n es) := by
  obtain ⟨p, _, hlen, hmem, hadj⟩ := h
  have hp : p ≠ [] := by intro e; simp [e] at hlen; omega
  have hchain : (p.map embed).IsChain (core n es).Adj := by
    rw [List.isChain_map, List.isChain_iff_getElem]
    exact fun j hj => original_adj.mpr (hadj j hj)
  let l := hub n :: p.map embed ++ [hub n]
  have hl : l.IsChain (core n es).Adj := by
    cases p with
    | nil => contradiction
    | cons first p =>
      change (hub n :: (embed first :: p.map embed ++ [hub n])).IsChain (core n es).Adj
      rw [List.cons_append, List.isChain_cons_cons]
      refine ⟨(hub_adj first).symm, ?_⟩
      change (((first :: p).map embed) ++ [hub n]).IsChain (core n es).Adj
      rw [List.isChain_append]
      refine ⟨hchain, by simp, ?_⟩
      intro a ha b hb
      have hm : a ∈ ((first :: p).map embed) := by
        exact List.mem_of_getLast? ha
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hm
      have : b = hub n := by simpa using hb.symm
      subst b
      exact hub_adj v
  have hne : l ≠ [] := by simp [l]
  have hs : l.head hne = hub n := rfl
  have ht : l.getLast hne = hub n := by simp [l]
  let q₀ := Walk.ofSupport l hne hl
  let q := q₀.copy hs ht
  have hq : q.support = l :=
    (Walk.support_copy q₀ hs ht).trans (Walk.support_ofSupport hne hl)
  obtain ⟨w, hc, hm⟩ := lift_walk hb hw q le_rfl
  refine ⟨hub n, w, ?_, ?_⟩
  · rintro ⟨a, b⟩ hr
    obtain ⟨ha, rfl⟩ := mem_leaves.mp hr
    have hs : vertex n a ha ∈ q.support := by
      rw [hq]
      rcases ha.eq_or_lt with rfl | hlt
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_append_left _
          (List.mem_map.mpr ⟨⟨a, hlt⟩, hmem _, rfl⟩))
    exact hm _ hs
  · change cost w ≤ n + 1
    rw [hc]
    have hqLen := Walk.length_support q
    rw [hq] at hqLen
    simp only [l, List.length_cons, List.length_append, List.length_map, List.length_nil,
      hlen] at hqLen
    omega

private theorem feasible_backward {n : ℕ} {es : Edges}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) (hw : WellFormed (instanceOf n es))
    (hn : 0 < n) (h : RuralPostmanFeasible (instanceOf n es)) :
    HamiltonianPathUndirected.HamiltonianPathUndirectedFeasible (n, es) := by
  obtain ⟨v, w, hh, hc⟩ := h
  obtain ⟨q, hq, hs⟩ := project_walk hb hw w
  have hits (i : ℕ) (hi : i ≤ n) : vertex n i hi ∈ q.support := by
    obtain ⟨e, he, heq⟩ := List.mem_map.mp
      (hh (i, n + 1 + i) (mem_leaves.mpr ⟨hi, rfl⟩))
    obtain ⟨a, b⟩ := e
    change s(a.val, b.val) = s(i, n + 1 + i) at heq
    rcases Sym2.eq_iff.mp heq with h' | h'
    · have ha : a = vertex n i hi := Fin.ext h'.1
      simpa [ha, collapse_vertex] using hs a (w.fst_mem_support_of_mem_edges he)
    · have hb' : b = vertex n i hi := Fin.ext h'.2
      simpa [hb', collapse_vertex] using hs b (w.snd_mem_support_of_mem_edges he)
  let c := q.rotate (hub n) (hits n le_rfl)
  have hcl : c.length ≤ n + 1 := by
    rw [show c.length = q.length from Walk.length_rotate _ _ _, hq]
    exact hc
  let l := c.support.dropLast
  have hlast : l ++ [hub n] = c.support := by
    simp [l]
  have hlen : l.length ≤ n + 1 := by
    simpa [l, Walk.length_support] using hcl
  have hhit (i : ℕ) (hi : i ≤ n) : vertex n i hi ∈ c.support :=
    (Walk.mem_support_rotate_iff _ _ _).mpr (hits i hi)
  have hlne : l ≠ [] := by
    intro hnil
    have hz := hhit 0 (Nat.zero_le n)
    rw [← hlast, hnil, List.nil_append, List.mem_singleton] at hz
    have he := congrArg Fin.val hz
    change 0 = n at he
    omega
  have hhead : l.head? = some (hub n) := by
    cases he : l with
    | nil => exact (hlne he).elim
    | cons a t =>
      have hsupp : c.support.head? = some (hub n) := by
        rw [← c.cons_tail_support]
        rfl
      have h := congrArg List.head? hlast
      simp only [he, List.cons_append, List.head?_cons, hsupp] at h ⊢
      exact h
  have hl : hub n ∈ l := List.mem_of_head? hhead
  have hm (i : ℕ) (hi : i ≤ n) : vertex n i hi ∈ l := by
    have h' := hhit i hi
    rw [← hlast, List.mem_append, List.mem_singleton] at h'
    exact h'.elim id (fun h => h ▸ hl)
  -- The length bound forces the list before the final hub to enumerate the whole core.
  let all := (List.finRange (n + 1)).map fun i => vertex n i.val (by omega)
  have hall : all.Nodup := by
    apply (List.nodup_finRange _).map
    intro a b hab
    exact Fin.ext (congrArg (fun v : V n => v.val) hab)
  have hsub : all.Subperm l := hall.subperm (by
    intro a ha
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
    exact hm i.val (by omega))
  have hperm : all.Perm l := hsub.perm_of_length_le (by simpa [all] using hlen)
  have hd := hperm.nodup hall
  obtain ⟨p, hp⟩ := List.head?_eq_some_iff.mp hhead
  have hbound (v : V n) (hv : v ∈ p) : v.val < n := by
    have hv' : v ∈ l := hp ▸ List.mem_cons_of_mem _ hv
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp (hperm.mem_iff.mpr hv')
    rw [hp, List.nodup_cons] at hd
    have hn := hd.1
    by_contra! hge
    have he : vertex n i.val (by omega) = hub n := by
      apply Fin.ext
      change i.val = n
      change n ≤ i.val at hge
      exact Nat.le_antisymm (Nat.le_of_lt_succ i.isLt) hge
    exact hn (he ▸ hv)
  let path : List (Fin n) := (p.attachWith (·.val < n) hbound).map fun a => ⟨a.1.val, a.2⟩
  have hpath : path.map embed = p := by
    simp only [path, List.map_map, Function.comp_def]
    exact List.attachWith_map_subtype_val _
  have hplen : path.length = n := by
    have hh := hperm.length_eq
    rw [hp] at hh
    simp only [all, List.length_map, List.length_finRange, List.length_cons] at hh
    rw [← hpath, List.length_map] at hh
    omega
  have hchain : p.IsChain (core n es).Adj := by
    have h' := c.isChain_adj_support
    rw [← hlast, hp, List.cons_append] at h'
    exact (List.isChain_cons.mp h').2.left_of_append
  rw [← hpath, List.isChain_map, List.isChain_iff_getElem] at hchain
  refine ⟨path, List.Nodup.of_map _ (hpath ▸ (hp ▸ hd).tail), hplen, ?_,
    fun j hj => original_adj.mp (hchain j hj)⟩
  intro a
  have ha := hm a.val a.isLt.le
  rw [hp, List.mem_cons] at ha
  have hne : vertex n a.val a.isLt.le ≠ hub n :=
    fun h => a.isLt.ne (congrArg Fin.val h)
  obtain ⟨b, hb', he⟩ := List.mem_map.mp (hpath ▸ ha.resolve_left hne)
  exact (Fin.ext (congrArg (fun v : V n => v.val) he) : b = a) ▸ hb'

open MetaMathlibExt.ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polySize)
open Computability (encodeNat decodeNat decode_encodeNat)
open MetaMathlibExt.BinaryNatEncoding (bitEncode_nat)

private abbrev Bits := List Bool

private theorem poly_id : IsPolyTime (id : Bits → Bits) :=
  ⟨Turing.idComputableInPolyTime _⟩

private theorem poly_length {f : Bits → Bits} (hf : IsPolyTime f) :
    IsPolyTime (fun x => encodeNat (f x).length) := by
  have h := (hf.comp CardinalitySubsetSum.polyFramedLength).comp polyFirstFrame
  have hframe (a : Bits) : firstFrame (delimit a) = a := by
    simpa using firstFrame_delimit a []
  simpa [Function.comp_def, hframe] using h

private theorem poly_add {f g : Bits → ℕ}
    (hf : IsPolyTime fun x => encodeNat (f x)) (hg : IsPolyTime fun x => encodeNat (g x)) :
    IsPolyTime (fun x => encodeNat (f x + g x)) := by
  simpa only [decode_encodeNat] using polyEncodeAdd hf hg

private theorem poly_lt {f g : Bits → ℕ}
    (hf : IsPolyTime fun x => encodeNat (f x)) (hg : IsPolyTime fun x => encodeNat (g x)) :
    IsPolyTime (fun x => decide (f x < g x)) := by
  simpa only [decode_encodeNat] using polyNatLt hf hg

private def count (x : Bits) : ℕ := decodeNat (firstFrame x)

-- Every vertex of a Hamiltonian path after its first appears in the edge list.
private def limit (x : Bits) : ℕ := x.length + x.length + 2

private theorem poly_count : IsPolyTime (fun x => encodeNat (count x)) := by
  simpa [count] using polyEncodeAdd polyFirstFrame (polyConst (encodeNat 0))

private theorem poly_limit : IsPolyTime (fun x => encodeNat (limit x)) :=
  poly_add (poly_add (poly_length poly_id) (poly_length poly_id)) (polyConst (encodeNat 2))

private theorem poly_range {f : Bits → ℕ → Bits}
    (hf : IsPolyTime (fun s => f (afterFrame s) (firstFrame s).length)) :
    IsPolyTime (fun x => (List.range (limit x)).flatMap (f x)) := by
  apply polyFlatMapRange _ hf
  convert polySize (Polynomial.X + Polynomial.X + Polynomial.C 2) using 2 with x
  rw [Polynomial.eval_add, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  rfl

private def pairBits (u v : ℕ) : Bits := delimit (encodeNat u) ++ encodeNat v

private def edgeBits (u v w : ℕ) : Bits :=
  delimit (encodeNat u) ++ (delimit (encodeNat v) ++ encodeNat w)

private theorem pairBits_eq (u v : ℕ) : pairBits u v = bitEncode (u, v) := by
  change delimit (encodeNat u) ++ encodeNat v = delimit (bitEncode u) ++ bitEncode v
  rw [bitEncode_nat, bitEncode_nat]

private theorem edgeBits_eq (u v w : ℕ) : edgeBits u v w = bitEncode (u, v, w) := by
  change delimit (encodeNat u) ++ pairBits v w = delimit (bitEncode u) ++ bitEncode (v, w)
  rw [pairBits_eq, bitEncode_nat]

private theorem poly_pairBits {u v : Bits → ℕ}
    (hu : IsPolyTime (fun x => encodeNat (u x))) (hv : IsPolyTime (fun x => encodeNat (v x))) :
    IsPolyTime (fun x => delimit (pairBits (u x) (v x))) :=
  (polyPack hu hv).comp polyDelimit

private theorem poly_edgeBits {u v w : Bits → ℕ}
    (hu : IsPolyTime (fun x => encodeNat (u x))) (hv : IsPolyTime (fun x => encodeNat (v x)))
    (hw : IsPolyTime (fun x => encodeNat (w x))) :
    IsPolyTime (fun x => delimit (edgeBits (u x) (v x) (w x))) :=
  (polyPack hu (polyPack hv hw)).comp polyDelimit

private def readEdge (x : Bits) (j : ℕ) : ℕ × ℕ :=
  let e := frameAt (encodeNat j) (afterFrame x)
  (decodeNat (firstFrame e), decodeNat (afterFrame e))

private def output (x : Bits) : Bits :=
  let n := count x
  let leafPairs := (List.range (limit x)).flatMap fun j =>
    if j < n + 1 then delimit (pairBits j (n + 1 + j)) else []
  let leafEdges := (List.range (limit x)).flatMap fun j =>
    if j < n + 1 then delimit (edgeBits j (n + 1 + j) 0) else []
  let hubEdges := (List.range (limit x)).flatMap fun j =>
    if j < n then delimit (edgeBits j n 1) else []
  let oldEdges := (List.range (limit x)).flatMap fun j =>
    if frameLt (encodeNat j) (afterFrame x) then
      delimit (edgeBits (readEdge x j).1 (readEdge x j).2 1)
    else []
  delimit (encodeNat ((n + 1) + (n + 1))) ++
    (delimit (leafEdges ++ (hubEdges ++ oldEdges)) ++ (delimit leafPairs ++ encodeNat (n + 1)))

private theorem poly_output : IsPolyTime output := by
  have hn := poly_count
  have hs := poly_add hn (polyConst (encodeNat 1))
  have hctx := polyAfterFrame
  have hj := poly_length polyFirstFrame
  have hcn := hctx.comp hn
  have hcs := hctx.comp hs
  have hleaf := poly_add hcs hj
  have hp := poly_range (f := fun x j =>
      if j < count x + 1 then delimit (pairBits j (count x + 1 + j)) else []) (by
    simpa only [decide_eq_true_eq] using
      polyIte (poly_lt hj hcs) (poly_pairBits hj hleaf) (polyConst []))
  have hle := poly_range (f := fun x j =>
      if j < count x + 1 then delimit (edgeBits j (count x + 1 + j) 0) else []) (by
    simpa only [decide_eq_true_eq] using
      polyIte (poly_lt hj hcs) (poly_edgeBits hj hleaf (polyConst (encodeNat 0))) (polyConst []))
  have hhe := poly_range (f := fun x j =>
      if j < count x then delimit (edgeBits j (count x) 1) else []) (by
    simpa only [decide_eq_true_eq] using
      polyIte (poly_lt hj hcn) (poly_edgeBits hj hcn (polyConst (encodeNat 1))) (polyConst []))
  have hes := hctx.comp polyAfterFrame
  have he := polyFrameAt hj hes
  have normalize {f : Bits → Bits} (hf : IsPolyTime f) :
      IsPolyTime (fun x => encodeNat (decodeNat (f x))) := by
    simpa using polyEncodeAdd hf (polyConst (encodeNat 0))
  have hoe := poly_range (f := fun x j =>
      if frameLt (encodeNat j) (afterFrame x) then
        delimit (edgeBits (readEdge x j).1 (readEdge x j).2 1) else [])
    (polyIte (polyFrameLt hj hes)
      (poly_edgeBits (normalize (he.comp polyFirstFrame))
        (normalize (he.comp polyAfterFrame)) (polyConst (encodeNat 1))) (polyConst []))
  exact polyPack (poly_add hs hs) (polyPack (polyAppend hle (polyAppend hhe hoe)) (polyPack hp hs))

private def endpoints (p e : Bits) : Bool :=
  decide (decodeNat (firstFrame e) < decodeNat p) &&
    decide (decodeNat (afterFrame e) < decodeNat p)

private def valid (x : Bits) : Bool :=
  (bitDecode (α := ℕ × Edges) x).isSome && decide (0 < count x) &&
    decide (count x < limit x) && allF endpoints (firstFrame x) (afterFrame x)

private theorem poly_valid : IsPolyTime valid := by
  have h : PolyDecodable (ℕ × Edges) :=
    polyDecodable_prod polyDecodable_nat
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
  have hu := polyAfterFrame.comp polyFirstFrame
  have hv := polyAfterFrame.comp polyAfterFrame
  have hb := polyAllF (P := endpoints)
    (IsPolyTime.combine Bool.and (polyNatLt hu polyFirstFrame) (polyNatLt hv polyFirstFrame))
    polyFirstFrame polyAfterFrame
  exact IsPolyTime.combine Bool.and
    (IsPolyTime.combine Bool.and
      (IsPolyTime.combine Bool.and (h _ poly_id) (poly_lt (polyConst (encodeNat 0)) poly_count))
      (poly_lt poly_count poly_limit)) hb

private theorem nat_of_decode {b : Bits} {m : ℕ} (h : bitDecode b = some m) :
    decodeNat b = m := Option.some.inj h

private theorem count_of_decode {x : Bits} {n : ℕ} {es : Edges}
    (h : bitDecode x = some (n, es)) : count x = n :=
  nat_of_decode (decode_pair_fields h).1

private theorem valid_iff {x : Bits} {n : ℕ} {es : Edges}
    (h : bitDecode x = some (n, es)) :
    valid x = true ↔ 0 < n ∧ n < limit x ∧ ∀ e ∈ es, e.1 < n ∧ e.2 < n := by
  have he := allF_decode (P := endpoints) (Q := fun e : ℕ × ℕ =>
      decide (e.1 < n) && decide (e.2 < n)) (decode_pair_fields h).2 (by
    intro b e he
    have hf := decode_pair_fields (a := e.1) (b := e.2) he
    unfold endpoints
    rw [nat_of_decode hf.1, nat_of_decode hf.2, ← count, count_of_decode h])
  simp [valid, h, count_of_decode h, he, and_assoc]

private theorem range_cut {α : Type} (k m : ℕ) (f : ℕ → List α) (h : k ≤ m) :
    (List.range m).flatMap (fun j => if j < k then f j else []) =
      (List.range k).flatMap f := by
  induction m with
  | zero =>
    have : k = 0 := Nat.eq_zero_of_le_zero h
    subst k
    rfl
  | succ m ih =>
    by_cases h' : k ≤ m
    · rw [List.range_succ, List.flatMap_append, ih h']
      simp [show ¬ m < k by omega]
    · have : k = m + 1 := by omega
      subst k
      have he : (List.range (m + 1)).map (fun j => if j < m + 1 then f j else []) =
          (List.range (m + 1)).map f :=
        List.map_congr_left (fun j hj => ite_eq_left (List.mem_range.mp hj))
      exact congrArg List.flatten he

private theorem bitEncode_list {α : Type} [BitstringEncoding α] (l : List α) :
    bitEncode l = l.flatMap (fun a => delimit (bitEncode a)) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change delimit (bitEncode a) ++ bitEncode l = _
    rw [ih, List.flatMap_cons]

private theorem edge_count_bound {x : Bits} {es : Edges} (he : bitDecode x = some es) :
    es.length ≤ x.length := by
  simpa using sum_le_of_decode (fun _ : ℕ × ℕ => 1) (by
    intro b a h
    cases b with
    | nil => change none = some a at h; contradiction
    | cons => simp) he

private theorem output_correct {x : Bits} {n : ℕ} {es : Edges}
    (hx : bitDecode x = some (n, es)) (hn : n < limit x) :
    output x = bitEncode (instanceOf n es) := by
  have he := (decode_pair_fields hx).2
  have hlen := (edge_count_bound he).trans (length_afterFrame_le x)
  have old : (List.range (limit x)).flatMap (fun j =>
      if frameLt (encodeNat j) (afterFrame x) then
        delimit (edgeBits (readEdge x j).1 (readEdge x j).2 1) else []) =
      bitEncode (weighted 1 es) := by
    simp_rw [frameLt_decode he, decode_encodeNat, decide_eq_true_eq]
    rw [range_cut _ _ _ (by unfold limit; omega)]
    have hr : ((List.range es.length).map (readEdge x)) = es := by
      apply List.ext_getElem (by simp)
      intro j hj hj'
      simp only [List.getElem_map, List.getElem_range]
      have hread := frameAt_decode he (j := encodeNat j) (by simpa using hj')
      have hfields := decode_pair_fields
        (a := es[j].1) (b := es[j].2) (by simpa only [decode_encodeNat] using hread)
      exact Prod.ext (nat_of_decode hfields.1) (nat_of_decode hfields.2)
    conv_rhs => rw [← hr, weighted, bitEncode_list, List.flatMap_map, List.flatMap_map]
    simp only [edgeBits_eq]
  simp only [output]
  rw [count_of_decode hx, range_cut _ _ _ (by omega), range_cut _ _ _ (by omega),
    range_cut _ _ _ (by omega), old]
  change _ = delimit (encodeNat (2 * (n + 1))) ++
    (delimit (bitEncode (weighted 0 (leaves n) ++ weighted 1 (spokes n ++ es))) ++
      (delimit (bitEncode (leaves n)) ++ encodeNat (n + 1)))
  simp only [two_mul, weighted, leaves, spokes, List.map_append, bitEncode_list,
    List.flatMap_append, List.flatMap_map]
  simp only [pairBits_eq, edgeBits_eq]

private theorem feasible_size {n : ℕ} {es : Edges}
    (h : HamiltonianPathUndirected.HamiltonianPathUndirectedFeasible (n, es)) :
    n ≤ 2 * es.length + 1 := by
  obtain ⟨p, hd, hl, _, ha⟩ := h
  let all := es.flatMap fun e => [e.1, e.2]
  have ha' : (p.map Fin.val).IsChain (fun a b => (a, b) ∈ es ∨ (b, a) ∈ es) := by
    rw [List.isChain_map, List.isChain_iff_getElem]
    exact fun j hj => ((SimpleGraph.fromRel_adj _ _ _).mp (ha j hj)).2
  have cover (q : List ℕ) (hq : q.IsChain (fun a b => (a, b) ∈ es ∨ (b, a) ∈ es)) :
      ∀ a ∈ q, a ∈ q.head?.toList ++ all := by
    induction q with
    | nil => simp
    | cons b q ih =>
      cases q with
      | nil => simp
      | cons c q =>
        obtain ⟨hbc, hcq⟩ := List.isChain_cons_cons.mp hq
        intro a ha
        rcases List.mem_cons.mp ha with rfl | ha
        · simp
        · have hc : c ∈ all := by
            rcases hbc with hbc | hbc
            · exact List.mem_flatMap.mpr ⟨(b, c), hbc, by simp⟩
            · exact List.mem_flatMap.mpr ⟨(c, b), hbc, by simp⟩
          have h' := ih hcq a ha
          simp only [List.head?_cons, Option.toList_some, List.cons_append, List.nil_append,
            List.mem_cons] at h' ⊢
          exact .inr (h'.elim (fun e => e ▸ hc) id)
  have hs := (hd.map Fin.val_injective).subperm (cover _ ha')
  have hsz : all.length = 2 * es.length := by simp [all, List.length_flatMap, Nat.mul_comm]
  have hhead : (p.map Fin.val).head?.toList.length ≤ 1 := by
    cases (p.map Fin.val).head? <;> simp
  have hle := hs.length_le
  simp only [List.length_append, List.length_map, hl, hsz] at hle
  omega

private def convert (x : Bits) : Bits := if valid x then output x else []

private theorem convert_correct (x : Bits) :
    HamiltonianPathUndirected.hamiltonianPathUndirectedDec x = ruralPostmanDec (convert x) := by
  classical
  have no : ruralPostmanDec [] = false := rfl
  cases hx : bitDecode (α := ℕ × Edges) x with
  | none => simp [HamiltonianPathUndirected.hamiltonianPathUndirectedDec, hx, convert, valid, no]
  | some a =>
    obtain ⟨n, es⟩ := a
    rw [HamiltonianPathUndirected.hamiltonianPathUndirectedDec, hx, Bool.eq_iff_iff]
    change decide (_ ∧ _) = true ↔ ruralPostmanDec (convert x) = true
    rw [decide_eq_true_eq]
    by_cases hv : valid x = true
    · obtain ⟨hn, hs, hb⟩ := (valid_iff hx).mp hv
      simp only [convert, hv, ite_true, output_correct hx hs, ruralPostmanDec,
        bitDecode_bitEncode, decide_eq_true_eq]
      constructor
      · rintro ⟨⟨_, hd, hw⟩, hf⟩
        have hwt := (wellFormed_instance hb).mpr ⟨hd, fun e he => (hw e he).2.2⟩
        exact ⟨hwt, feasible_forward hb hwt hn hf⟩
      · rintro ⟨hw, hf⟩
        obtain ⟨hd, hh⟩ := (wellFormed_instance hb).mp hw
        exact ⟨⟨hn, hd, fun e he => ⟨(hb e he).1, (hb e he).2, hh e he⟩⟩,
          feasible_backward hb hw hn hf⟩
    · simp only [convert, hv, ite_false, no, Bool.false_eq_true, iff_false]
      rintro ⟨⟨hn, _, hb⟩, hf⟩
      have hlen := (edge_count_bound (decode_pair_fields hx).2).trans (length_afterFrame_le x)
      exact hv ((valid_iff hx).mpr ⟨hn, by have := feasible_size hf; unfold limit; omega,
        fun e he => ⟨(hb e he).1, (hb e he).2.1⟩⟩)

private theorem hamPath_to_ruralPostman :
    Cslib.Complexity.PolyManyOneRed HamiltonianPathUndirected.hamiltonianPathUndirectedDec
      ruralPostmanDec :=
  ⟨convert, polyIte poly_valid poly_output (polyConst []), convert_correct⟩

end Helpers

/-- **SAT reduces to RURAL POSTMAN.** The reduction is polynomial-time and preserves the decision
on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [ND27]; Lenstra and Rinnooy Kan
(1976). -/
public theorem satDec_polyManyOneRed_ruralPostman :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec ruralPostmanDec
    := by
  exact Cslib.Complexity.PolyManyOneRed.trans
    HamiltonianPathUndirected.satDec_polyManyOneRed_hamiltonianPathUndirected
    hamPath_to_ruralPostman

end MetaMathlibExt.Complexity.NPComplete.RuralPostman
