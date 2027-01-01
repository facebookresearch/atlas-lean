/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HamiltonianPathUndirectedDefs
public import CSLibExt.Computability.Complexity.Karp.HamPathDetours
import CSLibExt.Complexity.NPComplete.HamiltonianPathUndirected.Internal.Paths
import Mathlib.Data.List.Chain
import Mathlib.Tactic.IntervalCases

-- Internal helper module for the cubic Hamiltonian path hardness reduction.
-- Proves the expansion of a (2, 2)-regular (s, t)-digraph into a 3-regular undirected graph
-- and constructs the (2, 2)-regular (s, t)-digraph associated with a flattened 3-CNF literal list.

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianPathCubic.Internal

open MetaMathlibExt.Complexity.NPComplete.HamiltonianPathUndirected
open MetaMathlibExt.Complexity.NPComplete.HamiltonianPathUndirected.Internal
open Cslib.Complexity Cslib.Complexity.Karp

public abbrev Edges := List (ℕ × ℕ)

private theorem near_symm {E : Edges} {u v : ℕ} (h : near E u v) : near E v u :=
  h.symm

-- Common graph and path helpers

open Classical in
private theorem degree_eq_three {i : HamiltonianPathUndirectedInstance}
    {v a b c : Fin i.1} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h : ∀ w, (Graph i).Adj v w ↔ w = a ∨ w = b ∨ w = c) :
    (Graph i).degree v = 3 := by
  have heq : (Graph i).neighborFinset v = {a, b, c} := by
    ext w
    simp [SimpleGraph.mem_neighborFinset, h]
  rw [SimpleGraph.degree, heq, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_singleton]
  · simp [hbc]
  · simp [hab, hac]

private theorem adj_iff {i : HamiltonianPathUndirectedInstance} (u v : Fin i.1) :
    (Graph i).Adj u v ↔ u.val ≠ v.val ∧ near i.2 u.val v.val := by
  rw [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  simp [near, Fin.ext_iff]

public theorem pair_infix_mem_idx {p : List ℕ} {u v : ℕ} (h : [u, v] <:+: p) :
    ∃ (i : ℕ) (hi : i + 1 < p.length), p[i]'(Nat.lt_of_succ_lt hi) = u ∧ p[i + 1] = v := by
  obtain ⟨l₁, l₂, rfl⟩ := h
  refine ⟨l₁.length, by simp, ?_, ?_⟩
  · simp
  · simp [List.getElem_append_right]

public theorem not_cycle3 {p : List ℕ} {a b c : ℕ} (hd : p.Nodup)
    (h1 : [a, b] <:+: p) (h2 : [b, c] <:+: p) (h3 : [c, a] <:+: p) : False := by
  obtain ⟨i, hi, ha1, hb1⟩ := pair_infix_mem_idx h1
  obtain ⟨j, hj, hb2, hc2⟩ := pair_infix_mem_idx h2
  obtain ⟨k, hk, hc3, ha3⟩ := pair_infix_mem_idx h3
  have hij : i + 1 = j := hd.getElem_inj_iff.mp (hb1.trans hb2.symm)
  have hjk : j + 1 = k := hd.getElem_inj_iff.mp (hc2.trans hc3.symm)
  have hki : k + 1 = i := hd.getElem_inj_iff.mp (ha3.trans ha1.symm)
  omega

private theorem not_cycle4 {p : List ℕ} {a b c d : ℕ} (hd : p.Nodup)
    (h1 : [a, b] <:+: p) (h2 : [b, c] <:+: p) (h3 : [c, d] <:+: p) (h4 : [d, a] <:+: p) :
    False := by
  obtain ⟨i, hi, ha1, hb1⟩ := pair_infix_mem_idx h1
  obtain ⟨j, hj, hb2, hc2⟩ := pair_infix_mem_idx h2
  obtain ⟨k, hk, hc3, hd3⟩ := pair_infix_mem_idx h3
  obtain ⟨l, hl, hd4, ha4⟩ := pair_infix_mem_idx h4
  have hij : i + 1 = j := hd.getElem_inj_iff.mp (hb1.trans hb2.symm)
  have hjk : j + 1 = k := hd.getElem_inj_iff.mp (hc2.trans hc3.symm)
  have hkl : k + 1 = l := hd.getElem_inj_iff.mp (hd3.trans hd4.symm)
  have hli : l + 1 = i := hd.getElem_inj_iff.mp (ha4.trans ha1.symm)
  omega

-- Along any list from an element satisfying `P` to one failing `P`, some adjacent pair crosses.
private theorem chain_cross (P : ℕ → Bool) : ∀ {l : List ℕ} {a b : ℕ},
    l.head? = some a → l.getLast? = some b → P a = true → P b = false →
    ∃ x y, [x, y] <:+: l ∧ P x = true ∧ P y = false
  | [], _, _, hh, _, _, _ => by simp at hh
  | [x], a, b, hh, hl, ha, hb => by
    simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at hh hl
    subst hh; subst hl; simp [ha] at hb
  | x :: y :: rest, a, b, hh, hl, ha, hb => by
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    cases hy : P y with
    | false => exact ⟨x, y, ⟨[], rest, rfl⟩, ha, hy⟩
    | true =>
      obtain ⟨u, v, huv, hu, hv⟩ := chain_cross P (l := y :: rest) rfl
        (by simpa using hl) hy hb
      exact ⟨u, v, huv.trans ⟨[x], [], by simp⟩, hu, hv⟩

private theorem mem_cross (P : ℕ → Bool) {p : List ℕ} {a b : ℕ} (ha : a ∈ p) (hb : b ∈ p)
    (hPa : P a = true) (hPb : P b = false) :
    (∃ x y, [x, y] <:+: p ∧ P x = true ∧ P y = false) ∨
      (∃ x y, [x, y] <:+: p ∧ P x = false ∧ P y = true) := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
  have htake (Q : ℕ → Bool) (u v : ℕ) (hu : u < v) (hv : v < p.length) (h1 : Q p[u] = true)
      (h2 : Q p[v] = false) :
      ∃ x y, [x, y] <:+: p ∧ Q x = true ∧ Q y = false := by
    let sub := (p.take (v + 1)).drop u
    have hsub : sub <:+: p := (List.drop_suffix _ _).isInfix.trans (List.take_prefix _ _).isInfix
    have hlen : 0 < sub.length := by simp [sub]; omega
    have hhead : sub.head? = some p[u] := by
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hlen]
      simp [sub, List.getElem_drop, List.getElem_take]
    have hlast : sub.getLast? = some p[v] := by
      rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
      simp only [sub, List.length_drop, List.length_take, Nat.min_eq_left (Nat.succ_le_of_lt hv),
        List.getElem_drop, List.getElem_take, Option.some.injEq]
      congr 1; omega
    obtain ⟨x, y, hxy, hx, hy⟩ := chain_cross Q hhead hlast h1 h2
    exact ⟨x, y, hxy.trans hsub, hx, hy⟩
  rcases Nat.lt_trichotomy i j with hij | rfl | hji
  · exact .inl (htake P i j hij hj hPa hPb)
  · simp [hPa] at hPb
  · obtain ⟨x, y, hxy, hx, hy⟩ := htake (fun z => !P z) j i hji hi
      (by simp [hPb]) (by simp [hPa])
    exact .inr ⟨x, y, hxy, by simpa using hx, by simpa using hy⟩

private theorem unique_bridge_ends {p : List ℕ} {E : Edges} (P : ℕ → Bool) {x₀ y₀ : ℕ}
    (hd : p.Nodup) (ha : p.IsChain (near E))
    (hpos : ∃ a ∈ p, P a = true) (hneg : ∃ b ∈ p, P b = false)
    (hbr : ∀ x y, near E x y → P x = true → P y = false → x = x₀ ∧ y = y₀) :
    ∃ h l, p.head? = some h ∧ p.getLast? = some l ∧
      ((P h = true ∧ P l = false) ∨ (P h = false ∧ P l = true)) := by
  obtain ⟨a, ha_mem, hPa⟩ := hpos
  obtain ⟨b, hb_mem, hPb⟩ := hneg
  have hne : p ≠ [] := List.ne_nil_of_mem ha_mem
  obtain ⟨h, hh⟩ : ∃ h, p.head? = some h := Option.ne_none_iff_exists'.mp (by simp [hne])
  obtain ⟨l, hl⟩ : ∃ l, p.getLast? = some l := Option.ne_none_iff_exists'.mp (by simp [hne])
  refine ⟨h, l, hh, hl, ?_⟩
  have hdir {x y : ℕ} (hxy : [x, y] <:+: p) (hx : P x = true) (hy : P y = false) :
      [x₀, y₀] <:+: p := by
    obtain ⟨rfl, rfl⟩ := hbr x y (List.isChain_pair.mp (ha.infix hxy)) hx hy
    exact hxy
  have hrev {x y : ℕ} (hxy : [x, y] <:+: p) (hx : P x = false) (hy : P y = true) :
      [y₀, x₀] <:+: p := by
    obtain ⟨rfl, rfl⟩ := hbr y x (near_symm (List.isChain_pair.mp (ha.infix hxy))) hy hx
    exact hxy
  cases hPh : P h <;> cases hPl : P l
  · exfalso
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha_mem
    have hpre : [y₀, x₀] <:+: p := by
      let sub := p.take (j + 1)
      have hhead : sub.head? = some h := by
        cases p with
        | nil => simp at hne
        | cons z zs => simpa [sub] using hh
      have hlast : sub.getLast? = some p[j] := by
        rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by simp [sub]; omega)]
        simp [sub, Nat.min_eq_left (Nat.succ_le_of_lt hj)]
      obtain ⟨x, y, hxy, hx, hy⟩ := chain_cross (fun z => !P z) hhead hlast
        (by simp [hPh]) (by simp [hPa])
      exact hrev (hxy.trans (List.take_prefix _ _).isInfix) (by simpa using hx) (by simpa using hy)
    have hsuf : [x₀, y₀] <:+: p := by
      let sub := p.drop j
      have hhead : sub.head? = some p[j] := by
        rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by simp [sub]; omega)]
        simp [sub]
      have hlast : sub.getLast? = some l := by
        simp [sub, List.getLast?_drop, Nat.not_le.mpr hj, hl]
      obtain ⟨x, y, hxy, hx, hy⟩ := chain_cross P hhead hlast hPa hPl
      exact hdir (hxy.trans (List.drop_suffix _ _).isInfix) hx hy
    exact not_pair_infix_swap hd hsuf hpre
  · exact .inr ⟨rfl, rfl⟩
  · exact .inl ⟨rfl, rfl⟩
  · exfalso
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb_mem
    have hpre : [x₀, y₀] <:+: p := by
      let sub := p.take (j + 1)
      have hhead : sub.head? = some h := by
        cases p with
        | nil => simp at hne
        | cons z zs => simpa [sub] using hh
      have hlast : sub.getLast? = some p[j] := by
        rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by simp [sub]; omega)]
        simp [sub, Nat.min_eq_left (Nat.succ_le_of_lt hj)]
      obtain ⟨x, y, hxy, hx, hy⟩ := chain_cross P hhead hlast hPh hPb
      exact hdir (hxy.trans (List.take_prefix _ _).isInfix) hx hy
    have hsuf : [y₀, x₀] <:+: p := by
      let sub := p.drop j
      have hhead : sub.head? = some p[j] := by
        rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by simp [sub]; omega)]
        simp [sub]
      have hlast : sub.getLast? = some l := by
        simp [sub, List.getLast?_drop, Nat.not_le.mpr hj, hl]
      obtain ⟨x, y, hxy, hx, hy⟩ := chain_cross (fun z => !P z) hhead hlast
        (by simp [hPb]) (by simp [hPl])
      exact hrev (hxy.trans (List.drop_suffix _ _).isInfix) (by simpa using hx) (by simpa using hy)
    exact not_pair_infix_swap hd hpre hsuf

-- Fixed cubic yes- and no-instances

public abbrev yesCubic : HamiltonianPathUndirectedInstance :=
  (4, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)])

public abbrev noCubic : HamiltonianPathUndirectedInstance :=
  (8, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3),
       (4, 5), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)])

public theorem yesCubic_wellFormed : WellFormed yesCubic := by
  unfold WellFormed; decide

open Classical in
public theorem yesCubic_regular : ∀ v, (Graph yesCubic).degree v = 3 := by
  intro v
  fin_cases v
  · exact degree_eq_three (a := 1) (b := 2) (c := 3) (by decide) (by decide) (by decide)
      (fun w => by fin_cases w <;> simp [adj_iff, near])
  · exact degree_eq_three (a := 0) (b := 2) (c := 3) (by decide) (by decide) (by decide)
      (fun w => by fin_cases w <;> simp [adj_iff, near])
  · exact degree_eq_three (a := 0) (b := 1) (c := 3) (by decide) (by decide) (by decide)
      (fun w => by fin_cases w <;> simp [adj_iff, near])
  · exact degree_eq_three (a := 0) (b := 1) (c := 2) (by decide) (by decide) (by decide)
      (fun w => by fin_cases w <;> simp [adj_iff, near])

public theorem yesCubic_feasible : HamiltonianPathUndirectedFeasible yesCubic := by
  refine ⟨[0, 1, 2, 3], by decide, rfl, fun v => by fin_cases v <;> decide, fun j hj => ?_⟩
  have hj' : j < 3 := by simp only [List.length_cons, List.length_nil] at hj; omega
  interval_cases j <;> simp [adj_iff, near]

public theorem noCubic_infeasible : ¬ HamiltonianPathUndirectedFeasible noCubic := by
  have hw : WellFormed noCubic := by unfold WellFormed noCubic; decide
  rw [feasible_iff hw]
  rintro ⟨p, -, -, hm, ha⟩
  rcases mem_cross (fun v => decide (v < 4)) (hm 0 (by decide)) (hm 4 (by decide))
      (by decide) (by decide) with ⟨x, y, hxy, hx, hy⟩ | ⟨x, y, hxy, hx, hy⟩
  · have h := List.isChain_pair.mp (ha.infix hxy)
    simp only [near, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    simp only [decide_eq_true_eq, decide_eq_false_iff_not] at hx hy
    rcases h with h | h <;> rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  · have h := List.isChain_pair.mp (ha.infix hxy)
    simp only [near, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    simp only [decide_eq_true_eq, decide_eq_false_iff_not] at hx hy
    rcases h with h | h <;> rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

-- Expanding a (2, 2)-regular `(s, t)`-digraph into a cubic undirected graph

public structure CubicDigraph (s t n : ℕ) (es : Edges) : Prop where
  hs : s < n
  ht : t < n
  hne : s ≠ t
  nodup : es.Nodup
  bounds : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2
  noInS : ∀ u, (u, s) ∉ es
  noOutT : ∀ w, (t, w) ∉ es
  inTwo : ∀ v < n, v ≠ s →
    ∃ u₁ u₂, u₁ < n ∧ u₂ < n ∧ u₁ ≠ u₂ ∧ ∀ u, (u, v) ∈ es ↔ u = u₁ ∨ u = u₂
  outTwo : ∀ v < n, v ≠ t →
    ∃ w₁ w₂, w₁ < n ∧ w₂ < n ∧ w₁ ≠ w₂ ∧ ∀ w, (v, w) ∈ es ↔ w = w₁ ∨ w = w₂

@[expose] public def entryV (v : ℕ) : ℕ := 6 * v + 8
@[expose] public def mid1 (v : ℕ) : ℕ := 6 * v + 9
@[expose] public def mid2 (v : ℕ) : ℕ := 6 * v + 10
@[expose] public def mid3 (v : ℕ) : ℕ := 6 * v + 11
@[expose] public def mid4 (v : ℕ) : ℕ := 6 * v + 12
@[expose] public def exitV (v : ℕ) : ℕ := 6 * v + 13

@[expose] public def capEdges (s t : ℕ) : Edges :=
  [(0, entryV s), (1, entryV s), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3),
   (4, exitV t), (5, exitV t), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)]

@[expose] public def blockEdges (v : ℕ) : Edges :=
  [(entryV v, mid1 v), (mid1 v, mid2 v), (mid1 v, mid3 v), (mid2 v, mid3 v),
   (mid2 v, mid4 v), (mid3 v, mid4 v), (mid4 v, exitV v)]

@[expose] public def toCubic (s t n : ℕ) (es : Edges) : HamiltonianPathUndirectedInstance :=
  (6 * n + 8, capEdges s t ++ (List.range n).flatMap blockEdges ++
    es.map fun e => (exitV e.1, entryV e.2))

private theorem mem_toCubic {s t n u v : ℕ} {es : Edges} :
    (u, v) ∈ (toCubic s t n es).2 ↔
      (u, v) ∈ capEdges s t ∨ (∃ k < n, (u, v) ∈ blockEdges k) ∨
        ∃ i j, (i, j) ∈ es ∧ u = exitV i ∧ v = entryV j := by
  simp only [toCubic, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map,
    Prod.exists, Prod.mk.injEq]
  constructor
  · rintro ((h | ⟨k, hk, h⟩) | ⟨i, j, hij, rfl, rfl⟩)
    · exact .inl h
    · exact .inr (.inl ⟨k, hk, h⟩)
    · exact .inr (.inr ⟨i, j, hij, rfl, rfl⟩)
  · rintro (h | ⟨k, hk, h⟩ | ⟨i, j, hij, rfl, rfl⟩)
    · exact .inl (.inl h)
    · exact .inl (.inr ⟨k, hk, h⟩)
    · exact .inr ⟨i, j, hij, rfl, rfl⟩

public theorem toCubic_wf {s t n : ℕ} {es : Edges} (hD : CubicDigraph s t n es) :
    WellFormed (toCubic s t n es) := by
  have hm {u v : ℕ} (h : (u, v) ∈ (toCubic s t n es).2) :
      u < 6 * n + 8 ∧ v < 6 * n + 8 ∧ u ≠ v ∧ (v, u) ∉ (toCubic s t n es).2 := by
    rw [mem_toCubic] at h ⊢
    have hhs := hD.hs
    have hht := hD.ht
    rcases h with h | ⟨k, hk, h⟩ | ⟨i, j, hij, rfl, rfl⟩
    · simp only [capEdges, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
        entryV, exitV] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        refine ⟨by omega, by omega, by omega, ?_⟩ <;>
        rintro (h' | ⟨k, _, h'⟩ | ⟨i, j, _, h1, h2⟩)
      all_goals
        simp only [capEdges, blockEdges, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
          entryV, mid1, mid2, mid3, mid4, exitV] at *
        omega
    · simp only [blockEdges, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
        entryV, mid1, mid2, mid3, mid4, exitV] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        refine ⟨by omega, by omega, by omega, ?_⟩ <;>
        rintro (h' | ⟨k', _, h'⟩ | ⟨i, j, _, h1, h2⟩)
      all_goals
        simp only [capEdges, blockEdges, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
          entryV, mid1, mid2, mid3, mid4, exitV] at *
        omega
    · obtain ⟨hi, hj, _⟩ := hD.bounds _ hij
      simp only [entryV, exitV]
      refine ⟨by omega, by omega, by omega, ?_⟩
      rintro (h' | ⟨k, _, h'⟩ | ⟨i', j', _, h1, h2⟩)
      all_goals
        simp only [capEdges, blockEdges, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
          entryV, mid1, mid2, mid3, mid4, exitV] at *
        omega
  refine ⟨Nat.zero_lt_succ _, ?_, fun e he => hm he⟩
  unfold toCubic
  dsimp only
  apply List.nodup_append.mpr
  refine ⟨List.nodup_append.mpr ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · simp only [capEdges, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
      List.nodup_nil, not_false_eq_true, and_true, entryV, exitV]
    omega
  · apply List.nodup_flatMap.mpr
    refine ⟨fun k _ => ?_, List.nodup_range.pairwise_of_forall_ne ?_⟩
    · simp only [blockEdges, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
        Prod.mk.injEq, List.nodup_nil, not_false_eq_true, and_true,
        entryV, mid1, mid2, mid3, mid4, exitV]
      omega
    · intro i _ j _ hij
      apply List.disjoint_left.mpr
      rintro ⟨u, v⟩ hi hj
      simp only [blockEdges, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
        entryV, mid1, mid2, mid3, mid4, exitV] at hi hj
      omega
  · rintro ⟨u, v⟩ hu _ hv rfl
    obtain ⟨k, _, hv⟩ := List.mem_flatMap.mp hv
    simp only [capEdges, blockEdges, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
      entryV, mid1, mid2, mid3, mid4, exitV] at hu hv
    omega
  · exact hD.nodup.map_on fun ⟨a, b⟩ _ ⟨c, d⟩ _ h => by
      simp only [Prod.mk.injEq, exitV, entryV] at h ⊢; omega
  · rintro ⟨u, v⟩ hu _ hv rfl
    obtain ⟨⟨i, j⟩, _, hv⟩ := List.mem_map.mp hv
    simp only [List.mem_append, List.mem_flatMap, capEdges, blockEdges, List.mem_cons,
      List.not_mem_nil, or_false, Prod.mk.injEq, entryV, mid1, mid2, mid3, mid4, exitV] at hu hv
    rcases hu with hu | ⟨k, _, hu⟩ <;> omega

private theorem near_toCubic {s t n u v : ℕ} {es : Edges} :
    near (toCubic s t n es).2 u v ↔
      ((u, v) ∈ capEdges s t ∨ (v, u) ∈ capEdges s t) ∨
      (∃ k < n, (u, v) ∈ blockEdges k ∨ (v, u) ∈ blockEdges k) ∨
      (∃ i j, (i, j) ∈ es ∧ ((u = exitV i ∧ v = entryV j) ∨ (v = exitV i ∧ u = entryV j))) := by
  simp only [near, mem_toCubic]
  grind

open Classical in
public theorem toCubic_regular {s t n : ℕ} {es : Edges} (hD : CubicDigraph s t n es) :
    (Graph (toCubic s t n es)).IsRegularOfDegree 3 := by
  intro v
  have hv_lt : v.val < 6 * n + 8 := v.isLt
  have hhs := hD.hs
  have hht := hD.ht
  have hdeg (a b c : ℕ) (ha : a < 6 * n + 8) (hb : b < 6 * n + 8) (hc : c < 6 * n + 8)
      (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hva : v.val ≠ a) (hvb : v.val ≠ b)
      (hvc : v.val ≠ c) (hiff : ∀ w, near (toCubic s t n es).2 v.val w ↔ w = a ∨ w = b ∨ w = c) :
      (Graph (toCubic s t n es)).degree v = 3 :=
    degree_eq_three (a := ⟨a, ha⟩) (b := ⟨b, hb⟩) (c := ⟨c, hc⟩)
      (by simp [Fin.ext_iff, hab]) (by simp [Fin.ext_iff, hac]) (by simp [Fin.ext_iff, hbc])
      fun w => by
        rw [adj_iff, hiff w.val]
        simp only [Fin.ext_iff]
        constructor
        · exact And.right
        · rintro (h | h | h) <;> exact ⟨by omega, by omega⟩
  have hcap (x : ℕ) (hx : x < 8) (w : ℕ) :
      near (toCubic s t n es).2 x w ↔
        (x, w) ∈ capEdges s t ∨ (w, x) ∈ capEdges s t := by
    rw [near_toCubic]
    constructor
    · rintro (h | ⟨k, _, h⟩ | ⟨i, j, _, h⟩)
      · exact h
      · simp only [blockEdges, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
          entryV, mid1, mid2, mid3, mid4, exitV] at h; omega
      · simp only [entryV, exitV] at h; omega
    · exact Or.inl
  by_cases hv8 : v.val < 8
  · have hvval : v.val = 0 ∨ v.val = 1 ∨ v.val = 2 ∨ v.val = 3 ∨
        v.val = 4 ∨ v.val = 5 ∨ v.val = 6 ∨ v.val = 7 := by omega
    rcases hvval with hv0 | hv0 | hv0 | hv0 | hv0 | hv0 | hv0 | hv0
    · exact hdeg (entryV s) 2 3 (by unfold entryV; omega) (by omega) (by omega)
        (by unfold entryV; omega) (by unfold entryV; omega) (by omega)
        (by unfold entryV; omega) (by omega) (by omega) fun w => by
          rw [hcap v.val hv8 w, hv0]
          simp only [capEdges, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
            entryV, exitV]
          grind
    · exact hdeg (entryV s) 2 3 (by unfold entryV; omega) (by omega) (by omega)
        (by unfold entryV; omega) (by unfold entryV; omega) (by omega)
        (by unfold entryV; omega) (by omega) (by omega) fun w => by
          rw [hcap v.val hv8 w, hv0]
          simp only [capEdges, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
            entryV, exitV]
          grind
    · exact hdeg 0 1 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) fun w => by
          rw [hcap v.val hv8 w, hv0]
          simp only [capEdges, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
            entryV, exitV]
          grind
    · exact hdeg 0 1 2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) fun w => by
          rw [hcap v.val hv8 w, hv0]
          simp only [capEdges, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
            entryV, exitV]
          grind
    · exact hdeg (exitV t) 6 7 (by unfold exitV; omega) (by omega) (by omega)
        (by unfold exitV; omega) (by unfold exitV; omega) (by omega)
        (by unfold exitV; omega) (by omega) (by omega) fun w => by
          rw [hcap v.val hv8 w, hv0]
          simp only [capEdges, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
            entryV, exitV]
          grind
    · exact hdeg (exitV t) 6 7 (by unfold exitV; omega) (by omega) (by omega)
        (by unfold exitV; omega) (by unfold exitV; omega) (by omega)
        (by unfold exitV; omega) (by omega) (by omega) fun w => by
          rw [hcap v.val hv8 w, hv0]
          simp only [capEdges, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
            entryV, exitV]
          grind
    · exact hdeg 4 5 7 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) fun w => by
          rw [hcap v.val hv8 w, hv0]
          simp only [capEdges, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
            entryV, exitV]
          grind
    · exact hdeg 4 5 6 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) fun w => by
          rw [hcap v.val hv8 w, hv0]
          simp only [capEdges, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
            entryV, exitV]
          grind
  · obtain ⟨k, hk, hrem⟩ : ∃ k < n, v.val = entryV k ∨ v.val = mid1 k ∨ v.val = mid2 k ∨
        v.val = mid3 k ∨ v.val = mid4 k ∨ v.val = exitV k :=
      ⟨(v.val - 8) / 6, by omega, by simp only [entryV, mid1, mid2, mid3, mid4, exitV]; omega⟩
    rcases hrem with hv0 | hv0 | hv0 | hv0 | hv0 | hv0
    · by_cases hks : k = s
      · subst hks
        refine hdeg 0 1 (mid1 k) (by omega) (by omega) (by unfold mid1; omega)
          (by omega) (by unfold mid1; omega) (by unfold mid1; omega)
          (by rw [hv0]; unfold entryV; omega) (by rw [hv0]; unfold entryV; omega)
          (by rw [hv0]; unfold entryV mid1; omega) fun w => ?_
        rw [hv0, near_toCubic]
        constructor
        · rintro (h | ⟨k', _, h⟩ | ⟨i, j, hij, h⟩)
          · simp only [capEdges, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
              entryV, exitV] at h; omega
          · simp only [blockEdges, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
              entryV, mid1, mid2, mid3, mid4, exitV] at h ⊢; omega
          · simp only [entryV, exitV] at h
            rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
            · omega
            · obtain rfl : j = k := by omega
              exact (hD.noInS i hij).elim
        · rintro (rfl | rfl | rfl)
          · exact .inl (.inr (by simp [capEdges]))
          · exact .inl (.inr (by simp [capEdges]))
          · exact .inr (.inl ⟨k, hk, .inl (by simp [blockEdges])⟩)
      · obtain ⟨u₁, u₂, hu₁, hu₂, hne, hiff⟩ := hD.inTwo k hk hks
        refine hdeg (mid1 k) (exitV u₁) (exitV u₂) (by unfold mid1; omega)
          (by unfold exitV; omega) (by unfold exitV; omega)
          (by unfold mid1 exitV; omega) (by unfold mid1 exitV; omega)
          (by unfold exitV; omega) (by rw [hv0]; unfold entryV mid1; omega)
          (by rw [hv0]; unfold entryV exitV; omega) (by rw [hv0]; unfold entryV exitV; omega)
          fun w => ?_
        rw [hv0, near_toCubic]
        constructor
        · rintro (h | ⟨k', _, h⟩ | ⟨i, j, hij, h⟩)
          · simp only [capEdges, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
              entryV, exitV] at h; omega
          · simp only [blockEdges, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
              entryV, mid1, mid2, mid3, mid4, exitV] at h ⊢; omega
          · rcases h with ⟨h1, _⟩ | ⟨rfl, h2⟩
            · simp only [entryV, exitV] at h1; omega
            · obtain rfl : j = k := by simp only [entryV] at h2; omega
              rcases (hiff i).mp hij with rfl | rfl
              · exact .inr (.inl rfl)
              · exact .inr (.inr rfl)
        · rintro (rfl | rfl | rfl)
          · exact .inr (.inl ⟨k, hk, .inl (by simp [blockEdges])⟩)
          · exact .inr (.inr ⟨u₁, k, (hiff u₁).mpr (.inl rfl), .inr ⟨rfl, rfl⟩⟩)
          · exact .inr (.inr ⟨u₂, k, (hiff u₂).mpr (.inr rfl), .inr ⟨rfl, rfl⟩⟩)
    · refine hdeg (entryV k) (mid2 k) (mid3 k) (by unfold entryV; omega)
        (by unfold mid2; omega) (by unfold mid3; omega)
        (by unfold entryV mid2; omega) (by unfold entryV mid3; omega) (by unfold mid2 mid3; omega)
        (by rw [hv0]; unfold mid1 entryV; omega) (by rw [hv0]; unfold mid1 mid2; omega)
        (by rw [hv0]; unfold mid1 mid3; omega) fun w => ?_
      rw [hv0, near_toCubic]
      constructor
      · rintro (h | ⟨k', _, h⟩ | ⟨i, j, _, h⟩)
        all_goals
          simp only [capEdges, blockEdges, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
            entryV, mid1, mid2, mid3, mid4, exitV] at h ⊢
          omega
      · rintro (rfl | rfl | rfl)
        · exact .inr (.inl ⟨k, hk, .inr (by simp [blockEdges])⟩)
        · exact .inr (.inl ⟨k, hk, .inl (by simp [blockEdges])⟩)
        · exact .inr (.inl ⟨k, hk, .inl (by simp [blockEdges])⟩)
    · refine hdeg (mid1 k) (mid3 k) (mid4 k) (by unfold mid1; omega)
        (by unfold mid3; omega) (by unfold mid4; omega)
        (by unfold mid1 mid3; omega) (by unfold mid1 mid4; omega) (by unfold mid3 mid4; omega)
        (by rw [hv0]; unfold mid2 mid1; omega) (by rw [hv0]; unfold mid2 mid3; omega)
        (by rw [hv0]; unfold mid2 mid4; omega) fun w => ?_
      rw [hv0, near_toCubic]
      constructor
      · rintro (h | ⟨k', _, h⟩ | ⟨i, j, _, h⟩)
        all_goals
          simp only [capEdges, blockEdges, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
            entryV, mid1, mid2, mid3, mid4, exitV] at h ⊢
          omega
      · rintro (rfl | rfl | rfl)
        · exact .inr (.inl ⟨k, hk, .inr (by simp [blockEdges])⟩)
        · exact .inr (.inl ⟨k, hk, .inl (by simp [blockEdges])⟩)
        · exact .inr (.inl ⟨k, hk, .inl (by simp [blockEdges])⟩)
    · refine hdeg (mid1 k) (mid2 k) (mid4 k) (by unfold mid1; omega)
        (by unfold mid2; omega) (by unfold mid4; omega)
        (by unfold mid1 mid2; omega) (by unfold mid1 mid4; omega) (by unfold mid2 mid4; omega)
        (by rw [hv0]; unfold mid3 mid1; omega) (by rw [hv0]; unfold mid3 mid2; omega)
        (by rw [hv0]; unfold mid3 mid4; omega) fun w => ?_
      rw [hv0, near_toCubic]
      constructor
      · rintro (h | ⟨k', _, h⟩ | ⟨i, j, _, h⟩)
        all_goals
          simp only [capEdges, blockEdges, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
            entryV, mid1, mid2, mid3, mid4, exitV] at h ⊢
          omega
      · rintro (rfl | rfl | rfl)
        · exact .inr (.inl ⟨k, hk, .inr (by simp [blockEdges])⟩)
        · exact .inr (.inl ⟨k, hk, .inr (by simp [blockEdges])⟩)
        · exact .inr (.inl ⟨k, hk, .inl (by simp [blockEdges])⟩)
    · refine hdeg (mid2 k) (mid3 k) (exitV k) (by unfold mid2; omega)
        (by unfold mid3; omega) (by unfold exitV; omega)
        (by unfold mid2 mid3; omega) (by unfold mid2 exitV; omega) (by unfold mid3 exitV; omega)
        (by rw [hv0]; unfold mid4 mid2; omega) (by rw [hv0]; unfold mid4 mid3; omega)
        (by rw [hv0]; unfold mid4 exitV; omega) fun w => ?_
      rw [hv0, near_toCubic]
      constructor
      · rintro (h | ⟨k', _, h⟩ | ⟨i, j, _, h⟩)
        all_goals
          simp only [capEdges, blockEdges, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
            entryV, mid1, mid2, mid3, mid4, exitV] at h ⊢
          omega
      · rintro (rfl | rfl | rfl)
        · exact .inr (.inl ⟨k, hk, .inr (by simp [blockEdges])⟩)
        · exact .inr (.inl ⟨k, hk, .inr (by simp [blockEdges])⟩)
        · exact .inr (.inl ⟨k, hk, .inl (by simp [blockEdges])⟩)
    · by_cases hkt : k = t
      · subst hkt
        refine hdeg 4 5 (mid4 k) (by omega) (by omega) (by unfold mid4; omega)
          (by omega) (by unfold mid4; omega) (by unfold mid4; omega)
          (by rw [hv0]; unfold exitV; omega) (by rw [hv0]; unfold exitV; omega)
          (by rw [hv0]; unfold exitV mid4; omega) fun w => ?_
        rw [hv0, near_toCubic]
        constructor
        · rintro (h | ⟨k', _, h⟩ | ⟨i, j, hij, h⟩)
          · simp only [capEdges, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
              entryV, exitV] at h; omega
          · simp only [blockEdges, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
              entryV, mid1, mid2, mid3, mid4, exitV] at h ⊢; omega
          · simp only [entryV, exitV] at h
            rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
            · obtain rfl : i = k := by omega
              exact (hD.noOutT j hij).elim
            · omega
        · rintro (rfl | rfl | rfl)
          · exact .inl (.inr (by simp [capEdges]))
          · exact .inl (.inr (by simp [capEdges]))
          · exact .inr (.inl ⟨k, hk, .inr (by simp [blockEdges])⟩)
      · obtain ⟨w₁, w₂, hw₁, hw₂, hne, hiff⟩ := hD.outTwo k hk hkt
        refine hdeg (mid4 k) (entryV w₁) (entryV w₂) (by unfold mid4; omega)
          (by unfold entryV; omega) (by unfold entryV; omega)
          (by unfold mid4 entryV; omega) (by unfold mid4 entryV; omega)
          (by unfold entryV; omega) (by rw [hv0]; unfold exitV mid4; omega)
          (by rw [hv0]; unfold exitV entryV; omega) (by rw [hv0]; unfold exitV entryV; omega)
          fun w => ?_
        rw [hv0, near_toCubic]
        constructor
        · rintro (h | ⟨k', _, h⟩ | ⟨i, j, hij, h⟩)
          · simp only [capEdges, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
              entryV, exitV] at h; omega
          · simp only [blockEdges, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
              entryV, mid1, mid2, mid3, mid4, exitV] at h ⊢; omega
          · rcases h with ⟨h1, rfl⟩ | ⟨_, h2⟩
            · obtain rfl : i = k := by simp only [exitV] at h1; omega
              rcases (hiff j).mp hij with rfl | rfl
              · exact .inr (.inl rfl)
              · exact .inr (.inr rfl)
            · simp only [entryV, exitV] at h2; omega
        · rintro (rfl | rfl | rfl)
          · exact .inr (.inl ⟨k, hk, .inr (by simp [blockEdges])⟩)
          · exact .inr (.inr ⟨k, w₁, (hiff w₁).mpr (.inl rfl), .inl ⟨rfl, rfl⟩⟩)
          · exact .inr (.inr ⟨k, w₂, (hiff w₂).mpr (.inr rfl), .inl ⟨rfl, rfl⟩⟩)

private def blockPath (v : ℕ) : List ℕ :=
  [entryV v, mid1 v, mid2 v, mid3 v, mid4 v, exitV v]

private theorem flatMap_blockPath_length (p : List ℕ) :
    (p.flatMap blockPath).length = 6 * p.length := by
  induction p with
  | nil => rfl
  | cons v p ih =>
    rw [List.flatMap_cons, List.length_append, ih, List.length_cons]
    simp only [blockPath, List.length_cons, List.length_nil]
    omega

public theorem toCubic_expand {s t n : ℕ} {es : Edges} (hD : CubicDigraph s t n es)
    {p : List ℕ} (hp : IsHamPath n es s t p) :
    HamiltonianPathUndirectedFeasible (toCubic s t n es) := by
  have hw := toCubic_wf hD
  let q : List ℕ := [1, 3, 2, 0] ++ (p.flatMap blockPath ++ [4, 6, 7, 5])
  have hl : q.length = 6 * n + 8 := by
    simp only [q, List.length_append, List.length_cons, List.length_nil,
      flatMap_blockPath_length, hp.2.1]
    omega
  have hm (v : ℕ) (hv : v < 6 * n + 8) : v ∈ q := by
    simp only [q, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap]
    by_cases hv8 : v < 8
    · omega
    · refine .inr (.inl ⟨(v - 8) / 6, mem_of_isHamPath hp (by omega), ?_⟩)
      simp only [blockPath, entryV, mid1, mid2, mid3, mid4, exitV, List.mem_cons,
        List.not_mem_nil, or_false]
      omega
  have hperm := ((List.nodup_range (n := 6 * n + 8)).subperm (l₂ := q)
    (fun _ hv => hm _ (List.mem_range.mp hv))).perm_of_length_le (by simp [hl])
  refine (feasible_iff hw).mpr ⟨q, hperm.nodup List.nodup_range, hl, hm, ?_⟩
  obtain ⟨l, rfl⟩ := List.head?_eq_some_iff.mp hp.2.2.2.1
  have hmid : (((s :: l).flatMap blockPath) ++ [4]).IsChain (near (toCubic s t n es).2) := by
    refine expand_blocks_chain (block := blockPath) (first := entryV) (last := exitV)
      (fun u hu => ?_) (fun u v huv => ?_) ?_ s l hp.2.2.1 hp.2.2.2.2.1 hp.2.2.2.2.2
    · refine ⟨?_, rfl, rfl⟩
      simp only [blockPath, List.isChain_cons_cons, List.isChain_singleton, and_true]
      exact ⟨near_toCubic.mpr (.inr (.inl ⟨u, hu, .inl (by simp [blockEdges])⟩)),
        near_toCubic.mpr (.inr (.inl ⟨u, hu, .inl (by simp [blockEdges])⟩)),
        near_toCubic.mpr (.inr (.inl ⟨u, hu, .inl (by simp [blockEdges])⟩)),
        near_toCubic.mpr (.inr (.inl ⟨u, hu, .inl (by simp [blockEdges])⟩)),
        near_toCubic.mpr (.inr (.inl ⟨u, hu, .inl (by simp [blockEdges])⟩))⟩
    · exact near_toCubic.mpr (.inr (.inr ⟨u, v, huv.1, .inl ⟨rfl, rfl⟩⟩))
    · exact near_toCubic.mpr (.inl (.inr (by simp [capEdges])))
  have hcap2 : ([6, 7, 5] : List ℕ).IsChain (near (toCubic s t n es).2) := by
    simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
    exact ⟨near_toCubic.mpr (.inl (.inl (by simp [capEdges]))),
      near_toCubic.mpr (.inl (.inr (by simp [capEdges])))⟩
  have hch : ((s :: l).flatMap blockPath ++ [4, 6, 7, 5]).IsChain (near (toCubic s t n es).2) := by
    rw [show ([4, 6, 7, 5] : List ℕ) = [4] ++ [6, 7, 5] from rfl, ← List.append_assoc]
    refine List.IsChain.append hmid hcap2 fun x hx y hy => ?_
    rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hx
    obtain rfl := Option.some.inj hx
    obtain rfl := Option.some.inj hy
    exact near_toCubic.mpr (.inl (.inl (by simp [capEdges])))
  simp only [q, List.cons_append, List.nil_append, List.flatMap_cons, blockPath,
    List.isChain_cons_cons] at hch ⊢
  refine ⟨near_toCubic.mpr (.inl (.inl (by simp [capEdges]))),
    near_toCubic.mpr (.inl (.inr (by simp [capEdges]))),
    near_toCubic.mpr (.inl (.inr (by simp [capEdges]))),
    near_toCubic.mpr (.inl (.inl (by simp [capEdges]))), hch⟩

-- Contracting a cubic Hamiltonian path back to a directed `(s, t)`-Hamiltonian path

private theorem mid1_near {s t n k w : ℕ} {es : Edges}
    (h : near (toCubic s t n es).2 (mid1 k) w) :
    w = entryV k ∨ w = mid2 k ∨ w = mid3 k := by
  rw [near_toCubic] at h
  rcases h with h | ⟨k', _, h⟩ | ⟨i, j, _, h⟩
  all_goals
    simp only [capEdges, blockEdges, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
      entryV, mid1, mid2, mid3, mid4, exitV] at h ⊢
    omega

private theorem mid2_near {s t n k w : ℕ} {es : Edges}
    (h : near (toCubic s t n es).2 (mid2 k) w) :
    w = mid1 k ∨ w = mid3 k ∨ w = mid4 k := by
  rw [near_toCubic] at h
  rcases h with h | ⟨k', _, h⟩ | ⟨i, j, _, h⟩
  all_goals
    simp only [capEdges, blockEdges, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
      entryV, mid1, mid2, mid3, mid4, exitV] at h ⊢
    omega

private theorem mid3_near {s t n k w : ℕ} {es : Edges}
    (h : near (toCubic s t n es).2 (mid3 k) w) :
    w = mid1 k ∨ w = mid2 k ∨ w = mid4 k := by
  rw [near_toCubic] at h
  rcases h with h | ⟨k', _, h⟩ | ⟨i, j, _, h⟩
  all_goals
    simp only [capEdges, blockEdges, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
      entryV, mid1, mid2, mid3, mid4, exitV] at h ⊢
    omega

private theorem mid4_near {s t n k w : ℕ} {es : Edges}
    (h : near (toCubic s t n es).2 (mid4 k) w) :
    w = mid2 k ∨ w = mid3 k ∨ w = exitV k := by
  rw [near_toCubic] at h
  rcases h with h | ⟨k', _, h⟩ | ⟨i, j, _, h⟩
  all_goals
    simp only [capEdges, blockEdges, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
      entryV, mid1, mid2, mid3, mid4, exitV] at h ⊢
    omega

private theorem exitV_near {s t n k w : ℕ} {es : Edges}
    (h : near (toCubic s t n es).2 (exitV k) w) (hne : w ≠ mid4 k) :
    ((w = 4 ∨ w = 5) ∧ k = t) ∨ ∃ j, (k, j) ∈ es ∧ w = entryV j := by
  rw [near_toCubic] at h
  rcases h with h | ⟨k', _, h⟩ | ⟨i, j, hij, h⟩
  · simp only [capEdges, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
      entryV, exitV] at h
    exact .inl (by omega)
  · simp only [blockEdges, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
      entryV, mid1, mid2, mid3, mid4, exitV] at h hne
    omega
  · simp only [entryV, exitV] at h
    rcases h with ⟨h1, rfl⟩ | ⟨_, h2⟩
    · obtain rfl : i = k := by omega
      exact .inr ⟨j, hij, rfl⟩
    · omega

-- For any internal diamond `{mid1 k, mid2 k, mid3 k, mid4 k}`, `entryV k` and `mid1 k` are adjacent
-- along the path.
private theorem entry_mid1_adj {q : List ℕ} {s t n k : ℕ} {es : Edges}
    (hd : q.Nodup) (ha : q.IsChain (near (toCubic s t n es).2))
    (hm : ∀ v < 6 * n + 8, v ∈ q) (hk : k < n)
    (hint : ∀ v, v = mid1 k ∨ v = mid2 k ∨ v = mid3 k ∨ v = mid4 k →
      q.head? ≠ some v ∧ q.getLast? ≠ some v) :
    [entryV k, mid1 k] <:+: q ∨ [mid1 k, entryV k] <:+: q := by
  by_contra hno
  push Not at hno
  have h1 := neighbours hd ha (hm (mid1 k) (by unfold mid1; omega))
    (hint _ (.inl rfl)).1 (hint _ (.inl rfl)).2
  obtain ⟨x1, y1, hx1, hy1, hxy1, ax1, ay1⟩ := h1
  have hne1x : x1 ≠ entryV k := fun h => hno.1 (h ▸ hx1)
  have hne1y : y1 ≠ entryV k := fun h => hno.2 (h ▸ hy1)
  have hx1' : x1 = mid2 k ∨ x1 = mid3 k := (mid1_near ax1).resolve_left hne1x
  have hy1' : y1 = mid2 k ∨ y1 = mid3 k := (mid1_near ay1).resolve_left hne1y
  have h2 := neighbours hd ha (hm (mid2 k) (by unfold mid2; omega))
    (hint _ (.inr (.inl rfl))).1 (hint _ (.inr (.inl rfl))).2
  have h3 := neighbours hd ha (hm (mid3 k) (by unfold mid3; omega))
    (hint _ (.inr (.inr (.inl rfl)))).1 (hint _ (.inr (.inr (.inl rfl)))).2
  obtain ⟨x2, y2, hx2, hy2, hxy2, ax2, ay2⟩ := h2
  obtain ⟨x3, y3, hx3, hy3, hxy3, ax3, ay3⟩ := h3
  rcases hx1' with rfl | rfl <;> rcases hy1' with rfl | rfl
  · exact hxy1 rfl
  · -- `[mid2 k, mid1 k]` and `[mid1 k, mid3 k]` are in `q`.
    obtain rfl : y2 = mid1 k := pair_infix_right_unique hd hy2 hx1
    obtain rfl : x3 = mid1 k := pair_infix_left_unique hd hx3 hy1
    rcases (mid2_near ax2).resolve_left (fun h => hxy2 h) with rfl | rfl
    · exact not_cycle3 hd hx2 hx1 hy1
    · rcases (mid3_near ay3).resolve_left (fun h => hxy3 h.symm) with rfl | rfl
      · exact not_cycle3 hd hx1 hy1 hy3
      · exact not_cycle4 hd hx2 hx1 hy1 hy3
  · -- `[mid3 k, mid1 k]` and `[mid1 k, mid2 k]` are in `q`.
    obtain rfl : x2 = mid1 k := pair_infix_left_unique hd hx2 hy1
    obtain rfl : y3 = mid1 k := pair_infix_right_unique hd hy3 hx1
    rcases (mid2_near ay2).resolve_left (fun h => hxy2 h.symm) with rfl | rfl
    · exact not_cycle3 hd hx1 hy1 hy2
    · rcases (mid3_near ax3).resolve_left (fun h => hxy3 h) with rfl | rfl
      · exact not_cycle3 hd hx3 hx1 hy1
      · exact not_cycle4 hd hx3 hx1 hy1 hy2
  · exact hxy1 rfl

-- Once the path steps `[entryV k, mid1 k]`, it must traverse the entire 6-vertex block of `k`.
private theorem diamond_step {q : List ℕ} {s t n k : ℕ} {es : Edges}
    (hd : q.Nodup) (ha : q.IsChain (near (toCubic s t n es).2))
    (hm : ∀ v < 6 * n + 8, v ∈ q) (hk : k < n)
    (hint : ∀ v, v = mid1 k ∨ v = mid2 k ∨ v = mid3 k ∨ v = mid4 k →
      q.head? ≠ some v ∧ q.getLast? ≠ some v)
    (hstep : [entryV k, mid1 k] <:+: q) :
    ([mid1 k, mid2 k] <:+: q ∧ [mid2 k, mid3 k] <:+: q ∧
        [mid3 k, mid4 k] <:+: q ∧ [mid4 k, exitV k] <:+: q) ∨
    ([mid1 k, mid3 k] <:+: q ∧ [mid3 k, mid2 k] <:+: q ∧
        [mid2 k, mid4 k] <:+: q ∧ [mid4 k, exitV k] <:+: q) := by
  obtain ⟨y1, hy1⟩ := exists_pair_infix_right (hm (mid1 k) (by unfold mid1; omega))
    (hint _ (.inl rfl)).2
  have ay1 := List.isChain_pair.mp (ha.infix hy1)
  have hne1 : y1 ≠ entryV k := fun h => not_pair_infix_swap hd hstep (h ▸ hy1)
  rcases (mid1_near ay1).resolve_left hne1 with rfl | rfl
  · left
    obtain ⟨y2, hy2⟩ := exists_pair_infix_right (hm (mid2 k) (by unfold mid2; omega))
      (hint _ (.inr (.inl rfl))).2
    have ay2 := List.isChain_pair.mp (ha.infix hy2)
    have hne2 : y2 ≠ mid1 k := fun h => not_pair_infix_swap hd hy1 (h ▸ hy2)
    rcases (mid2_near ay2).resolve_left hne2 with rfl | rfl
    · obtain ⟨y3, hy3⟩ := exists_pair_infix_right (hm (mid3 k) (by unfold mid3; omega))
        (hint _ (.inr (.inr (.inl rfl)))).2
      have ay3 := List.isChain_pair.mp (ha.infix hy3)
      have hne31 : y3 ≠ mid1 k := fun h => not_cycle3 hd hy1 hy2 (h ▸ hy3)
      have hne32 : y3 ≠ mid2 k := fun h => not_pair_infix_swap hd hy2 (h ▸ hy3)
      obtain rfl : y3 = mid4 k := ((mid3_near ay3).resolve_left hne31).resolve_left hne32
      obtain ⟨y4, hy4⟩ := exists_pair_infix_right (hm (mid4 k) (by unfold mid4; omega))
        (hint _ (.inr (.inr (.inr rfl)))).2
      have ay4 := List.isChain_pair.mp (ha.infix hy4)
      have hne42 : y4 ≠ mid2 k := fun h => not_cycle3 hd hy2 hy3 (h ▸ hy4)
      have hne43 : y4 ≠ mid3 k := fun h => not_pair_infix_swap hd hy3 (h ▸ hy4)
      obtain rfl : y4 = exitV k := ((mid4_near ay4).resolve_left hne42).resolve_left hne43
      exact ⟨hy1, hy2, hy3, hy4⟩
    · -- `mid2 k → mid4 k` leaves `mid3 k` with at most one available path neighbour (`mid4 k`).
      exfalso
      obtain ⟨x3, y3, hx3, hy3, hxy3, ax3, ay3⟩ := neighbours hd ha
        (hm (mid3 k) (by unfold mid3; omega))
        (hint _ (.inr (.inr (.inl rfl)))).1 (hint _ (.inr (.inr (.inl rfl)))).2
      have no1 {u : ℕ} (h : [u, mid3 k] <:+: q ∨ [mid3 k, u] <:+: q) (hu : u = mid1 k) : False := by
        subst hu
        rcases h with h | h
        · have := pair_infix_right_unique hd hy1 h; unfold mid2 mid3 at this; omega
        · have := pair_infix_left_unique hd hstep h; unfold entryV mid3 at this; omega
      have no2 {u : ℕ} (h : [u, mid3 k] <:+: q ∨ [mid3 k, u] <:+: q) (hu : u = mid2 k) : False := by
        subst hu
        rcases h with h | h
        · have := pair_infix_right_unique hd hy2 h; unfold mid4 mid3 at this; omega
        · have := pair_infix_left_unique hd hy1 h; unfold mid1 mid3 at this; omega
      have hx4 : x3 = mid4 k :=
        ((mid3_near ax3).resolve_left (no1 (.inl hx3))).resolve_left (no2 (.inl hx3))
      have hy4 : y3 = mid4 k :=
        ((mid3_near ay3).resolve_left (no1 (.inr hy3))).resolve_left (no2 (.inr hy3))
      exact hxy3 (hx4.trans hy4.symm)
  · right
    obtain ⟨y3, hy3⟩ := exists_pair_infix_right (hm (mid3 k) (by unfold mid3; omega))
      (hint _ (.inr (.inr (.inl rfl)))).2
    have ay3 := List.isChain_pair.mp (ha.infix hy3)
    have hne3 : y3 ≠ mid1 k := fun h => not_pair_infix_swap hd hy1 (h ▸ hy3)
    rcases (mid3_near ay3).resolve_left hne3 with rfl | rfl
    · obtain ⟨y2, hy2⟩ := exists_pair_infix_right (hm (mid2 k) (by unfold mid2; omega))
        (hint _ (.inr (.inl rfl))).2
      have ay2 := List.isChain_pair.mp (ha.infix hy2)
      have hne21 : y2 ≠ mid1 k := fun h => not_cycle3 hd hy1 hy3 (h ▸ hy2)
      have hne23 : y2 ≠ mid3 k := fun h => not_pair_infix_swap hd hy3 (h ▸ hy2)
      obtain rfl : y2 = mid4 k := ((mid2_near ay2).resolve_left hne21).resolve_left hne23
      obtain ⟨y4, hy4⟩ := exists_pair_infix_right (hm (mid4 k) (by unfold mid4; omega))
        (hint _ (.inr (.inr (.inr rfl)))).2
      have ay4 := List.isChain_pair.mp (ha.infix hy4)
      have hne42 : y4 ≠ mid2 k := fun h => not_pair_infix_swap hd hy2 (h ▸ hy4)
      have hne43 : y4 ≠ mid3 k := fun h => not_cycle3 hd hy3 hy2 (h ▸ hy4)
      obtain rfl : y4 = exitV k := ((mid4_near ay4).resolve_left hne42).resolve_left hne43
      exact ⟨hy1, hy3, hy2, hy4⟩
    · exfalso
      obtain ⟨x2, y2, hx2, hy2, hxy2, ax2, ay2⟩ := neighbours hd ha
        (hm (mid2 k) (by unfold mid2; omega))
        (hint _ (.inr (.inl rfl))).1 (hint _ (.inr (.inl rfl))).2
      have no1 {u : ℕ} (h : [u, mid2 k] <:+: q ∨ [mid2 k, u] <:+: q) (hu : u = mid1 k) : False := by
        subst hu
        rcases h with h | h
        · have := pair_infix_right_unique hd hy1 h; unfold mid3 mid2 at this; omega
        · have := pair_infix_left_unique hd hstep h; unfold entryV mid2 at this; omega
      have no3 {u : ℕ} (h : [u, mid2 k] <:+: q ∨ [mid2 k, u] <:+: q) (hu : u = mid3 k) : False := by
        subst hu
        rcases h with h | h
        · have := pair_infix_right_unique hd hy3 h; unfold mid4 mid2 at this; omega
        · have := pair_infix_left_unique hd hy1 h; unfold mid1 mid2 at this; omega
      have hx4 : x2 = mid4 k :=
        ((mid2_near ax2).resolve_left (no1 (.inl hx2))).resolve_left (no3 (.inl hx2))
      have hy4 : y2 = mid4 k :=
        ((mid2_near ay2).resolve_left (no1 (.inr hy2))).resolve_left (no3 (.inr hy2))
      exact hxy2 (hx4.trans hy4.symm)

private theorem peel_blocks {q : List ℕ} {s t n : ℕ} {es : Edges} (hD : CubicDigraph s t n es)
    (hd : q.Nodup) (ha : q.IsChain (near (toCubic s t n es).2))
    (hm : ∀ v < 6 * n + 8, v ∈ q)
    (hhead : ∃ h, q.head? = some h ∧ (h < 4 ∨ h = entryV s))
    (hlast : ∃ l, q.getLast? = some l ∧ ((4 ≤ l ∧ l < 8) ∨ l = exitV t))
    (k : ℕ) (i : ℕ) (rest : List ℕ) (hk : rest.length ≤ k) (hi : i < n)
    (hsuf : entryV i :: rest <:+ q) (hstep : [entryV i, mid1 i] <:+: q) :
    ∃ r : List ℕ, ∃ post : List ℕ,
      (entryV i :: rest).length = 6 * r.length + post.length ∧
      exitV t :: post <:+ q ∧
      (∀ u ∈ r, entryV u ∈ entryV i :: rest) ∧
      r.Nodup ∧ r.head? = some i ∧ r.getLast? = some t ∧
      (∀ u ∈ r, u < n) ∧ r.IsChain (Path.arc n es) := by
  induction k using Nat.strong_induction_on generalizing i rest with
  | ind k ih =>
    obtain ⟨h0, hh0, hh0P⟩ := hhead
    obtain ⟨l0, hl0, hl0P⟩ := hlast
    have hint (v : ℕ) (hv : v = mid1 i ∨ v = mid2 i ∨ v = mid3 i ∨ v = mid4 i) :
        q.head? ≠ some v ∧ q.getLast? ≠ some v := by
      rw [hh0, hl0]
      simp only [ne_eq, Option.some.injEq]
      simp only [entryV, mid1, mid2, mid3, mid4, exitV] at hv hh0P hl0P
      constructor <;> omega
    have hdiam := diamond_step hd ha hm hi hint hstep
    have peel_next {u w : ℕ} {l : List ℕ} (hs : u :: l <:+ q) (huw : [u, w] <:+: q) :
        ∃ l', l = w :: l' ∧ w :: l' <:+ q := by
      cases l with
      | nil =>
        have hgl : q.getLast? = some u := by
          obtain ⟨pre, rfl⟩ := hs
          simp
        obtain ⟨j, hj, hu1, _⟩ := pair_infix_mem_idx huw
        rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hgl
        have heq : q[q.length - 1]'(by omega) = q[j]'(by omega) :=
          (Option.some.inj hgl).trans hu1.symm
        have := hd.getElem_inj_iff.mp heq
        omega
      | cons z l' =>
        have huz : [u, z] <:+: q :=
          (show [u, z] <:+: u :: z :: l' from ⟨[], l', rfl⟩).trans hs.isInfix
        obtain rfl := pair_infix_right_unique hd huz huw
        exact ⟨l', rfl, (show z :: l' <:+ u :: z :: l' from ⟨[u], rfl⟩).trans hs⟩
    obtain ⟨r1, rfl, hs1⟩ := peel_next hsuf hstep
    have ⟨r5, hlen5, hs5, hsub5, h_m4_ex⟩ :
        ∃ r5 : List ℕ, (entryV i :: mid1 i :: r1).length = 6 + r5.length ∧
          exitV i :: r5 <:+ q ∧ (∀ x ∈ r5, x ∈ r1) ∧ [mid4 i, exitV i] <:+: q := by
      rcases hdiam with ⟨h12, h23, h34, h4e⟩ | ⟨h13, h32, h24, h4e⟩
      · obtain ⟨r2, rfl, hs2⟩ := peel_next hs1 h12
        obtain ⟨r3, rfl, hs3⟩ := peel_next hs2 h23
        obtain ⟨r4, rfl, hs4⟩ := peel_next hs3 h34
        obtain ⟨r5, rfl, hs5⟩ := peel_next hs4 h4e
        exact ⟨r5, by simp; omega, hs5, fun x hx => by simp [hx], h4e⟩
      · obtain ⟨r2, rfl, hs2⟩ := peel_next hs1 h13
        obtain ⟨r3, rfl, hs3⟩ := peel_next hs2 h32
        obtain ⟨r4, rfl, hs4⟩ := peel_next hs3 h24
        obtain ⟨r5, rfl, hs5⟩ := peel_next hs4 h4e
        exact ⟨r5, by simp; omega, hs5, fun x hx => by simp [hx], h4e⟩
    by_cases hit : i = t
    · subst hit
      exact ⟨[i], r5, by simpa using hlen5, hs5, fun u hu => by simp at hu; simp [hu],
        List.nodup_singleton _, rfl, rfl, by simpa using hi, by simp⟩
    · cases r5 with
      | nil =>
        have hgl : q.getLast? = some (exitV i) := by
          obtain ⟨pre, rfl⟩ := hs5
          simp
        rw [hl0] at hgl
        have heq := Option.some.inj hgl
        simp only [exitV] at heq hl0P
        omega
      | cons w r6 =>
        have hew : [exitV i, w] <:+: q :=
          (show [exitV i, w] <:+: exitV i :: w :: r6 from ⟨[], r6, rfl⟩).trans hs5.isInfix
        have hne4 : w ≠ mid4 i := fun h => not_pair_infix_swap hd h_m4_ex (h ▸ hew)
        rcases exitV_near (List.isChain_pair.mp (ha.infix hew)) hne4 with ⟨_, rfl⟩ | ⟨j, hij, rfl⟩
        · exact (hit rfl).elim
        · have hj : j < n := (hD.bounds _ hij).2.1
          have hs6 : entryV j :: r6 <:+ q :=
            (show entryV j :: r6 <:+ exitV i :: entryV j :: r6 from ⟨[exitV i], rfl⟩).trans hs5
          have hintJ (v : ℕ) (hv : v = mid1 j ∨ v = mid2 j ∨ v = mid3 j ∨ v = mid4 j) :
              q.head? ≠ some v ∧ q.getLast? ≠ some v := by
            rw [hh0, hl0]
            simp only [ne_eq, Option.some.injEq]
            simp only [entryV, mid1, mid2, mid3, mid4, exitV] at hv hh0P hl0P
            constructor <;> omega
          have hstepJ : [entryV j, mid1 j] <:+: q := by
            rcases entry_mid1_adj hd ha hm hj hintJ with h | h
            · exact h
            · have := pair_infix_left_unique hd hew h
              unfold exitV mid1 at this
              omega
          have hlt6 : r6.length < k := by
            simp only [List.length_cons] at hk hlen5
            omega
          obtain ⟨r, post, hrlen, hpost, hrmem, hrnd, hrhead, hrlast, hrb, hrch⟩ :=
            ih r6.length hlt6 j r6 le_rfl hj hs6 hstepJ
          have hni : i ∉ r := by
            intro hir
            have hmem : entryV i ∈ entryV j :: r6 := hrmem i hir
            have hmem1 : entryV i ∈ r1 := hsub5 _ hmem
            have hnod := (List.nodup_cons.mp (hsuf.nodup hd)).1
            exact hnod (List.mem_cons_of_mem _ hmem1)
          refine ⟨i :: r, post, by simp only [List.length_cons] at hrlen hlen5 ⊢; omega,
            hpost, fun u hu => ?_, List.nodup_cons.mpr ⟨hni, hrnd⟩, rfl,
            by obtain ⟨u, rfl⟩ := List.head?_eq_some_iff.mp hrhead; exact hrlast,
            by simpa using And.intro hi hrb,
            by obtain ⟨u, rfl⟩ := List.head?_eq_some_iff.mp hrhead
               exact List.isChain_cons_cons.mpr ⟨⟨hij, hi, hj⟩, hrch⟩⟩
          rcases List.mem_cons.mp hu with rfl | hur
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hsub5 _ (hrmem u hur)))

public theorem toCubic_contract {s t n : ℕ} {es : Edges} (hD : CubicDigraph s t n es)
    (hf : HamiltonianPathUndirectedFeasible (toCubic s t n es)) :
    ∃ p, IsHamPath n es s t p := by
  have hw := toCubic_wf hD
  obtain ⟨p, hd, hl, hm, ha⟩ := (feasible_iff hw).mp hf
  change p.length = 6 * n + 8 at hl
  change ∀ v < 6 * n + 8, v ∈ p at hm
  let inS (v : ℕ) : Bool := decide (v < 4 ∨ v = entryV s)
  let inT (v : ℕ) : Bool := decide ((4 ≤ v ∧ v < 8) ∨ v = exitV t)
  have hbrS (x y : ℕ) (hxy : near (toCubic s t n es).2 x y) (hx : inS x = true)
      (hy : inS y = false) : x = entryV s ∧ y = mid1 s := by
    have hx' : x < 4 ∨ x = entryV s := by simpa [inS] using hx
    have hy' : ¬ (y < 4 ∨ y = entryV s) := by simpa [inS] using hy
    simp only [entryV] at hx' hy'
    rw [near_toCubic] at hxy
    rcases hxy with h | ⟨k, _, h⟩ | ⟨i, j, hij, h⟩
    · simp only [capEdges, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
        entryV, mid1, exitV] at h ⊢; omega
    · simp only [blockEdges, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
        entryV, mid1, mid2, mid3, mid4, exitV] at h ⊢; omega
    · simp only [entryV, exitV, mid1] at h ⊢
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · omega
      · obtain rfl : j = s := by omega
        exact (hD.noInS i hij).elim
  have hbrT (x y : ℕ) (hxy : near (toCubic s t n es).2 x y) (hx : inT x = true)
      (hy : inT y = false) : x = exitV t ∧ y = mid4 t := by
    have hx' : (4 ≤ x ∧ x < 8) ∨ x = exitV t := by simpa [inT] using hx
    have hy' : ¬ ((4 ≤ y ∧ y < 8) ∨ y = exitV t) := by simpa [inT] using hy
    simp only [exitV] at hx' hy'
    rw [near_toCubic] at hxy
    rcases hxy with h | ⟨k, _, h⟩ | ⟨i, j, hij, h⟩
    · simp only [capEdges, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
        entryV, mid4, exitV] at h ⊢; omega
    · simp only [blockEdges, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
        entryV, mid1, mid2, mid3, mid4, exitV] at h ⊢; omega
    · simp only [entryV, exitV, mid4] at h ⊢
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · obtain rfl : i = t := by omega
        exact (hD.noOutT j hij).elim
      · omega
  obtain ⟨h, l, hh, hl', hSends⟩ := unique_bridge_ends inS hd ha
    ⟨0, hm 0 (by omega), by simp [inS]⟩ ⟨4, hm 4 (by omega), by simp [inS, entryV]⟩ hbrS
  obtain ⟨h', l', hh', hl'', hTends⟩ := unique_bridge_ends inT hd ha
    ⟨4, hm 4 (by omega), by simp [inT]⟩ ⟨0, hm 0 (by omega), by simp [inT, exitV]⟩ hbrT
  obtain rfl := Option.some.inj (hh.symm.trans hh')
  obtain rfl := Option.some.inj (hl'.symm.trans hl'')
  have hdisj (v : ℕ) : ¬ (inS v = true ∧ inT v = true) := by
    rintro ⟨h1, h2⟩
    have h1' : v < 4 ∨ v = entryV s := by simpa [inS] using h1
    have h2' : (4 ≤ v ∧ v < 8) ∨ v = exitV t := by simpa [inT] using h2
    simp only [entryV, exitV] at h1' h2'; omega
  obtain ⟨q, hdq, hlq, hmq, haq, hqhead, hqlast⟩ :
      ∃ q : List ℕ, q.Nodup ∧ q.length = 6 * n + 8 ∧ (∀ v < 6 * n + 8, v ∈ q) ∧
        q.IsChain (near (toCubic s t n es).2) ∧
        (∃ h0, q.head? = some h0 ∧ (h0 < 4 ∨ h0 = entryV s)) ∧
        (∃ l0, q.getLast? = some l0 ∧ ((4 ≤ l0 ∧ l0 < 8) ∨ l0 = exitV t)) := by
    rcases hSends with ⟨hSh, hSl⟩ | ⟨hSh, hSl⟩
    · have hTl : inT l = true := (hTends.resolve_left fun ht => hdisj h ⟨hSh, ht.1⟩).2
      exact ⟨p, hd, hl, hm, ha, ⟨h, hh, by simpa [inS] using hSh⟩,
        ⟨l, hl', by simpa [inT] using hTl⟩⟩
    · have hTh : inT h = true := (hTends.resolve_right fun ht => hdisj l ⟨hSl, ht.2⟩).1
      refine ⟨p.reverse, by simpa, by simpa, fun v hv => List.mem_reverse.mpr (hm v hv),
        List.isChain_reverse.mpr (ha.imp fun _ _ h => near_symm h),
        ⟨l, by simpa [List.head?_reverse], by simpa [inS] using hSl⟩,
        ⟨h, by simpa [List.getLast?_reverse], by simpa [inT] using hTh⟩⟩
  obtain ⟨h0, hh0, hh0P⟩ := hqhead
  obtain ⟨l0, hl0, hl0P⟩ := hqlast
  have hcrossS : [entryV s, mid1 s] <:+: q := by
    have hSl0 : inS l0 = false := decide_eq_false (by
      simp only [entryV, exitV] at hl0P ⊢; omega)
    obtain ⟨x, y, hxy, hx, hy⟩ := chain_cross inS hh0 hl0 (by simp [inS, hh0P]) hSl0
    obtain ⟨rfl, rfl⟩ := hbrS x y (List.isChain_pair.mp (haq.infix hxy)) hx hy
    exact hxy
  have hcrossT : [mid4 t, exitV t] <:+: q := by
    have hTh0 : inT h0 = false := decide_eq_false (by
      simp only [entryV, exitV] at hh0P ⊢; omega)
    have hTl0 : inT l0 = true := decide_eq_true hl0P
    obtain ⟨x, y, hxy, hx, hy⟩ := chain_cross (fun v => !inT v) hh0 hl0
      (by simp [hTh0]) (by simp [hTl0])
    obtain ⟨rfl, rfl⟩ := hbrT y x (near_symm (List.isChain_pair.mp (haq.infix hxy)))
      (by simpa using hy) (by simpa using hx)
    exact hxy
  obtain ⟨pre, rest, hqeq⟩ : ∃ pre rest, q = pre ++ entryV s :: rest := by
    obtain ⟨l₁, l₂, heq⟩ := hcrossS
    exact ⟨l₁, mid1 s :: l₂, by simpa using heq.symm⟩
  have hsuf : entryV s :: rest <:+ q := ⟨pre, hqeq.symm⟩
  obtain ⟨r, post, hrlen, hpost, -, hrnd, hrhead, hrlast, hrb, hrch⟩ :=
    peel_blocks hD hdq haq hmq ⟨h0, hh0, hh0P⟩ ⟨l0, hl0, hl0P⟩
      rest.length s rest le_rfl hD.hs hsuf hcrossS
  have hpre_sub : ∀ x ∈ pre, x < 4 := by
    intro x hx
    by_contra hge
    have hnx : inS x = false := by
      simp only [inS, decide_eq_false_iff_not]
      rintro (h4 | hes)
      · omega
      · subst hes
        have hnd := hqeq ▸ hdq
        exact (List.nodup_append.mp hnd).2.2 (entryV s) hx (entryV s) List.mem_cons_self rfl
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    let sub := (pre.drop j) ++ [entryV s]
    have hsub : sub <:+: q := by
      refine ⟨pre.take j, rest, ?_⟩
      rw [hqeq]
      simp only [sub, List.append_assoc, List.cons_append, List.nil_append]
      rw [← List.append_assoc, List.take_append_drop]
    have hsh : sub.head? = some pre[j] := by
      have hne : pre.drop j ≠ [] := by simp; omega
      rw [List.head?_append_of_ne_nil _ hne, List.head?_eq_getElem?,
        List.getElem?_eq_getElem (by simp; omega)]
      simp
    have hsl : sub.getLast? = some (entryV s) := by simp [sub]
    obtain ⟨u, v, huv, hu, hv⟩ := chain_cross (fun z => !inS z) hsh hsl
      (by simp [hnx]) (by simp [inS])
    obtain ⟨rfl, rfl⟩ := hbrS v u (near_symm (List.isChain_pair.mp (haq.infix (huv.trans hsub))))
      (by simpa using hv) (by simpa using hu)
    exact not_pair_infix_swap hdq hcrossS (huv.trans hsub)
  have hpre_le : pre.length ≤ 4 := by
    have hnd : pre.Nodup := (List.nodup_append.mp (hqeq ▸ hdq)).1
    have hsp := hnd.subperm (l₂ := List.range 4) fun x hx => List.mem_range.mpr (hpre_sub x hx)
    simpa using hsp.length_le
  obtain ⟨preT, hqT⟩ := hpost
  have hpost_sub : ∀ x ∈ post, 4 ≤ x ∧ x < 8 := by
    intro x hx
    by_contra hnot
    have hnx : inT x = false := by
      simp only [inT, decide_eq_false_iff_not]
      rintro (h48 | het)
      · exact hnot h48
      · subst het
        have hnd := (List.nodup_append.mp (hqT ▸ hdq)).2.1
        exact (List.nodup_cons.mp hnd).1 hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    let sub := exitV t :: post.take (j + 1)
    have hsub : sub <:+: q := by
      refine ⟨preT, post.drop (j + 1), ?_⟩
      rw [← hqT]
      simp only [sub, List.append_assoc, List.cons_append]
      rw [List.take_append_drop]
    have hsh : sub.head? = some (exitV t) := rfl
    have hsl : sub.getLast? = some post[j] := by
      rw [List.getLast?_eq_getElem?]
      have hlen : sub.length = j + 2 := by
        simp [sub, Nat.min_eq_left (Nat.succ_le_of_lt hj)]
      rw [hlen, List.getElem?_eq_getElem (by omega)]
      simp [sub]
    obtain ⟨u, v, huv, hu, hv⟩ := chain_cross inT hsh hsl (by simp [inT]) hnx
    obtain ⟨rfl, rfl⟩ := hbrT u v (List.isChain_pair.mp (haq.infix (huv.trans hsub))) hu hv
    exact not_pair_infix_swap hdq hcrossT (huv.trans hsub)
  have hpost_le : post.length ≤ 4 := by
    have hnd : post.Nodup := (List.nodup_cons.mp (List.nodup_append.mp (hqT ▸ hdq)).2.1).2
    have hsp := hnd.subperm (l₂ := List.range' 4 4) fun x hx => by
      have ⟨h1, h2⟩ := hpost_sub x hx
      rw [List.mem_range']; exact ⟨x - 4, by omega, by omega⟩
    simpa using hsp.length_le
  have hqlen' : q.length = pre.length + (entryV s :: rest).length := by
    rw [hqeq, List.length_append]
  have hr_ge : n ≤ r.length := by omega
  have hr_le : r.length ≤ n := by
    have hsp := hrnd.subperm (l₂ := List.range n) fun u hu => List.mem_range.mpr (hrb u hu)
    simpa using hsp.length_le
  exact ⟨r, hrnd, le_antisymm hr_le hr_ge, hrb, hrhead, hrlast, hrch⟩

-- From nonempty 3-CNF formulas to (2, 2)-regular `(s, t)`-digraphs

@[expose] public def countPrefix (P : ℕ → Bool) (n : ℕ) : ℕ :=
  ((List.range n).filter fun k => (List.range (k + 1)).all P).length

private theorem countPrefix_spec (P : ℕ → Bool) (n : ℕ) :
    countPrefix P n ≤ n ∧ (∀ i < countPrefix P n, P i = true) ∧
      (countPrefix P n < n → P (countPrefix P n) = false) := by
  induction n with
  | zero => simp [countPrefix]
  | succ n ih =>
    obtain ⟨hle, hall, hstop⟩ := ih
    have hstep : countPrefix P (n + 1) =
        countPrefix P n + if (List.range (n + 1)).all P then 1 else 0 := by
      simp only [countPrefix, List.range_succ, List.filter_append, List.length_append,
        List.filter_cons, List.filter_nil]
      split <;> simp
    rw [hstep]
    by_cases ha : (List.range (n + 1)).all P = true
    · simp only [ha, ↓reduceIte]
      have halln : ∀ i ≤ n, P i = true := by
        intro i hi
        exact List.all_eq_true.mp ha i (List.mem_range.mpr (by omega))
      have heq : countPrefix P n = n := by
        by_contra hne
        have hlt : countPrefix P n < n := by omega
        have := hstop hlt
        have := halln (countPrefix P n) (by omega)
        simp_all
      refine ⟨by omega, fun i hi => halln i (by omega), fun h => by omega⟩
    · have haf : (List.range (n + 1)).all P = false := Bool.eq_false_iff.mpr ha
      simp only [haf, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      refine ⟨by omega, hall, fun hlt => ?_⟩
      by_cases hlt' : countPrefix P n < n
      · exact hstop hlt'
      · have heq : countPrefix P n = n := by omega
        rw [heq]
        by_contra hpn
        have hpnt : P n = true := Bool.eq_true_of_not_eq_false hpn
        apply ha
        apply List.all_eq_true.mpr
        intro i hi
        rw [List.mem_range] at hi
        by_cases hin : i < n
        · exact hall i (by omega)
        · have : i = n := by omega
          exact this ▸ hpnt

@[expose] public def litVar (L : List (ℕ × Bool)) (r : ℕ) : ℕ := (L.getD r (0, false)).1
@[expose] public def litPol (L : List (ℕ × Bool)) (r : ℕ) : Bool := (L.getD r (0, false)).2

@[expose] public def isFirst (L : List (ℕ × Bool)) (r : ℕ) : Bool :=
  (List.range r).all fun r' => decide (litVar L r' ≠ litVar L r)

@[expose] public def varIdx (L : List (ℕ × Bool)) (r : ℕ) : ℕ :=
  ((List.range r).filter (isFirst L)).length

@[expose] public def numVars (L : List (ℕ × Bool)) : ℕ := varIdx L L.length

@[expose] public def firstOcc (L : List (ℕ × Bool)) (r : ℕ) : ℕ :=
  countPrefix (fun r' => decide (litVar L r' ≠ litVar L r)) r

@[expose] public def nextOcc (L : List (ℕ × Bool)) (r : ℕ) : ℕ :=
  r + 1 + countPrefix (fun d => decide (litVar L (r + 1 + d) ≠ litVar L r))
    (L.length - (r + 1))

public theorem isFirst_iff {L : List (ℕ × Bool)} {r : ℕ} :
    isFirst L r = true ↔ ∀ r' < r, litVar L r' ≠ litVar L r := by
  simp [isFirst]

private theorem isFirst_zero (L : List (ℕ × Bool)) : isFirst L 0 = true := by
  simp [isFirst]

private theorem varIdx_succ (L : List (ℕ × Bool)) (r : ℕ) :
    varIdx L (r + 1) = varIdx L r + if isFirst L r then 1 else 0 := by
  simp only [varIdx, List.range_succ, List.filter_append, List.length_append,
    List.filter_cons, List.filter_nil]
  split <;> simp

private theorem varIdx_mono (L : List (ℕ × Bool)) {a b : ℕ} (h : a ≤ b) :
    varIdx L a ≤ varIdx L b := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => rw [varIdx_succ]; omega

public theorem varIdx_lt_of_isFirst {L : List (ℕ × Bool)} {a b : ℕ} (h : a < b)
    (ha : isFirst L a = true) : varIdx L a < varIdx L b := by
  have h1 : varIdx L (a + 1) = varIdx L a + 1 := by simp [varIdx_succ, ha]
  have h2 : varIdx L (a + 1) ≤ varIdx L b := varIdx_mono L (by omega)
  omega

public theorem varIdx_inj {L : List (ℕ × Bool)} {a b : ℕ}
    (ha : isFirst L a = true) (hb : isFirst L b = true)
    (heq : varIdx L a = varIdx L b) : a = b := by
  rcases Nat.lt_trichotomy a b with h | rfl | h
  · exact absurd heq (Nat.ne_of_lt (varIdx_lt_of_isFirst h ha))
  · rfl
  · exact absurd heq (Nat.ne_of_gt (varIdx_lt_of_isFirst h hb))

public theorem varIdx_surj (L : List (ℕ × Bool)) (n i : ℕ) (hi : i < varIdx L n) :
    ∃ f < n, isFirst L f = true ∧ varIdx L f = i := by
  induction n with
  | zero => simp [varIdx] at hi
  | succ n ih =>
    rw [varIdx_succ] at hi
    by_cases hlt : i < varIdx L n
    · obtain ⟨f, hf, h1, h2⟩ := ih hlt
      exact ⟨f, by omega, h1, h2⟩
    · split at hi
      · rename_i hfn
        exact ⟨n, Nat.lt_succ_self n, hfn, by omega⟩
      · omega

public theorem numVars_pos {L : List (ℕ × Bool)} (hL : 0 < L.length) : 0 < numVars L := by
  exact varIdx_lt_of_isFirst hL (isFirst_zero L)

public theorem firstOcc_spec (L : List (ℕ × Bool)) (r : ℕ) :
    firstOcc L r ≤ r ∧ litVar L (firstOcc L r) = litVar L r ∧
      isFirst L (firstOcc L r) = true ∧ ∀ r' < firstOcc L r, litVar L r' ≠ litVar L r := by
  obtain ⟨hle, hall, hstop⟩ := countPrefix_spec (fun r' => decide (litVar L r' ≠ litVar L r)) r
  change firstOcc L r ≤ r at hle
  have hall' : ∀ r' < firstOcc L r, litVar L r' ≠ litVar L r := fun r' hr' => by
    simpa using hall r' hr'
  have heq : litVar L (firstOcc L r) = litVar L r := by
    by_cases hlt : firstOcc L r < r
    · have := hstop hlt
      simpa [firstOcc] using this
    · have : firstOcc L r = r := by omega
      rw [this]
  refine ⟨hle, heq, ?_, hall'⟩
  rw [isFirst_iff]
  intro r' hr'
  rw [heq]
  exact hall' r' hr'

public theorem firstOcc_eq_self_iff {L : List (ℕ × Bool)} {r : ℕ} :
    firstOcc L r = r ↔ isFirst L r = true := by
  obtain ⟨hle, heq, hf, hall⟩ := firstOcc_spec L r
  constructor
  · intro h; exact h ▸ hf
  · intro hr
    by_contra hne
    exact isFirst_iff.mp hr (firstOcc L r) (by omega) heq

public theorem firstOcc_congr {L : List (ℕ × Bool)} {r₁ r₂ : ℕ}
    (h : litVar L r₁ = litVar L r₂) : firstOcc L r₁ = firstOcc L r₂ := by
  obtain ⟨_, heq1, _, hall1⟩ := firstOcc_spec L r₁
  obtain ⟨_, heq2, _, hall2⟩ := firstOcc_spec L r₂
  rcases Nat.lt_trichotomy (firstOcc L r₁) (firstOcc L r₂) with hlt | heq | hgt
  · exact (hall2 _ hlt (heq1.trans h)).elim
  · exact heq
  · exact (hall1 _ hgt (heq2.trans h.symm)).elim

public theorem nextOcc_spec {L : List (ℕ × Bool)} {r : ℕ} (hr : r < L.length) :
    r < nextOcc L r ∧ nextOcc L r ≤ L.length ∧
      (∀ r', r < r' → r' < nextOcc L r → litVar L r' ≠ litVar L r) ∧
      (nextOcc L r < L.length → litVar L (nextOcc L r) = litVar L r) := by
  obtain ⟨hle, hall, hstop⟩ := countPrefix_spec
    (fun d => decide (litVar L (r + 1 + d) ≠ litVar L r)) (L.length - (r + 1))
  refine ⟨by unfold nextOcc; omega, by unfold nextOcc; omega, ?_, ?_⟩
  · intro r' h1 h2
    have hd : r' - (r + 1) < countPrefix (fun d => decide (litVar L (r + 1 + d) ≠ litVar L r))
        (L.length - (r + 1)) := by unfold nextOcc at h2; omega
    have h := hall (r' - (r + 1)) hd
    simp only [decide_eq_true_eq] at h
    rwa [show r + 1 + (r' - (r + 1)) = r' by omega] at h
  · intro hlt
    have hlt' : countPrefix (fun d => decide (litVar L (r + 1 + d) ≠ litVar L r))
        (L.length - (r + 1)) < L.length - (r + 1) := by unfold nextOcc at hlt; omega
    have h := hstop hlt'
    simpa [nextOcc] using h

public theorem nextOcc_eq_length_iff {L : List (ℕ × Bool)} {r : ℕ} (hr : r < L.length) :
    nextOcc L r = L.length ↔ ∀ r', r < r' → r' < L.length → litVar L r' ≠ litVar L r := by
  obtain ⟨hgt, hle, hgap, hhit⟩ := nextOcc_spec hr
  constructor
  · intro heq r' h1 h2
    exact hgap r' h1 (heq.symm ▸ h2)
  · intro hall
    by_contra hne
    have hlt : nextOcc L r < L.length := by omega
    exact hall (nextOcc L r) hgt hlt (hhit hlt)

public theorem nextOcc_inj {L : List (ℕ × Bool)} {r₁ r₂ : ℕ} (hr₁ : r₁ < L.length)
    (hr₂ : r₂ < L.length) (h₁ : nextOcc L r₁ < L.length) (h₂ : nextOcc L r₂ < L.length)
    (heq : nextOcc L r₁ = nextOcc L r₂) : r₁ = r₂ := by
  obtain ⟨hgt1, _, hgap1, hhit1⟩ := nextOcc_spec hr₁
  obtain ⟨hgt2, _, hgap2, hhit2⟩ := nextOcc_spec hr₂
  have hveq : litVar L r₁ = litVar L r₂ := (hhit1 h₁).symm.trans (heq ▸ hhit2 h₂)
  rcases Nat.lt_trichotomy r₁ r₂ with hlt | rfl | hgt
  · exact (hgap1 r₂ hlt (heq ▸ hgt2) hveq.symm).elim
  · rfl
  · exact (hgap2 r₁ hgt (heq.symm ▸ hgt1) hveq).elim

private theorem exists_prevOcc {L : List (ℕ × Bool)} {r : ℕ} (hr : r < L.length)
    (hnf : isFirst L r = false) : ∃ r' < r, nextOcc L r' = r := by
  have hex : ∃ r' < r, litVar L r' = litVar L r := by
    by_contra hno
    push Not at hno
    have := isFirst_iff.mpr hno
    simp [hnf] at this
  -- Take the largest `r' < r` with `litVar L r' = litVar L r`.
  let S := (List.range r).filter fun r' => decide (litVar L r' = litVar L r)
  have hSne : S ≠ [] := by
    obtain ⟨r', hr', hveq⟩ := hex
    exact List.ne_nil_of_mem (List.mem_filter.mpr ⟨List.mem_range.mpr hr', by simpa using hveq⟩)
  let r' := S.getLast hSne
  have hr'_mem : r' ∈ S := List.getLast_mem hSne
  obtain ⟨hr'_lt, hr'_eq⟩ := List.mem_filter.mp hr'_mem
  rw [List.mem_range] at hr'_lt
  simp only [decide_eq_true_eq] at hr'_eq
  have hmax : ∀ z, r' < z → z < r → litVar L z ≠ litVar L r' := by
    intro z hz1 hz2 hzeq
    have hz_mem : z ∈ S := List.mem_filter.mpr
      ⟨List.mem_range.mpr hz2, by simp [hzeq, hr'_eq]⟩
    have hsorted : S.Pairwise (· < ·) := List.pairwise_lt_range.filter _
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz_mem
    have hlast_eq : r' = S[S.length - 1]'(by omega) := List.getLast_eq_getElem hSne
    by_cases hil : i = S.length - 1
    · subst hil; rw [hlast_eq] at hz1; omega
    · have := List.pairwise_iff_getElem.mp hsorted i (S.length - 1) hi (by omega) (by omega)
      rw [← hlast_eq] at this; omega
  refine ⟨r', hr'_lt, ?_⟩
  obtain ⟨hgt, hle, hgap, hhit⟩ := nextOcc_spec (hr'_lt.trans hr)
  rcases Nat.lt_trichotomy (nextOcc L r') r with hlt | heq | hgt'
  · exact (hmax _ hgt hlt (hhit (hlt.trans hr))).elim
  · exact heq
  · exact (hgap r hr'_lt hgt' hr'_eq.symm).elim

public theorem exists_lastOcc {L : List (ℕ × Bool)} {f : ℕ} (hf : f < L.length)
    (hfirst : isFirst L f = true) :
    ∃ l < L.length, firstOcc L l = f ∧ nextOcc L l = L.length := by
  let S := (List.range L.length).filter fun r => decide (litVar L r = litVar L f)
  have hSne : S ≠ [] := List.ne_nil_of_mem
    (List.mem_filter.mpr ⟨List.mem_range.mpr hf, by simp⟩)
  let l := S.getLast hSne
  obtain ⟨hl_lt, hl_eq⟩ := List.mem_filter.mp (List.getLast_mem hSne)
  rw [List.mem_range] at hl_lt
  simp only [decide_eq_true_eq] at hl_eq
  refine ⟨l, hl_lt, (firstOcc_congr hl_eq).trans (firstOcc_eq_self_iff.mpr hfirst), ?_⟩
  rw [nextOcc_eq_length_iff hl_lt]
  intro z hz1 hz2 hzeq
  have hz_mem : z ∈ S := List.mem_filter.mpr
    ⟨List.mem_range.mpr hz2, by simp [hzeq, hl_eq]⟩
  have hsorted : S.Pairwise (· < ·) := List.pairwise_lt_range.filter _
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz_mem
  have hlast_eq : l = S[S.length - 1]'(by omega) := List.getLast_eq_getElem hSne
  by_cases hil : i = S.length - 1
  · subst hil; rw [List.getLast_eq_getElem hSne] at hz1; omega
  · have hlt := List.pairwise_iff_getElem.mp hsorted i (S.length - 1) hi (by omega) (by omega)
    rw [← List.getLast_eq_getElem hSne] at hlt
    omega

public theorem lastOcc_unique {L : List (ℕ × Bool)} {l₁ l₂ : ℕ} (h1 : l₁ < L.length)
    (h2 : l₂ < L.length) (hf : firstOcc L l₁ = firstOcc L l₂)
    (hn1 : nextOcc L l₁ = L.length) (hn2 : nextOcc L l₂ = L.length) : l₁ = l₂ := by
  have hveq : litVar L l₁ = litVar L l₂ := by
    have := (firstOcc_spec L l₁).2.1
    have := (firstOcc_spec L l₂).2.1
    rw [← ‹litVar L (firstOcc L l₁) = litVar L l₁›, hf,
      ‹litVar L (firstOcc L l₂) = litVar L l₂›]
  rcases Nat.lt_trichotomy l₁ l₂ with hlt | rfl | hgt
  · exact ((nextOcc_eq_length_iff h1).mp hn1 l₂ hlt h2 hveq.symm).elim
  · rfl
  · exact ((nextOcc_eq_length_iff h2).mp hn2 l₁ hgt h1 hveq).elim

@[expose] public def aV (r : ℕ) : ℕ := 4 * r
@[expose] public def bV (r : ℕ) : ℕ := 4 * r + 1
@[expose] public def lV (r : ℕ) : ℕ := 4 * r + 2
@[expose] public def rV (r : ℕ) : ℕ := 4 * r + 3
@[expose] public def topV (M i : ℕ) : ℕ := 4 * M + i

@[expose] public def digraphS (L : List (ℕ × Bool)) : ℕ := topV L.length 0
@[expose] public def digraphT (L : List (ℕ × Bool)) : ℕ := topV L.length (numVars L)
@[expose] public def digraphN (L : List (ℕ × Bool)) : ℕ := 4 * L.length + numVars L + 1

@[expose] public def clauseArcs (j : ℕ) : Edges :=
  let r0 := 3 * j
  let r1 := 3 * j + 1
  let r2 := 3 * j + 2
  [(aV r0, bV r0), (aV r0, aV r1), (bV r1, bV r0),
   (aV r1, bV r1), (aV r1, aV r2), (bV r2, bV r1),
   (aV r2, bV r2), (aV r2, aV r0), (bV r0, bV r2)]

@[expose] public def litSegArcs (L : List (ℕ × Bool)) (r : ℕ) : Edges :=
  if litPol L r then [(rV r, lV r), (lV r, aV r), (bV r, rV r)]
  else [(lV r, rV r), (rV r, aV r), (bV r, lV r)]

@[expose] public def litLinkArcs (L : List (ℕ × Bool)) (r : ℕ) : Edges :=
  let M := L.length
  (if isFirst L r then
    [(topV M (varIdx L r), lV r), (lV r, topV M (varIdx L r + 1))]
   else []) ++
  (if nextOcc L r < M then
    [(rV r, lV (nextOcc L r)), (lV (nextOcc L r), rV r)]
   else
    [(topV M (varIdx L (firstOcc L r)), rV r),
     (rV r, topV M (varIdx L (firstOcc L r) + 1))])

@[expose] public def digraphArcs (L : List (ℕ × Bool)) : Edges :=
  (List.range (L.length / 3)).flatMap clauseArcs ++
    (List.range L.length).flatMap (litSegArcs L) ++
    (List.range L.length).flatMap (litLinkArcs L)

public theorem mem_digraphArcs {L : List (ℕ × Bool)} {u v : ℕ} :
    (u, v) ∈ digraphArcs L ↔
      (∃ j < L.length / 3, (u, v) ∈ clauseArcs j) ∨
      (∃ r < L.length, (u, v) ∈ litSegArcs L r) ∨
      (∃ r < L.length, (u, v) ∈ litLinkArcs L r) := by
  simp only [digraphArcs, List.mem_append, List.mem_flatMap, List.mem_range, or_assoc]

public theorem digraph_cubicDigraph {L : List (ℕ × Bool)} (hM : 0 < L.length)
    (hdiv : L.length % 3 = 0) :
    CubicDigraph (digraphS L) (digraphT L) (digraphN L) (digraphArcs L) := by
  have hkpos := numVars_pos hM
  have hvarlt {r : ℕ} (hr : r < L.length) : varIdx L (firstOcc L r) < numVars L := by
    obtain ⟨hle, _, hf, _⟩ := firstOcc_spec L r
    exact varIdx_lt_of_isFirst (by omega) hf
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold digraphS digraphN topV; omega
  · unfold digraphT digraphN topV; omega
  · unfold digraphS digraphT topV; omega
  · -- `Nodup` of `digraphArcs L`.
    unfold digraphArcs
    apply List.nodup_append.mpr
    refine ⟨List.nodup_append.mpr ⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · apply List.nodup_flatMap.mpr
      refine ⟨fun j _ => by
        simp only [clauseArcs, aV, bV, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
          Prod.mk.injEq, List.nodup_nil, not_false_eq_true, and_true]; omega,
        List.nodup_range.pairwise_of_forall_ne fun j₁ _ j₂ _ hne =>
          List.disjoint_left.mpr fun ⟨u, v⟩ h1 h2 => by
            simp only [clauseArcs, aV, bV, List.mem_cons, List.not_mem_nil, or_false,
              Prod.mk.injEq] at h1 h2; omega⟩
    · apply List.nodup_flatMap.mpr
      refine ⟨fun r _ => by
        unfold litSegArcs; split <;>
        · simp only [aV, bV, lV, rV, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
            Prod.mk.injEq, List.nodup_nil, not_false_eq_true, and_true]; omega,
        List.nodup_range.pairwise_of_forall_ne fun r₁ _ r₂ _ hne =>
          List.disjoint_left.mpr fun ⟨u, v⟩ h1 h2 => by
            unfold litSegArcs at h1 h2
            split at h1 <;> split at h2 <;>
            · simp only [aV, bV, lV, rV, List.mem_cons, List.not_mem_nil, or_false,
                Prod.mk.injEq] at h1 h2; omega⟩
    · rintro ⟨u, v⟩ h1 _ h2 rfl
      obtain ⟨j, _, h1⟩ := List.mem_flatMap.mp h1
      obtain ⟨r, _, h2⟩ := List.mem_flatMap.mp h2
      unfold litSegArcs at h2
      split at h2 <;>
      · simp only [clauseArcs, aV, bV, lV, rV, List.mem_cons, List.not_mem_nil, or_false,
          Prod.mk.injEq] at h1 h2; omega
    · apply List.nodup_flatMap.mpr
      refine ⟨fun r hr => ?_, List.nodup_range.pairwise_of_forall_ne fun r₁ hr₁ r₂ hr₂ hne => ?_⟩
      · rw [List.mem_range] at hr
        unfold litLinkArcs
        have hgt := (nextOcc_spec hr).1
        apply List.nodup_append.mpr
        refine ⟨?_, ?_, ?_⟩
        · split
          · simp only [topV, lV, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
              Prod.mk.injEq, List.nodup_nil, not_false_eq_true, and_true]; omega
          · exact List.nodup_nil
        · split
          · simp only [rV, lV, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
              Prod.mk.injEq, List.nodup_nil, not_false_eq_true, and_true]; omega
          · simp only [topV, rV, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
              Prod.mk.injEq, List.nodup_nil, not_false_eq_true, and_true]; omega
        · rintro ⟨u, v⟩ h1 _ h2 rfl
          split at h1
          · split at h2 <;>
            · simp only [topV, lV, rV, List.mem_cons, List.not_mem_nil, or_false,
                Prod.mk.injEq] at h1 h2; omega
          · simp at h1
      · rw [List.mem_range] at hr₁ hr₂
        apply List.disjoint_left.mpr
        rintro ⟨u, v⟩ h1 h2
        unfold litLinkArcs at h1 h2
        rw [List.mem_append] at h1 h2
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · split at h1
          · split at h2
            · simp only [topV, lV, List.mem_cons, List.not_mem_nil, or_false,
                Prod.mk.injEq] at h1 h2; omega
            · simp at h2
          · simp at h1
        · split at h1
          · split at h2
            · rename_i h1f h2n
              have hgt2 := (nextOcc_spec hr₂).1
              simp only [topV, lV, rV, List.mem_cons, List.not_mem_nil, or_false,
                Prod.mk.injEq] at h1 h2; omega
            · simp only [topV, lV, rV, List.mem_cons, List.not_mem_nil, or_false,
                Prod.mk.injEq] at h1 h2; omega
          · simp at h1
        · split at h2
          · split at h1
            · simp only [topV, lV, rV, List.mem_cons, List.not_mem_nil, or_false,
                Prod.mk.injEq] at h1 h2; omega
            · simp only [topV, lV, rV, List.mem_cons, List.not_mem_nil, or_false,
                Prod.mk.injEq] at h1 h2; omega
          · simp at h2
        · split at h1 <;> split at h2
          · simp only [lV, rV, List.mem_cons, List.not_mem_nil, or_false,
              Prod.mk.injEq] at h1 h2; omega
          · simp only [topV, lV, rV, List.mem_cons, List.not_mem_nil, or_false,
              Prod.mk.injEq] at h1 h2; omega
          · simp only [topV, lV, rV, List.mem_cons, List.not_mem_nil, or_false,
              Prod.mk.injEq] at h1 h2; omega
          · simp only [topV, rV, List.mem_cons, List.not_mem_nil, or_false,
              Prod.mk.injEq] at h1 h2; omega
    · rintro ⟨u, v⟩ h1 _ h2 rfl
      obtain ⟨r, hr, h2⟩ := List.mem_flatMap.mp h2
      rw [List.mem_range] at hr
      have hgt := (nextOcc_spec hr).1
      rw [List.mem_append] at h1
      rcases h1 with h1 | h1
      · obtain ⟨j, _, h1⟩ := List.mem_flatMap.mp h1
        unfold litLinkArcs at h2
        rw [List.mem_append] at h2
        rcases h2 with h2 | h2
        · split at h2
          · simp only [clauseArcs, aV, bV, topV, lV, List.mem_cons, List.not_mem_nil, or_false,
              Prod.mk.injEq] at h1 h2; omega
          · simp at h2
        · split at h2 <;>
          · simp only [clauseArcs, aV, bV, topV, lV, rV, List.mem_cons, List.not_mem_nil, or_false,
              Prod.mk.injEq] at h1 h2; omega
      · obtain ⟨r', _, h1⟩ := List.mem_flatMap.mp h1
        unfold litSegArcs at h1; unfold litLinkArcs at h2
        rw [List.mem_append] at h2
        rcases h2 with h2 | h2
        · split at h2
          · split at h1 <;>
            · simp only [aV, bV, lV, rV, topV, List.mem_cons, List.not_mem_nil, or_false,
                Prod.mk.injEq] at h1 h2; omega
          · simp at h2
        · split at h2 <;> split at h1 <;>
          · simp only [aV, bV, lV, rV, topV, List.mem_cons, List.not_mem_nil, or_false,
              Prod.mk.injEq] at h1 h2; omega
  · -- Bounds and no self-loops.
    rintro ⟨u, v⟩ h
    rw [mem_digraphArcs] at h
    rcases h with ⟨j, hj, h⟩ | ⟨r, hr, h⟩ | ⟨r, hr, h⟩
    · simp only [clauseArcs, aV, bV, digraphN, List.mem_cons, List.not_mem_nil, or_false,
        Prod.mk.injEq] at h ⊢; omega
    · unfold litSegArcs at h
      split at h <;>
      · simp only [aV, bV, lV, rV, digraphN, List.mem_cons, List.not_mem_nil, or_false,
          Prod.mk.injEq] at h ⊢; omega
    · unfold litLinkArcs at h
      have hv1 := hvarlt hr
      have hgt := (nextOcc_spec hr).1
      rw [List.mem_append] at h
      rcases h with h | h
      · split at h
        · rename_i hf
          have hvr : varIdx L r < numVars L := varIdx_lt_of_isFirst hr hf
          simp only [topV, lV, digraphN, List.mem_cons, List.not_mem_nil, or_false,
            Prod.mk.injEq] at h ⊢; omega
        · simp at h
      · split at h
        · rename_i hn
          simp only [lV, rV, digraphN, List.mem_cons, List.not_mem_nil, or_false,
            Prod.mk.injEq] at h ⊢; omega
        · simp only [topV, rV, digraphN, List.mem_cons, List.not_mem_nil, or_false,
            Prod.mk.injEq] at h ⊢; omega
  · -- `noInS`: no arc enters `topV M 0`.
    intro u h
    rw [mem_digraphArcs] at h
    rcases h with ⟨j, hj, h⟩ | ⟨r, hr, h⟩ | ⟨r, hr, h⟩
    · simp only [clauseArcs, aV, bV, digraphS, topV, List.mem_cons, List.not_mem_nil, or_false,
        Prod.mk.injEq] at h; omega
    · unfold litSegArcs at h
      split at h <;>
      · simp only [aV, bV, lV, rV, digraphS, topV, List.mem_cons, List.not_mem_nil, or_false,
          Prod.mk.injEq] at h; omega
    · unfold litLinkArcs at h
      rw [List.mem_append] at h
      rcases h with h | h
      · split at h
        · simp only [topV, lV, digraphS, List.mem_cons, List.not_mem_nil, or_false,
            Prod.mk.injEq] at h; omega
        · simp at h
      · split at h <;>
        · simp only [topV, lV, rV, digraphS, List.mem_cons, List.not_mem_nil, or_false,
            Prod.mk.injEq] at h; omega
  · -- `noOutT`: no arc leaves `topV M (numVars L)`.
    intro w h
    rw [mem_digraphArcs] at h
    rcases h with ⟨j, hj, h⟩ | ⟨r, hr, h⟩ | ⟨r, hr, h⟩
    · simp only [clauseArcs, aV, bV, digraphT, topV, List.mem_cons, List.not_mem_nil, or_false,
        Prod.mk.injEq] at h; omega
    · unfold litSegArcs at h
      split at h <;>
      · simp only [aV, bV, lV, rV, digraphT, topV, List.mem_cons, List.not_mem_nil, or_false,
          Prod.mk.injEq] at h; omega
    · unfold litLinkArcs at h
      have hv1 := hvarlt hr
      rw [List.mem_append] at h
      rcases h with h | h
      · split at h
        · rename_i hf
          have hvr : varIdx L r < numVars L := varIdx_lt_of_isFirst hr hf
          simp only [topV, lV, digraphT, List.mem_cons, List.not_mem_nil, or_false,
            Prod.mk.injEq] at h; omega
        · simp at h
      · split at h <;>
        · simp only [topV, lV, rV, digraphT, List.mem_cons, List.not_mem_nil, or_false,
            Prod.mk.injEq] at h; omega
  · -- `inTwo`: every vertex `v < digraphN L`, `v ≠ digraphS L`, has exactly two in-neighbours.
    intro v hv hvs
    by_cases hv4 : v < 4 * L.length
    · obtain ⟨r, hr, hrem⟩ : ∃ r < L.length, v = aV r ∨ v = bV r ∨ v = lV r ∨ v = rV r :=
        ⟨v / 4, by omega, by simp only [aV, bV, lV, rV]; omega⟩
      rcases hrem with rfl | rfl | rfl | rfl
      · -- `v = aV r`: in-neighbours are `aV r_prev` (cyclic mod 3) and `lV r` / `rV r`.
        let j := r / 3
        have hj : j < L.length / 3 := by omega
        let rprev := 3 * j + (r % 3 + 2) % 3
        have hrprev : rprev < L.length := by omega
        let uext := if litPol L r then lV r else rV r
        refine ⟨aV rprev, uext, by unfold aV digraphN; omega,
          by simp only [uext]; split <;> (simp only [lV, rV, digraphN]; omega),
          by simp only [uext, aV]; split <;> (simp only [lV, rV]; omega), fun u => ?_⟩
        rw [mem_digraphArcs]
        constructor
        · rintro (⟨j', hj', h⟩ | ⟨r', hr', h⟩ | ⟨r', hr', h⟩)
          · left
            simp only [clauseArcs, aV, bV, List.mem_cons, List.not_mem_nil, or_false,
              Prod.mk.injEq] at h
            simp only [aV, rprev, j]; omega
          · right
            unfold litSegArcs at h
            have heq : r' = r := by
              split at h <;>
              · simp only [aV, bV, lV, rV, List.mem_cons, List.not_mem_nil, or_false,
                  Prod.mk.injEq] at h; omega
            subst heq
            unfold uext
            split at h <;> rename_i hpol <;>
            · simp only [hpol, ↓reduceIte, Bool.false_eq_true, aV, bV, lV, rV, List.mem_cons,
                List.not_mem_nil, or_false, Prod.mk.injEq] at h ⊢; omega
          · exfalso
            unfold litLinkArcs at h
            rw [List.mem_append] at h
            rcases h with h | h
            · split at h
              · simp only [topV, lV, aV, List.mem_cons, List.not_mem_nil, or_false,
                  Prod.mk.injEq] at h; omega
              · simp at h
            · split at h <;>
              · simp only [topV, lV, rV, aV, List.mem_cons, List.not_mem_nil, or_false,
                  Prod.mk.injEq] at h; omega
        · rintro (rfl | rfl)
          · refine .inl ⟨j, hj, ?_⟩
            have hcases : r = 3 * j ∨ r = 3 * j + 1 ∨ r = 3 * j + 2 := by omega
            rcases hcases with h0 | h0 | h0
            · have : rprev = 3 * j + 2 := by dsimp only [rprev, j]; omega
              simp [clauseArcs, h0, this]
            · have : rprev = 3 * j := by dsimp only [rprev, j]; omega
              simp [clauseArcs, h0, this]
            · have : rprev = 3 * j + 1 := by dsimp only [rprev, j]; omega
              simp [clauseArcs, h0, this]
          · refine .inr (.inl ⟨r, hr, ?_⟩)
            unfold litSegArcs uext
            split <;> simp
      · -- `v = bV r`: in-neighbours are `aV r` and `bV r_next` (cyclic mod 3).
        let j := r / 3
        have hj : j < L.length / 3 := by omega
        let rnxt := 3 * j + (r % 3 + 1) % 3
        refine ⟨aV r, bV rnxt, by unfold aV digraphN; omega, by unfold bV digraphN; omega,
          by unfold aV bV; omega, fun u => ?_⟩
        rw [mem_digraphArcs]
        constructor
        · rintro (⟨j', hj', h⟩ | ⟨r', hr', h⟩ | ⟨r', hr', h⟩)
          · simp only [clauseArcs, aV, bV, List.mem_cons, List.not_mem_nil, or_false,
              Prod.mk.injEq] at h
            simp only [aV, bV, rnxt, j]; omega
          · exfalso
            unfold litSegArcs at h
            split at h <;>
            · simp only [aV, bV, lV, rV, List.mem_cons, List.not_mem_nil, or_false,
                Prod.mk.injEq] at h; omega
          · exfalso
            unfold litLinkArcs at h
            rw [List.mem_append] at h
            rcases h with h | h
            · split at h
              · simp only [topV, lV, bV, List.mem_cons, List.not_mem_nil, or_false,
                  Prod.mk.injEq] at h; omega
              · simp at h
            · split at h <;>
              · simp only [topV, lV, rV, bV, List.mem_cons, List.not_mem_nil, or_false,
                  Prod.mk.injEq] at h; omega
        · rintro (rfl | rfl)
          · refine .inl ⟨j, hj, ?_⟩
            have hcases : r = 3 * j ∨ r = 3 * j + 1 ∨ r = 3 * j + 2 := by omega
            rcases hcases with h0 | h0 | h0 <;> simp [clauseArcs, h0]
          · refine .inl ⟨j, hj, ?_⟩
            have hcases : r = 3 * j ∨ r = 3 * j + 1 ∨ r = 3 * j + 2 := by omega
            rcases hcases with h0 | h0 | h0
            · have : rnxt = 3 * j + 1 := by dsimp only [rnxt, j]; omega
              simp [clauseArcs, h0, this]
            · have : rnxt = 3 * j + 2 := by dsimp only [rnxt, j]; omega
              simp [clauseArcs, h0, this]
            · have : rnxt = 3 * j := by dsimp only [rnxt, j]; omega
              simp [clauseArcs, h0, this]
      · -- `v = lV r`: one in-neighbour from `litSegArcs L r` and one from `litLinkArcs`.
        let u1 := if litPol L r then rV r else bV r
        by_cases hfr : isFirst L r = true
        · have hvr : varIdx L r < numVars L := varIdx_lt_of_isFirst hr hfr
          refine ⟨u1, topV L.length (varIdx L r),
            by simp only [u1]; split <;> (simp only [rV, bV, digraphN]; omega),
            by unfold topV digraphN; omega,
            by simp only [u1, topV]; split <;> (simp only [rV, bV]; omega), fun u => ?_⟩
          rw [mem_digraphArcs]
          constructor
          · rintro (⟨j', _, h⟩ | ⟨r', _, h⟩ | ⟨r', hr', h⟩)
            · simp only [clauseArcs, aV, bV, lV, List.mem_cons, List.not_mem_nil, or_false,
                Prod.mk.injEq] at h; omega
            · left
              unfold litSegArcs at h
              have heq : r' = r := by
                split at h <;>
                · simp only [aV, bV, lV, rV, List.mem_cons, List.not_mem_nil, or_false,
                    Prod.mk.injEq] at h; omega
              subst heq
              unfold u1
              split at h <;> rename_i hpol <;>
              · simp only [hpol, ↓reduceIte, Bool.false_eq_true, aV, bV, lV, rV, List.mem_cons,
                  List.not_mem_nil, or_false, Prod.mk.injEq] at h ⊢; omega
            · right
              unfold litLinkArcs at h
              rw [List.mem_append] at h
              rcases h with h | h
              · split at h
                · simp only [topV, lV, List.mem_cons, List.not_mem_nil, or_false,
                    Prod.mk.injEq] at h
                  obtain rfl : r' = r := by omega
                  unfold topV; omega
                · simp at h
              · split at h
                · rename_i hnxt
                  simp only [rV, lV, List.mem_cons, List.not_mem_nil, or_false,
                    Prod.mk.injEq] at h
                  have heqn : nextOcc L r' = r := by omega
                  have hgt := (nextOcc_spec hr').1
                  have hveq := (nextOcc_spec hr').2.2.2 hnxt
                  rw [heqn] at hgt hveq
                  exact (isFirst_iff.mp hfr r' hgt hveq.symm).elim
                · simp only [topV, rV, lV, List.mem_cons, List.not_mem_nil, or_false,
                    Prod.mk.injEq] at h; omega
          · rintro (rfl | rfl)
            · refine .inr (.inl ⟨r, hr, ?_⟩)
              unfold litSegArcs u1; split <;> simp
            · refine .inr (.inr ⟨r, hr, ?_⟩)
              simp [litLinkArcs, hfr]
        · have hfrf : isFirst L r = false := Bool.eq_false_iff.mpr hfr
          obtain ⟨p, hpr, hp_nxt⟩ := exists_prevOcc hr hfrf
          refine ⟨u1, rV p, by simp only [u1]; split <;> (simp only [rV, bV, digraphN]; omega),
            by unfold rV digraphN; omega,
            by simp only [u1]; split <;> (simp only [rV, bV]; omega), fun u => ?_⟩
          rw [mem_digraphArcs]
          constructor
          · rintro (⟨j', _, h⟩ | ⟨r', _, h⟩ | ⟨r', hr', h⟩)
            · simp only [clauseArcs, aV, bV, lV, List.mem_cons, List.not_mem_nil, or_false,
                Prod.mk.injEq] at h; omega
            · left
              unfold litSegArcs at h
              have heq : r' = r := by
                split at h <;>
                · simp only [aV, bV, lV, rV, List.mem_cons, List.not_mem_nil, or_false,
                    Prod.mk.injEq] at h; omega
              subst heq
              unfold u1
              split at h <;> rename_i hpol <;>
              · simp only [hpol, ↓reduceIte, Bool.false_eq_true, aV, bV, lV, rV, List.mem_cons,
                  List.not_mem_nil, or_false, Prod.mk.injEq] at h ⊢; omega
            · right
              unfold litLinkArcs at h
              rw [List.mem_append] at h
              rcases h with h | h
              · split at h
                · rename_i hfr'
                  simp only [topV, lV, List.mem_cons, List.not_mem_nil, or_false,
                    Prod.mk.injEq] at h
                  have : r' = r := by omega
                  subst this; exact (hfr hfr').elim
                · simp at h
              · split at h
                · rename_i hnxt'
                  simp only [rV, lV, List.mem_cons, List.not_mem_nil, or_false,
                    Prod.mk.injEq] at h
                  have heqn : nextOcc L r' = r := by omega
                  have hp' : r' = p := nextOcc_inj hr' (hpr.trans hr) hnxt'
                    (hp_nxt.symm ▸ hr) (heqn.trans hp_nxt.symm)
                  subst hp'; unfold rV; omega
                · simp only [topV, rV, lV, List.mem_cons, List.not_mem_nil, or_false,
                    Prod.mk.injEq] at h; omega
          · rintro (rfl | rfl)
            · refine .inr (.inl ⟨r, hr, ?_⟩)
              unfold litSegArcs u1; split <;> simp
            · refine .inr (.inr ⟨p, hpr.trans hr, ?_⟩)
              simp [litLinkArcs, hp_nxt, hr]
      · -- `v = rV r`: one in-neighbour from `litSegArcs L r` and one from `litLinkArcs L r`.
        let u1 := if litPol L r then bV r else lV r
        let u2 := if nextOcc L r < L.length then lV (nextOcc L r)
                  else topV L.length (varIdx L (firstOcc L r))
        have hu2_lt : u2 < digraphN L := by
          unfold u2; split
          · unfold lV digraphN; omega
          · have := hvarlt hr; unfold topV digraphN; omega
        have hne12 : u1 ≠ u2 := by
          simp only [u1, u2]
          have hgt := (nextOcc_spec hr).1
          split <;> split <;> (simp only [bV, lV, topV]; omega)
        refine ⟨u1, u2, by simp only [u1]; split <;> (simp only [bV, lV, digraphN]; omega),
          hu2_lt, hne12, fun u => ?_⟩
        rw [mem_digraphArcs]
        constructor
        · rintro (⟨j', _, h⟩ | ⟨r', _, h⟩ | ⟨r', hr', h⟩)
          · simp only [clauseArcs, aV, bV, rV, List.mem_cons, List.not_mem_nil, or_false,
              Prod.mk.injEq] at h; omega
          · left
            unfold litSegArcs at h
            have heq : r' = r := by
              split at h <;>
              · simp only [aV, bV, lV, rV, List.mem_cons, List.not_mem_nil, or_false,
                  Prod.mk.injEq] at h; omega
            subst heq
            unfold u1
            split at h <;> rename_i hpol <;>
            · simp only [hpol, ↓reduceIte, Bool.false_eq_true, aV, bV, lV, rV, List.mem_cons,
                List.not_mem_nil, or_false, Prod.mk.injEq] at h ⊢; omega
          · right
            unfold litLinkArcs at h
            rw [List.mem_append] at h
            rcases h with h | h
            · split at h
              · simp only [topV, lV, rV, List.mem_cons, List.not_mem_nil, or_false,
                  Prod.mk.injEq] at h; omega
              · simp at h
            · unfold u2
              split at h <;> rename_i hn'
              · simp only [rV, lV, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
                obtain rfl : r' = r := by omega
                simp only [hn', ↓reduceIte, lV]; omega
              · simp only [topV, rV, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
                obtain rfl : r' = r := by omega
                simp only [hn', ↓reduceIte, topV]; omega
        · rintro (rfl | rfl)
          · refine .inr (.inl ⟨r, hr, ?_⟩)
            unfold litSegArcs u1; split <;> simp
          · refine .inr (.inr ⟨r, hr, ?_⟩)
            unfold litLinkArcs u2
            by_cases hn' : nextOcc L r < L.length <;> simp [hn']
    · -- `v = topV M (i + 1)` for `i < numVars L`: in-neighbours are `lV f` and `rV l`.
      let i := v - 4 * L.length - 1
      have hi : i < numVars L := by
        unfold digraphN at hv; unfold digraphS topV at hvs; omega
      have hveq : v = topV L.length (i + 1) := by
        unfold digraphS topV at hvs; unfold topV; omega
      obtain ⟨f, hf, hff, hfi⟩ := varIdx_surj L L.length i hi
      obtain ⟨l, hl, hlf, hln⟩ := exists_lastOcc hf hff
      refine ⟨lV f, rV l, by unfold lV digraphN; omega, by unfold rV digraphN; omega,
        by unfold lV rV; omega, fun u => ?_⟩
      rw [hveq, mem_digraphArcs]
      constructor
      · rintro (⟨j', _, h⟩ | ⟨r', _, h⟩ | ⟨r', hr', h⟩)
        · simp only [clauseArcs, aV, bV, topV, List.mem_cons, List.not_mem_nil, or_false,
            Prod.mk.injEq] at h; omega
        · unfold litSegArcs at h
          split at h <;>
          · simp only [aV, bV, lV, rV, topV, List.mem_cons, List.not_mem_nil, or_false,
              Prod.mk.injEq] at h; omega
        · unfold litLinkArcs at h
          rw [List.mem_append] at h
          rcases h with h | h
          · left
            split at h
            · rename_i hfr'
              simp only [topV, lV, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
              have hvidx : varIdx L r' = i := by omega
              obtain rfl : r' = f := varIdx_inj hfr' hff (hvidx.trans hfi.symm)
              unfold lV; omega
            · simp at h
          · right
            split at h
            · simp only [rV, lV, topV, List.mem_cons, List.not_mem_nil, or_false,
                Prod.mk.injEq] at h; omega
            · rename_i hnl'
              simp only [topV, rV, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
              have hvidx : varIdx L (firstOcc L r') = i := by omega
              have hf' : firstOcc L r' = f :=
                varIdx_inj (firstOcc_spec L r').2.2.1 hff (hvidx.trans hfi.symm)
              have hnl'' : nextOcc L r' = L.length := by
                have := (nextOcc_spec hr').2.1; omega
              obtain rfl : r' = l := lastOcc_unique hr' hl (hf'.trans hlf.symm) hnl'' hln
              unfold rV; omega
      · rintro (rfl | rfl)
        · refine .inr (.inr ⟨f, hf, ?_⟩)
          simp [litLinkArcs, hff, hfi]
        · refine .inr (.inr ⟨l, hl, ?_⟩)
          simp [litLinkArcs, hln, hlf, hfi]
  · -- `outTwo`: every vertex `v < digraphN L`, `v ≠ digraphT L`, has exactly two out-neighbours.
    intro v hv hvt
    by_cases hv4 : v < 4 * L.length
    · obtain ⟨r, hr, hrem⟩ : ∃ r < L.length, v = aV r ∨ v = bV r ∨ v = lV r ∨ v = rV r :=
        ⟨v / 4, by omega, by simp only [aV, bV, lV, rV]; omega⟩
      rcases hrem with rfl | rfl | rfl | rfl
      · -- `v = aV r`: out-neighbours are `bV r` and `aV r_next` (cyclic mod 3).
        let j := r / 3
        have hj : j < L.length / 3 := by omega
        let rnxt := 3 * j + (r % 3 + 1) % 3
        refine ⟨bV r, aV rnxt, by unfold bV digraphN; omega, by unfold aV digraphN; omega,
          by unfold bV aV; omega, fun w => ?_⟩
        rw [mem_digraphArcs]
        constructor
        · rintro (⟨j', _, h⟩ | ⟨r', _, h⟩ | ⟨r', _, h⟩)
          · simp only [clauseArcs, aV, bV, List.mem_cons, List.not_mem_nil, or_false,
              Prod.mk.injEq] at h
            simp only [aV, bV, rnxt, j]; omega
          · exfalso
            unfold litSegArcs at h
            split at h <;>
            · simp only [aV, bV, lV, rV, List.mem_cons, List.not_mem_nil, or_false,
                Prod.mk.injEq] at h; omega
          · exfalso
            unfold litLinkArcs at h
            rw [List.mem_append] at h
            rcases h with h | h
            · split at h
              · simp only [topV, lV, aV, List.mem_cons, List.not_mem_nil, or_false,
                  Prod.mk.injEq] at h; omega
              · simp at h
            · split at h <;>
              · simp only [topV, lV, rV, aV, List.mem_cons, List.not_mem_nil, or_false,
                  Prod.mk.injEq] at h; omega
        · rintro (rfl | rfl)
          · refine .inl ⟨j, hj, ?_⟩
            have hcases : r = 3 * j ∨ r = 3 * j + 1 ∨ r = 3 * j + 2 := by omega
            rcases hcases with h0 | h0 | h0 <;> simp [clauseArcs, h0]
          · refine .inl ⟨j, hj, ?_⟩
            have hcases : r = 3 * j ∨ r = 3 * j + 1 ∨ r = 3 * j + 2 := by omega
            rcases hcases with h0 | h0 | h0
            · have : rnxt = 3 * j + 1 := by dsimp only [rnxt, j]; omega
              simp [clauseArcs, h0, this]
            · have : rnxt = 3 * j + 2 := by dsimp only [rnxt, j]; omega
              simp [clauseArcs, h0, this]
            · have : rnxt = 3 * j := by dsimp only [rnxt, j]; omega
              simp [clauseArcs, h0, this]
      · -- `v = bV r`: out-neighbours are `bV r_prev` (cyclic mod 3) and `rV r` / `lV r`.
        let j := r / 3
        have hj : j < L.length / 3 := by omega
        let rprev := 3 * j + (r % 3 + 2) % 3
        let wext := if litPol L r then rV r else lV r
        refine ⟨bV rprev, wext, by unfold bV digraphN; omega,
          by simp only [wext]; split <;> (simp only [lV, rV, digraphN]; omega),
          by simp only [wext, bV]; split <;> (simp only [lV, rV]; omega), fun w => ?_⟩
        rw [mem_digraphArcs]
        constructor
        · rintro (⟨j', _, h⟩ | ⟨r', _, h⟩ | ⟨r', _, h⟩)
          · left
            simp only [clauseArcs, aV, bV, List.mem_cons, List.not_mem_nil, or_false,
              Prod.mk.injEq] at h
            simp only [bV, rprev, j]; omega
          · right
            unfold litSegArcs at h
            have heq : r' = r := by
              split at h <;>
              · simp only [aV, bV, lV, rV, List.mem_cons, List.not_mem_nil, or_false,
                  Prod.mk.injEq] at h; omega
            subst heq
            unfold wext
            split at h <;> rename_i hpol <;>
            · simp only [hpol, ↓reduceIte, Bool.false_eq_true, aV, bV, lV, rV, List.mem_cons,
                List.not_mem_nil, or_false, Prod.mk.injEq] at h ⊢; omega
          · exfalso
            unfold litLinkArcs at h
            rw [List.mem_append] at h
            rcases h with h | h
            · split at h
              · simp only [topV, lV, bV, List.mem_cons, List.not_mem_nil, or_false,
                  Prod.mk.injEq] at h; omega
              · simp at h
            · split at h <;>
              · simp only [topV, lV, rV, bV, List.mem_cons, List.not_mem_nil, or_false,
                  Prod.mk.injEq] at h; omega
        · rintro (rfl | rfl)
          · refine .inl ⟨j, hj, ?_⟩
            have hcases : r = 3 * j ∨ r = 3 * j + 1 ∨ r = 3 * j + 2 := by omega
            rcases hcases with h0 | h0 | h0
            · have : rprev = 3 * j + 2 := by dsimp only [rprev, j]; omega
              simp [clauseArcs, h0, this]
            · have : rprev = 3 * j := by dsimp only [rprev, j]; omega
              simp [clauseArcs, h0, this]
            · have : rprev = 3 * j + 1 := by dsimp only [rprev, j]; omega
              simp [clauseArcs, h0, this]
          · refine .inr (.inl ⟨r, hr, ?_⟩)
            unfold litSegArcs wext; split <;> simp
      · -- `v = lV r`: one out-neighbour from `litSegArcs L r` and one from `litLinkArcs`.
        let w1 := if litPol L r then aV r else rV r
        by_cases hfr : isFirst L r = true
        · have hvr : varIdx L r < numVars L := varIdx_lt_of_isFirst hr hfr
          refine ⟨w1, topV L.length (varIdx L r + 1),
            by simp only [w1]; split <;> (simp only [aV, rV, digraphN]; omega),
            by unfold topV digraphN; omega,
            by simp only [w1, topV]; split <;> (simp only [aV, rV]; omega), fun w => ?_⟩
          rw [mem_digraphArcs]
          constructor
          · rintro (⟨j', _, h⟩ | ⟨r', _, h⟩ | ⟨r', hr', h⟩)
            · simp only [clauseArcs, aV, bV, lV, List.mem_cons, List.not_mem_nil, or_false,
                Prod.mk.injEq] at h; omega
            · left
              unfold litSegArcs at h
              have heq : r' = r := by
                split at h <;>
                · simp only [aV, bV, lV, rV, List.mem_cons, List.not_mem_nil, or_false,
                    Prod.mk.injEq] at h; omega
              subst heq
              unfold w1
              split at h <;> rename_i hpol <;>
              · simp only [hpol, ↓reduceIte, Bool.false_eq_true, aV, bV, lV, rV, List.mem_cons,
                  List.not_mem_nil, or_false, Prod.mk.injEq] at h ⊢; omega
            · right
              unfold litLinkArcs at h
              rw [List.mem_append] at h
              rcases h with h | h
              · split at h
                · simp only [topV, lV, List.mem_cons, List.not_mem_nil, or_false,
                    Prod.mk.injEq] at h
                  obtain rfl : r' = r := by omega
                  unfold topV; omega
                · simp at h
              · split at h
                · rename_i hnxt
                  simp only [rV, lV, List.mem_cons, List.not_mem_nil, or_false,
                    Prod.mk.injEq] at h
                  have heqn : nextOcc L r' = r := by omega
                  have hgt := (nextOcc_spec hr').1
                  have hveq := (nextOcc_spec hr').2.2.2 hnxt
                  rw [heqn] at hgt hveq
                  exact (isFirst_iff.mp hfr r' hgt hveq.symm).elim
                · simp only [topV, rV, lV, List.mem_cons, List.not_mem_nil, or_false,
                    Prod.mk.injEq] at h; omega
          · rintro (rfl | rfl)
            · refine .inr (.inl ⟨r, hr, ?_⟩)
              unfold litSegArcs w1; split <;> simp
            · refine .inr (.inr ⟨r, hr, ?_⟩)
              simp [litLinkArcs, hfr]
        · have hfrf : isFirst L r = false := Bool.eq_false_iff.mpr hfr
          obtain ⟨p, hpr, hp_nxt⟩ := exists_prevOcc hr hfrf
          refine ⟨w1, rV p, by simp only [w1]; split <;> (simp only [aV, rV, digraphN]; omega),
            by unfold rV digraphN; omega,
            by simp only [w1]; split <;> (simp only [aV, rV]; omega), fun w => ?_⟩
          rw [mem_digraphArcs]
          constructor
          · rintro (⟨j', _, h⟩ | ⟨r', _, h⟩ | ⟨r', hr', h⟩)
            · simp only [clauseArcs, aV, bV, lV, List.mem_cons, List.not_mem_nil, or_false,
                Prod.mk.injEq] at h; omega
            · left
              unfold litSegArcs at h
              have heq : r' = r := by
                split at h <;>
                · simp only [aV, bV, lV, rV, List.mem_cons, List.not_mem_nil, or_false,
                    Prod.mk.injEq] at h; omega
              subst heq
              unfold w1
              split at h <;> rename_i hpol <;>
              · simp only [hpol, ↓reduceIte, Bool.false_eq_true, aV, bV, lV, rV, List.mem_cons,
                  List.not_mem_nil, or_false, Prod.mk.injEq] at h ⊢; omega
            · right
              unfold litLinkArcs at h
              rw [List.mem_append] at h
              rcases h with h | h
              · split at h
                · rename_i hfr'
                  simp only [topV, lV, List.mem_cons, List.not_mem_nil, or_false,
                    Prod.mk.injEq] at h
                  have : r' = r := by omega
                  subst this; exact (hfr hfr').elim
                · simp at h
              · split at h
                · rename_i hnxt'
                  simp only [rV, lV, List.mem_cons, List.not_mem_nil, or_false,
                    Prod.mk.injEq] at h
                  have heqn : nextOcc L r' = r := by omega
                  have hp' : r' = p := nextOcc_inj hr' (hpr.trans hr) hnxt'
                    (hp_nxt.symm ▸ hr) (heqn.trans hp_nxt.symm)
                  subst hp'; unfold rV; omega
                · simp only [topV, rV, lV, List.mem_cons, List.not_mem_nil, or_false,
                    Prod.mk.injEq] at h; omega
          · rintro (rfl | rfl)
            · refine .inr (.inl ⟨r, hr, ?_⟩)
              unfold litSegArcs w1; split <;> simp
            · refine .inr (.inr ⟨p, hpr.trans hr, ?_⟩)
              simp [litLinkArcs, hp_nxt, hr]
      · -- `v = rV r`: one out-neighbour from `litSegArcs L r` (`lV r` or `aV r`), and one from
        -- `litLinkArcs L r` (`lV (nextOcc L r)` or `topV M (varIdx L (firstOcc L r) + 1)`).
        let w1 := if litPol L r then lV r else aV r
        let w2 := if nextOcc L r < L.length then lV (nextOcc L r)
                  else topV L.length (varIdx L (firstOcc L r) + 1)
        have hw2_lt : w2 < digraphN L := by
          unfold w2; split
          · unfold lV digraphN; omega
          · have := hvarlt hr; unfold topV digraphN; omega
        have hne12 : w1 ≠ w2 := by
          simp only [w1, w2]
          have hgt := (nextOcc_spec hr).1
          split <;> split <;> (simp only [aV, lV, topV]; omega)
        refine ⟨w1, w2, by simp only [w1]; split <;> (simp only [aV, lV, digraphN]; omega),
          hw2_lt, hne12, fun w => ?_⟩
        rw [mem_digraphArcs]
        constructor
        · rintro (⟨j', _, h⟩ | ⟨r', _, h⟩ | ⟨r', hr', h⟩)
          · simp only [clauseArcs, aV, bV, rV, List.mem_cons, List.not_mem_nil, or_false,
              Prod.mk.injEq] at h; omega
          · left
            unfold litSegArcs at h
            have heq : r' = r := by
              split at h <;>
              · simp only [aV, bV, lV, rV, List.mem_cons, List.not_mem_nil, or_false,
                  Prod.mk.injEq] at h; omega
            subst heq
            unfold w1
            split at h <;> rename_i hpol <;>
            · simp only [hpol, ↓reduceIte, Bool.false_eq_true, aV, bV, lV, rV, List.mem_cons,
                List.not_mem_nil, or_false, Prod.mk.injEq] at h ⊢; omega
          · right
            unfold litLinkArcs at h
            rw [List.mem_append] at h
            rcases h with h | h
            · split at h
              · simp only [topV, lV, rV, List.mem_cons, List.not_mem_nil, or_false,
                  Prod.mk.injEq] at h; omega
              · simp at h
            · unfold w2
              split at h <;> rename_i hn'
              · simp only [rV, lV, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
                obtain rfl : r' = r := by omega
                simp only [hn', ↓reduceIte, lV]; omega
              · simp only [topV, rV, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
                obtain rfl : r' = r := by omega
                simp only [hn', ↓reduceIte, topV]; omega
        · rintro (rfl | rfl)
          · refine .inr (.inl ⟨r, hr, ?_⟩)
            unfold litSegArcs w1; split <;> simp
          · refine .inr (.inr ⟨r, hr, ?_⟩)
            unfold litLinkArcs w2
            by_cases hn' : nextOcc L r < L.length <;> simp [hn']
    · -- `v = topV M i` for `i < numVars L`: out-neighbours are `lV f` and `rV l`.
      let i := v - 4 * L.length
      have hi : i < numVars L := by
        unfold digraphN at hv; unfold digraphT topV at hvt; omega
      have hveq : v = topV L.length i := by unfold topV; omega
      obtain ⟨f, hf, hff, hfi⟩ := varIdx_surj L L.length i hi
      obtain ⟨l, hl, hlf, hln⟩ := exists_lastOcc hf hff
      refine ⟨lV f, rV l, by unfold lV digraphN; omega, by unfold rV digraphN; omega,
        by unfold lV rV; omega, fun w => ?_⟩
      rw [hveq, mem_digraphArcs]
      constructor
      · rintro (⟨j', _, h⟩ | ⟨r', _, h⟩ | ⟨r', hr', h⟩)
        · simp only [clauseArcs, aV, bV, topV, List.mem_cons, List.not_mem_nil, or_false,
            Prod.mk.injEq] at h; omega
        · unfold litSegArcs at h
          split at h <;>
          · simp only [aV, bV, lV, rV, topV, List.mem_cons, List.not_mem_nil, or_false,
              Prod.mk.injEq] at h; omega
        · unfold litLinkArcs at h
          rw [List.mem_append] at h
          rcases h with h | h
          · left
            split at h
            · rename_i hfr'
              simp only [topV, lV, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
              have hvidx : varIdx L r' = i := by omega
              obtain rfl : r' = f := varIdx_inj hfr' hff (hvidx.trans hfi.symm)
              unfold lV; omega
            · simp at h
          · right
            split at h
            · simp only [rV, lV, topV, List.mem_cons, List.not_mem_nil, or_false,
                Prod.mk.injEq] at h; omega
            · rename_i hnl'
              simp only [topV, rV, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
              have hvidx : varIdx L (firstOcc L r') = i := by omega
              have hf' : firstOcc L r' = f :=
                varIdx_inj (firstOcc_spec L r').2.2.1 hff (hvidx.trans hfi.symm)
              have hnl'' : nextOcc L r' = L.length := by
                have := (nextOcc_spec hr').2.1; omega
              obtain rfl : r' = l := lastOcc_unique hr' hl (hf'.trans hlf.symm) hnl'' hln
              unfold rV; omega
      · rintro (rfl | rfl)
        · refine .inr (.inr ⟨f, hf, ?_⟩)
          simp [litLinkArcs, hff, hfi]
        · refine .inr (.inr ⟨l, hl, ?_⟩)
          simp [litLinkArcs, hln, hlf, hfi]


end MetaMathlibExt.Complexity.NPComplete.HamiltonianPathCubic.Internal
