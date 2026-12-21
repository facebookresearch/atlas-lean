/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.HamiltonianCircuitBipartiteDefs
import CSLibExt.Computability.Complexity.Karp.HamPathComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Stacks.ClosestBinarySucc
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# SAT reduces to HAMILTONIAN CIRCUIT for bipartite graphs

This module proves `satDec_polyManyOneRed_hamiltonianCircuitBipartite`.

The reduction composes the polynomial-time reduction from SAT to HAMPATH with a conversion of a
directed `s`-`t` HAMPATH instance on `n` vertices into an undirected graph on `4 * n + 2`
vertices. Vertex `v` becomes the path `4v + 2, 4v + 3, 4v + 4, 4v + 5`, an arc `(u, v)` becomes the
edge `{4u + 5, 4v + 2}`, and the two extra vertices `0` and `1` close the circuit through the
edges `{4t + 5, 0}`, `{0, 1}` and `{1, 4s + 2}`. Every edge joins vertices of different parity,
so the graph is bipartite, and its Hamiltonian circuits are exactly the expansions of the
Hamiltonian paths from `s` to `t`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitBipartite

open HamiltonianCycleUndirected
  (HamiltonianCycleUndirectedInstance Graph HamiltonianCycleUndirectedFeasible)

section Helpers

open Cslib.Complexity.Karp Cslib.CookLevin
open BitstringEncoding SimpleGraph

private def strip (v : ℕ) : List (ℕ × ℕ) :=
  [(4 * v + 2, 4 * v + 3), (4 * v + 3, 4 * v + 4), (4 * v + 4, 4 * v + 5)]

private def arcEdge (e : ℕ × ℕ) : ℕ × ℕ := (4 * e.1 + 5, 4 * e.2 + 2)

private def edges (s t n : ℕ) (es : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (0, 1) :: (1, 4 * s + 2) :: (4 * t + 5, 0) ::
    ((List.range n).reverse.flatMap strip ++ es.map arcEdge)

private abbrev graphData (s t n : ℕ) (es : List (ℕ × ℕ)) : HamiltonianCycleUndirectedInstance :=
  (4 * n + 2, edges s t n es)

private def link (es : List (ℕ × ℕ)) (a b : ℕ) : Prop := (a, b) ∈ es ∨ (b, a) ∈ es

variable {s t n a b : ℕ} {es : List (ℕ × ℕ)}

private theorem rest_cases (h : (a, b) ∈ (List.range n).reverse.flatMap strip ++ es.map arcEdge) :
    (∃ x y, (x, y) ∈ es ∧ a = 4 * x + 5 ∧ b = 4 * y + 2) ∨
    (∃ x < n, (a = 4 * x + 2 ∧ b = 4 * x + 3) ∨ (a = 4 * x + 3 ∧ b = 4 * x + 4) ∨
        (a = 4 * x + 4 ∧ b = 4 * x + 5)) := by
  simp only [strip, arcEdge, List.mem_append, List.mem_flatMap, List.mem_reverse, List.mem_range,
    List.mem_cons, List.not_mem_nil, or_false, List.mem_map, Prod.exists, Prod.mk.injEq] at h
  rcases h with ⟨x, hx, h⟩ | ⟨x, y, he, h₁, h₂⟩
  · exact .inr ⟨x, hx, h⟩
  · exact .inl ⟨x, y, he, h₁.symm, h₂.symm⟩

private theorem edge_cases (h : (a, b) ∈ edges s t n es) :
    (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 4 * s + 2) ∨ (a = 4 * t + 5 ∧ b = 0) ∨
    (∃ x y, (x, y) ∈ es ∧ a = 4 * x + 5 ∧ b = 4 * y + 2) ∨
    (∃ x < n, (a = 4 * x + 2 ∧ b = 4 * x + 3) ∨ (a = 4 * x + 3 ∧ b = 4 * x + 4) ∨
        (a = 4 * x + 4 ∧ b = 4 * x + 5)) := by
  simp only [edges, List.mem_cons, Prod.mk.injEq] at h
  rcases h with h | h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (rest_cases h)))

private theorem mem_strip (hv : a < n) : ∀ e ∈ strip a, e ∈ edges s t n es := by
  intro e he
  simp only [edges, List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_reverse,
    List.mem_range]
  exact .inr (.inr (.inr (.inl ⟨a, hv, he⟩)))

private theorem mem_arc (h : (a, b) ∈ es) : (4 * a + 5, 4 * b + 2) ∈ edges s t n es := by
  simp only [edges, List.mem_cons, List.mem_append]
  exact .inr (.inr (.inr (.inr (List.mem_map.mpr ⟨(a, b), h, rfl⟩))))

private theorem edges_nodup (hes : es.Nodup) : (edges s t n es).Nodup := by
  have hst : ((List.range n).reverse.flatMap strip).Nodup := by
    refine List.nodup_flatMap.mpr ⟨fun v _ => ?_, List.pairwise_reverse.mpr
      (List.pairwise_lt_range.imp fun {i j} hij => ?_)⟩
    · simp only [strip, List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
        Prod.mk.injEq, or_false, and_true, not_false_eq_true]
      omega
    · rintro ⟨u, v⟩ hu hv
      simp only [strip, List.mem_cons, List.not_mem_nil, Prod.mk.injEq, or_false] at hu hv
      omega
  have har : (es.map arcEdge).Nodup := by
    refine hes.map fun ⟨a, b⟩ ⟨c, d⟩ h => ?_
    simp only [arcEdge, Prod.mk.injEq] at h ⊢
    omega
  have hr : ((List.range n).reverse.flatMap strip ++ es.map arcEdge).Nodup := by
    refine List.nodup_append.mpr ⟨hst, har, ?_⟩
    rintro ⟨u, v⟩ hu ⟨u', v'⟩ hv he
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    simp only [List.mem_flatMap, List.mem_map] at hu hv
    obtain ⟨x, -, hx⟩ := hu
    obtain ⟨⟨y, z⟩, -, hy⟩ := hv
    simp only [strip, arcEdge, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hx hy
    omega
  have hn (e : ℕ × ℕ) (he : e ∈ (List.range n).reverse.flatMap strip ++ es.map arcEdge) :
      2 ≤ e.1 ∧ 2 ≤ e.2 := by
    obtain ⟨u, v⟩ := e
    rcases rest_cases he with ⟨x, y, -, h⟩ | ⟨x, -, h⟩ <;> dsimp only <;> omega
  refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, hr⟩⟩⟩
  · simp only [List.mem_cons, Prod.mk.injEq, not_or]
    refine ⟨by omega, by omega, fun h => ?_⟩
    have := hn _ h
    dsimp only at this
    omega
  · simp only [List.mem_cons, Prod.mk.injEq, not_or]
    refine ⟨by omega, fun h => ?_⟩
    have := hn _ h
    dsimp only at this
    omega
  · intro h
    have := hn _ h
    dsimp only at this
    omega

private theorem edge_bound (hs : s < n) (ht : t < n)
    (he : ∀ e ∈ es, e.1 < n ∧ e.2 < n) (h : (a, b) ∈ edges s t n es) :
    a < 4 * n + 2 ∧ b < 4 * n + 2 ∧ a % 2 ≠ b % 2 := by
  rcases edge_cases h with h | h | h | ⟨x, y, hxy, h⟩ | ⟨x, hx, h⟩
  · omega
  · omega
  · omega
  · have : x < n ∧ y < n := he _ hxy
    omega
  · omega

private theorem shape (h : (a, b) ∈ edges s t n es) :
    (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 4 * s + 2) ∨ (a = 4 * t + 5 ∧ b = 0) ∨
    (a ≥ 5 ∧ a % 4 = 1 ∧ b % 4 = 2 ∧ ((a - 5) / 4, (b - 2) / 4) ∈ es) ∨
    (a ≥ 2 ∧ a % 4 ≠ 1 ∧ b = a + 1) := by
  rcases edge_cases h with h | h | h | ⟨x, y, hxy, h⟩ | ⟨x, _, h⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · refine .inr (.inr (.inr (.inl ⟨by omega, by omega, by omega, ?_⟩)))
    rwa [show (a - 5) / 4 = x by omega, show (b - 2) / 4 = y by omega]
  · exact .inr (.inr (.inr (.inr (by omega))))

private theorem well (hs : s < n) (ht : t < n) (hes : es.Nodup)
    (he : ∀ e ∈ es, e.1 < n ∧ e.2 < n) : WellFormed (graphData s t n es) := by
  constructor
  · refine ⟨by change 0 < 4 * n + 2; omega, edges_nodup hes, ?_⟩
    rintro ⟨x, y⟩ h
    change (x, y) ∈ edges s t n es at h
    obtain ⟨hx, hy, hp⟩ := edge_bound hs ht he h
    refine ⟨hx, hy, by change x ≠ y; omega, ?_⟩
    change (y, x) ∉ edges s t n es
    intro hr
    have hf := shape h
    have hb := shape hr
    omega
  · refine ⟨Coloring.mk (fun i => ⟨i.val % 2, by omega⟩) ?_⟩
    intro i j hij eq
    have h := congrArg Fin.val eq
    change i.val % 2 = j.val % 2 at h
    rcases hij.2 with e | e
    · exact (edge_bound hs ht he e).2.2 h
    · exact (edge_bound hs ht he e).2.2 h.symm

private def block (v : ℕ) := [4 * v + 2, 4 * v + 3, 4 * v + 4, 4 * v + 5]
private theorem block_info (p : List ℕ) (hp : p.Nodup) (hb : ∀ x ∈ p, x < n) :
    (p.flatMap block).Nodup ∧ (p.flatMap block).length = 4 * p.length ∧
    ∀ x ∈ p.flatMap block, 2 ≤ x ∧ x < 4 * n + 2 := by
  induction p with
  | nil => simp
  | cons v p ih =>
    obtain ⟨hv, hd⟩ := List.nodup_cons.mp hp
    obtain ⟨hn, hl, hm⟩ := ih hd (fun x hx => hb x (by simp [hx]))
    have h := hb v (by simp)
    rw [List.flatMap_cons]
    refine ⟨List.nodup_append'.mpr ⟨?_, hn, ?_⟩, ?_, ?_⟩
    · simp [block]
    · intro x hx hy
      obtain ⟨y, hy, hxy⟩ := List.mem_flatMap.mp hy
      have hne : v ≠ y := fun he => hv (he ▸ hy)
      simp only [block, List.mem_cons, List.not_mem_nil, or_false] at hx hxy
      omega
    · rw [List.length_append, hl, List.length_cons]
      change 4 + _ = _
      omega
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · simp [block] at hx
        omega
      · exact hm x hx

private theorem expand (ht : t < n) (v : ℕ) (p : List ℕ) (hl : (v :: p).getLast? = some t)
    (hc : (v :: p).IsChain (Cslib.Complexity.Path.arc n es)) :
    ((v :: p).flatMap block).IsChain (link (edges s t n es)) ∧
    ((v :: p).flatMap block).getLast? = some (4 * t + 5) := by
  induction p generalizing v with
  | nil =>
    simp only [List.getLast?_singleton, Option.some.injEq] at hl
    subst v
    have hm := mem_strip (s := s) (t := t) (es := es) ht
    simp only [List.flatMap_cons, List.flatMap_nil, block, List.append_nil,
      List.isChain_cons_cons, List.getLast?_cons_cons]
    exact ⟨⟨.inl (hm _ (by simp [strip])), .inl (hm _ (by simp [strip])),
      .inl (hm _ (by simp [strip])), List.isChain_singleton _⟩, rfl⟩
  | cons w p ih =>
    rw [List.isChain_cons_cons] at hc
    rw [List.getLast?_cons_cons] at hl
    obtain ⟨hr, hend⟩ := ih w hl hc.2
    have hm := mem_strip (s := s) (t := t) (es := es) hc.1.2.1
    have ha := mem_arc (s := s) (t := t) (n := n) hc.1.1
    simp only [List.flatMap_cons, block, List.cons_append, List.nil_append,
      List.isChain_cons_cons, List.getLast?_cons_cons] at hr hend ⊢
    exact ⟨⟨.inl (hm _ (by simp [strip])), .inl (hm _ (by simp [strip])),
      .inl (hm _ (by simp [strip])), .inl ha, hr⟩, hend⟩
private theorem forward (hs : s < n) (ht : t < n)
    (he : ∀ e ∈ es, e.1 < n ∧ e.2 < n) {p : List ℕ} (hp : IsHamPath n es s t p) :
    (Graph (graphData s t n es)).IsHamiltonian := by
  obtain ⟨hd, hl, hb, hh, hz, hc⟩ := hp
  obtain _ | ⟨v, p⟩ := p
  · simp at hh
  simp only [List.head?_cons, Option.some.injEq] at hh
  subst v
  obtain ⟨hd', hl', hb'⟩ := block_info _ hd hb
  obtain ⟨hc', hz'⟩ := expand (s := s) ht s p hz hc
  let l := 0 :: 1 :: (s :: p).flatMap block
  have ld : l.Nodup := by
    simp only [l, List.nodup_cons, List.mem_cons]
    exact ⟨fun h => h.elim (by omega) (fun h => by have := hb' _ h; omega),
      fun h => by have := hb' _ h; omega, hd'⟩
  have lc : l.IsChain (link (edges s t n es)) := by
    refine .cons_cons (.inl (by simp [edges])) ?_
    exact .cons_cons (.inl (by simp [edges])) hc'
  have lb : ∀ x ∈ l, x < 4 * n + 2 := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · omega
    rcases List.mem_cons.mp hx with rfl | hx
    · omega
    exact (hb' _ hx).2
  let G : SimpleGraph (Fin (4 * n + 2)) := Graph (graphData s t n es)
  let q : List (Fin (4 * n + 2)) := l.pmap Fin.mk lb
  have eq : q.map Fin.val = l := by simp [q, List.map_pmap]
  have qc : q.IsChain G.Adj := by
    apply List.isChain_pmap_of_isChain (f := Fin.mk) _ lc lb
    intro a b ha hb hab
    refine ⟨fun e => ?_, hab⟩
    have heq : a = b := congrArg Fin.val e
    subst b
    rcases hab with h | h <;> exact (edge_bound hs ht he h).2.2 rfl
  have qn : q ≠ [] := by intro h; have := congrArg List.length eq; simp [h, l] at this
  let w := Walk.ofSupport q qn qc
  have hw : w.support = q := Walk.support_ofSupport qn qc
  have len : w.length + 1 = 4 * n + 2 := by
    rw [← w.length_support, hw, ← List.length_map (f := Fin.val), eq]
    simp only [l, List.length_cons, hl', hl]
  have path : w.IsHamiltonian := by
    rw [Walk.isHamiltonian_iff_isPath_and_length_eq, Walk.isPath_def, hw]
    refine ⟨List.Nodup.of_map Fin.val (eq.symm ▸ ld), ?_⟩
    rw [Fintype.card_fin]
    omega
  apply path.isHamiltonian_of_adj _ (by omega)
  have hq : (q.head qn).val = 0 := by
    have e := congrArg List.head? eq
    rw [List.head?_map, List.head?_eq_some_head qn] at e
    exact Option.some.inj e
  have zq : (q.getLast qn).val = 4 * t + 5 := by
    have e := congrArg List.getLast? eq
    rw [List.getLast?_map, List.getLast?_eq_getLast_of_ne_nil qn] at e
    have h : l.getLast? = some (4 * t + 5) := hz'
    rw [h] at e
    exact Option.some.inj e
  exact ⟨fun h => by have := congrArg Fin.val h; omega,
    .inr (by change ((q.getLast qn).val, (q.head qn).val) ∈ edges s t n es
             simp [hq, zq, edges])⟩

private theorem neighbors (h : link (edges s t n es) a b) :
    (a = 0 → b = 1 ∨ b = 4 * t + 5) ∧ (a = 1 → b = 0 ∨ b = 4 * s + 2) ∧
    (∀ x, a = 4 * x + 3 → b = 4 * x + 2 ∨ b = 4 * x + 4) ∧
    (∀ x, a = 4 * x + 4 → b = 4 * x + 3 ∨ b = 4 * x + 5) := by
  rcases h with h | h <;> have := shape h <;>
    refine ⟨by omega, by omega, fun x => by omega, fun x => by omega⟩

private theorem next_exit {x : ℕ} (h : link (edges s t n es) (4 * x + 5) b)
    (h0 : b ≠ 0) (hne : b ≠ 4 * x + 4) : ∃ y, b = 4 * y + 2 ∧ (x, y) ∈ es := by
  rcases h with h | h
  · rcases shape h with h | h | h | h | h
    · omega
    · omega
    · omega
    · refine ⟨(b - 2) / 4, by omega, ?_⟩
      have he := h.2.2.2
      rwa [show (4 * x + 5 - 5) / 4 = x by omega] at he
    · omega
  · have := shape h
    omega

-- An interior vertex has two distinct neighbors on a simple path.
private theorem interior {R : ℕ → ℕ → Prop} {z x : ℕ} {l : List ℕ}
    (hc : (a :: l).IsChain R) (hd : (a :: l).Nodup)
    (hl : (a :: l).getLast? = some z) (hx : x ∈ l) (hn : x ≠ z) :
    ∃ u v, u ∈ a :: l ∧ v ∈ l ∧ R u x ∧ R x v ∧ u ≠ v := by
  induction l generalizing a with
  | nil => simp at hx
  | cons b l ih =>
    rw [List.isChain_cons_cons] at hc
    rw [List.nodup_cons] at hd
    rw [List.getLast?_cons_cons] at hl
    rcases List.mem_cons.mp hx with rfl | hx
    · cases l with
      | nil => simp_all
      | cons c l =>
        exact ⟨a, c, by simp, by simp, hc.1, (List.isChain_cons_cons.mp hc.2).1,
          fun he => hd.1 (by simp [he])⟩
    · obtain ⟨u, v, hu, hv, h⟩ := ih hc.2 hd.2 hl hx
      exact ⟨u, v, List.mem_cons_of_mem _ hu, List.mem_cons_of_mem _ hv, h⟩

private theorem forced {x : ℕ} {l : List ℕ}
    (hc : ((4 * x + 2) :: l).IsChain (link (edges s t n es))) (hd : ((4 * x + 2) :: l).Nodup)
    (hl : ((4 * x + 2) :: l).getLast? = some (4 * t + 5)) (hm : 4 * x + 3 ∈ l) :
    ∃ r, l = (4 * x + 3) :: (4 * x + 4) :: (4 * x + 5) :: r := by
  cases l with
  | nil => simp at hm
  | cons a l =>
    rw [List.isChain_cons_cons] at hc
    rw [List.nodup_cons] at hd
    rw [List.getLast?_cons_cons] at hl
    have ha : a = 4 * x + 3 := by
      rcases List.mem_cons.mp hm with h | hm
      · exact h.symm
      obtain ⟨u, v, hu, hv, h₁, h₂, hne⟩ := interior hc.2 hd.2 hl hm (by omega)
      have h₃ := (neighbors (s := s) (t := t) (es := es)
        (a := 4 * x + 3) (b := u) (Or.symm h₁)).2.2.1 x rfl
      have h₄ := (neighbors h₂).2.2.1 x rfl
      have h₅ : u ≠ 4 * x + 2 := fun h => hd.1 (h ▸ hu)
      have h₆ : v ≠ 4 * x + 2 := fun h => hd.1 (List.mem_cons_of_mem _ (h ▸ hv))
      omega
    subst a
    cases l with
    | nil => simp at hl; omega
    | cons b l =>
      rw [List.getLast?_cons_cons] at hl
      obtain ⟨hab, hc⟩ := List.isChain_cons_cons.mp hc.2
      have hb := (neighbors hab).2.2.1 x rfl
      have hne : b ≠ 4 * x + 2 := fun h => hd.1 (by simp [h])
      have : b = 4 * x + 4 := by omega
      subst b
      cases l with
      | nil => simp at hl; omega
      | cons c r =>
        have h := (neighbors (List.isChain_cons_cons.mp hc).1).2.2.2 x rfl
        have hn : c ≠ 4 * x + 3 := fun e => (List.nodup_cons.mp hd.2).1 (by simp [e])
        exact ⟨r, by rw [show c = 4 * x + 5 by omega]⟩

private theorem compress (k x : ℕ) (l : List ℕ) (hk : l.length < k)
    (hc : ((4 * x + 2) :: l).IsChain (link (edges s t n es))) (hd : ((4 * x + 2) :: l).Nodup)
    (hl : ((4 * x + 2) :: l).getLast? = some (4 * t + 5))
    (hb : ∀ a ∈ (4 * x + 2) :: l, 2 ≤ a ∧ a < 4 * n + 2)
    (hm : ∀ y, 4 * y + 2 ∈ (4 * x + 2) :: l → 4 * y + 3 ∈ (4 * x + 2) :: l) :
    ∃ p, (x :: p).flatMap block = (4 * x + 2) :: l ∧ (x :: p).Nodup ∧
      (∀ y ∈ x :: p, y < n) ∧ (x :: p).getLast? = some t ∧
      (x :: p).IsChain (Cslib.Complexity.Path.arc n es) := by
  induction k generalizing x l with
  | zero => omega
  | succ k ih =>
    have hx : x < n := by have := hb _ (List.mem_cons_self ..); omega
    have h := List.mem_cons.mp (hm x (by simp))
    obtain ⟨r, rfl⟩ := forced hc hd hl (h.resolve_left (by omega))
    simp only [List.getLast?_cons_cons] at hl
    simp only [List.nodup_cons] at hd
    simp only [List.isChain_cons_cons] at hc
    cases r with
    | nil =>
      simp at hl
      have : x = t := by omega
      exact ⟨[], rfl, by simp, by simpa using hx, by simp [this], by simp⟩
    | cons b r =>
      have hb' : ∀ a ∈ b :: r, 2 ≤ a ∧ a < 4 * n + 2 :=
        fun a ha => hb a (by
          simp only [List.mem_cons]; exact .inr (.inr (.inr (.inr (List.mem_cons.mp ha)))))
      have hne : b ≠ 4 * x + 4 := fun e => hd.2.2.1 (by simp [e])
      obtain ⟨y, rfl, he⟩ := next_exit (List.isChain_cons_cons.mp hc.2.2.2).1
        (by have := hb' b (by simp); omega) hne
      have hm' : ∀ z, 4 * z + 2 ∈ (4 * y + 2) :: r → 4 * z + 3 ∈ (4 * y + 2) :: r := by
        intro z hz
        have hzx : z ≠ x := by
          rintro rfl
          exact hd.1 (by simp only [List.mem_cons]; exact .inr (.inr (.inr (List.mem_cons.mp hz))))
        have hu := hm z (by
          simp only [List.mem_cons]; exact .inr (.inr (.inr (.inr (List.mem_cons.mp hz)))))
        simp only [List.mem_cons] at hu ⊢
        rcases hu with h | h | h | h | h <;> omega
      obtain ⟨p, eq, nd, bd, last, chain⟩ := ih y r (by simp at hk; omega)
        (List.isChain_cons_cons.mp hc.2.2.2).2 hd.2.2.2.2
        (by simpa only [List.getLast?_cons_cons] using hl) hb' hm'
      refine ⟨y :: p, ?_, List.nodup_cons.mpr ⟨?_, nd⟩,
        List.forall_mem_cons.mpr ⟨hx, bd⟩, ?_, .cons_cons ⟨he, hx, bd _ (by simp)⟩ chain⟩
      · rw [List.flatMap_cons, eq]
        rfl
      · intro hu
        have hv : 4 * x + 2 ∈ (y :: p).flatMap block :=
          List.mem_flatMap.mpr ⟨x, hu, by simp [block]⟩
        rw [eq] at hv
        exact hd.1 (by simp only [List.mem_cons]; exact .inr (.inr (.inr (List.mem_cons.mp hv))))
      · rw [List.getLast?_cons_cons, last]

private theorem oriented (l : List ℕ) (hc : l.IsChain (link (edges s t n es)))
    (hd : l.Nodup) (hl : l.length = 4 * n + 1)
    (hh : l.head? = some 1) (hz : l.getLast? = some (4 * t + 5))
    (hb : ∀ a ∈ l, 0 < a ∧ a < 4 * n + 2) (hm : ∀ a, 0 < a → a < 4 * n + 2 → a ∈ l) :
    ∃ p, IsHamPath n es s t p := by
  cases l with
  | nil => simp at hh
  | cons a l =>
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst a
    cases l with
    | nil => simp at hz
    | cons b l =>
      rw [List.nodup_cons] at hd
      rw [List.isChain_cons_cons] at hc
      rw [List.getLast?_cons_cons] at hz
      have h := (neighbors hc.1).2.1 rfl
      have hb' : ∀ a ∈ b :: l, 2 ≤ a ∧ a < 4 * n + 2 := by
        intro a ha
        have := hb a (List.mem_cons_of_mem _ ha)
        have hne : a ≠ 1 := fun e => hd.1 (e ▸ ha)
        omega
      have : b = 4 * s + 2 := h.resolve_left (by have := hb' _ (List.mem_cons_self ..); omega)
      subst b
      obtain ⟨p, eq, nd, bd, last, chain⟩ := compress (l.length + 1) s l (by omega)
        hc.2 hd.2 hz hb' (by
          intro y hy
          have := hb' _ hy
          exact (List.mem_cons.mp (hm (4 * y + 3) (by omega) (by omega))).resolve_left (by omega))
      have hlen := (block_info _ nd bd).2.1
      rw [eq] at hlen
      exact ⟨_, nd, by simp only [List.length_cons] at hl hlen ⊢; omega, bd, rfl, last, chain⟩

private theorem backward (ht : t < n) (h : (Graph (graphData s t n es)).IsHamiltonian) :
    ∃ p, IsHamPath n es s t p := by
  let G : SimpleGraph (Fin (4 * n + 2)) := Graph (graphData s t n es)
  change G.IsHamiltonian at h
  let : Nontrivial (Fin (4 * n + 2)) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩,
    fun e => Nat.zero_ne_one (congrArg Fin.val e)⟩⟩
  let zero : Fin (4 * n + 2) := ⟨0, by omega⟩
  obtain ⟨w, hw⟩ := h.exists_isHamiltonianCycle zero
  have hp := hw.isHamiltonian_dropLast
  let q := w.dropLast.support.map Fin.val
  have hd : q.Nodup := (List.nodup_map_iff Fin.val_injective).mpr hp.isPath.support_nodup
  have hl : q.length = 4 * n + 2 := by simp [q, hp.length_support]
  have hc : q.IsChain (link (edges s t n es)) :=
    (List.isChain_map _).mpr (w.dropLast.isChain_adj_support.imp fun _ _ h => h.2)
  have hh : q.head? = some 0 := by
    unfold q
    rw [List.head?_map, List.head?_eq_some_head w.dropLast.support_ne_nil,
      Walk.head_support]
    rfl
  have hz : q.getLast? = some w.penultimate.val := by
    simp only [q, List.getLast?_map, List.getLast?_eq_getLast_of_ne_nil
      w.dropLast.support_ne_nil, Walk.getLast_support, Option.map_some]
  have hb : ∀ a ∈ q, a < 4 * n + 2 := by
    intro a ha
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp ha
    exact v.isLt
  have hm : ∀ a, a < 4 * n + 2 → a ∈ q := fun a ha =>
    List.mem_map.mpr ⟨⟨a, ha⟩, hp.mem_support _, rfl⟩
  have endpt : link (edges s t n es) 0 w.penultimate.val :=
    (w.adj_penultimate hw.not_nil).symm.2
  generalize w.penultimate.val = z at hz endpt
  generalize q = r at hd hl hc hh hz hb hm
  cases r with
  | nil => simp at hh
  | cons a l =>
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst a
    cases l with
    | nil => simp at hz; subst z; have := (neighbors endpt).1 rfl; omega
    | cons b l =>
      rw [List.getLast?_cons_cons] at hz
      rw [List.nodup_cons] at hd
      rw [List.isChain_cons_cons] at hc
      simp only [List.length_cons] at hl
      have hn : b ≠ z := by
        cases l with
        | nil => simp only [List.length_nil] at hl; omega
        | cons c l =>
          rw [List.getLast?_cons_cons] at hz
          rw [List.getLast?_eq_getLast_of_ne_nil (by simp)] at hz
          exact fun e => (List.nodup_cons.mp hd.2).1
            ((Option.some.inj hz).trans e.symm ▸ List.getLast_mem (by simp))
      have bd : ∀ a ∈ b :: l, 0 < a ∧ a < 4 * n + 2 := by
        intro a ha
        exact ⟨Nat.pos_of_ne_zero (fun e => hd.1 (e ▸ ha)), hb a (List.mem_cons_of_mem _ ha)⟩
      have mem : ∀ a, 0 < a → a < 4 * n + 2 → a ∈ b :: l := fun a ha hlt =>
        (List.mem_cons.mp (hm a hlt)).resolve_left (by omega)
      have h₁ := (neighbors hc.1).1 rfl
      have h₂ := (neighbors endpt).1 rfl
      by_cases e : b = 1
      · exact oriented _ hc.2 hd.2 (by simp; omega) (by simp [e]) (by rw [hz]; congr 1; omega)
          bd mem
      · apply oriented (b :: l).reverse (s := s) (t := t) (es := es) (n := n)
        · exact List.isChain_reverse.mpr (hc.2.imp fun _ _ h => Or.symm h)
        · simpa only [List.nodup_reverse] using hd.2
        · simp; omega
        · rw [List.head?_reverse, hz]; congr 1; omega
        · rw [List.getLast?_reverse, List.head?_cons]; congr 1; omega
        · simpa only [List.mem_reverse] using bd
        · simpa only [List.mem_reverse] using mem

open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyConst polyDecode polyEncode)
open ComplexityTheory Turing Function TM2Composition TM2Iteration

-- A pass consumes part of a unary stream and appends a block of binary output.
-- The output can grow by more than a constant, so use the machine's loop bound
-- with a quadratic bound on intermediate lengths.
private structure Tape where
  rest : Bits
  acc : Bits

private instance : BitstringEncoding Tape where
  encode z := delimit z.rest ++ z.acc
  decode x := (undelimit x).map fun p => ⟨p.1, p.2⟩
  decode_encode z := by simp

private theorem tape_len (z : Tape) :
    (bitEncode z).length = 2 * z.rest.length + 1 + z.acc.length := by
  change (delimit z.rest ++ z.acc).length = _
  rw [List.length_append, length_delimit]

private def loop (f : Tape → Tape) (z : Tape) := f^[(bitEncode z).length + 1] z

private theorem loop_poly {f : Tape → Tape} (hf : IsPolyTime f)
    (hb : ∀ z, (f z).rest.length ≤ z.rest.length ∧
      (f z).acc.length ≤ z.acc.length + 100 * (z.rest.length + 1)) :
    IsPolyTime (loop f) := by
  obtain ⟨h⟩ : Nonempty (TM2ComputableInPolyTime bitEncode bitEncode f) := hf
  let L : Polynomial ℕ := Polynomial.X + Polynomial.C 100 * (Polynomial.X + 1) ^ 2
  let T := Polynomial.C 4 * Polynomial.X + Polynomial.C 2 + (Polynomial.X + 1) *
    (h.time.comp L + Polynomial.C 4 * L + Polynomial.C 3)
  refine ⟨{ tm := iterTM h.tm (glue h h)
            inputAlphabet := h.inputAlphabet
            outputAlphabet := h.outputAlphabet
            time := T
            outputsFun := fun b => Classical.choice ?_ }⟩
  set N := (bitEncode b).length with hNdef
  have bound (i : ℕ) : (f^[i] b).rest.length ≤ b.rest.length ∧
      (bitEncode (f^[i] b)).length ≤ N + i * (100 * (N + 1)) := by
    induction i with
    | zero => simp [N]
    | succ i ih =>
      have := hb (f^[i] b)
      rw [iterate_succ_apply', Nat.succ_mul]
      simp only [tape_len] at hNdef ih ⊢
      omega
  let φ := glue h h
  have hN : (inp h b).length = N := by simp [inp, N]
  have P₁ := cnt_loop φ (inp h b) h.tm.initialState none (initList h.tm (inp h b)).stk [] []
    (initList_stk_self _)
  rw [update_initList_stk] at P₁
  have P₂ := rst_loop φ ((inp h b).reverse ++ []) h.tm.initialState none (fun _ => [])
    ((inp h b).reverse ++ [])
  have ht : ((inp h b).reverse ++ []).reverse ++ (fun _ => ([] : List (X h.tm))) h.tm.k₀ =
      inp h b := by simp
  rw [ht, update_nil_eq_initList] at P₂
  obtain ⟨s', hs', P₃⟩ := run_loop h (L.eval N) N b ((inp h b).reverse ++ [])
    (by simp [hN]) (fun i hi => by
      refine (bound i).2.trans ?_
      simp only [L, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
        Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_pow]
      have := Nat.mul_le_mul_right (100 * (N + 1)) hi
      nlinarith)
  refine ⟨⟨⟨s' + (2 * ((inp h b).reverse ++ []).length + 1) +
    (2 * (inp h b).length + 1), ?_⟩, ?_⟩⟩
  · change (flip bind (TM2.step (prog h.tm φ)))^[_]
      (some (initList (iterTM h.tm φ) (inp h b))) =
        some (haltList (iterTM h.tm φ) (out h (f^[N + 1] b)))
    rw [initList_iterTM, haltList_iterTM]
    erw [iterate_add_apply (flip bind (TM2.step (prog h.tm φ))),
      iterate_add_apply (flip bind (TM2.step (prog h.tm φ)))]
    erw [P₁, P₂]
    exact P₃
  · change _ ≤ T.eval N
    simp only [List.length_append, List.length_reverse, List.length_nil, Nat.add_zero, hN]
    simp only [T, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_comp]
    omega

private theorem pid : IsPolyTime (fun x : Bits => x) :=
  ⟨Turing.idComputableInPolyTime bitEncode⟩

private def applyLoop (f : Tape → Tape) (x : Bits) := (loop f ⟨x, []⟩).acc

private theorem applyLoop_poly {f : Tape → Tape} (hf : IsPolyTime f)
    (hb : ∀ z, (f z).rest.length ≤ z.rest.length ∧
      (f z).acc.length ≤ z.acc.length + 100 * (z.rest.length + 1)) :
    IsPolyTime (applyLoop f) := by
  have hi : IsPolyTime (fun x : Bits => Tape.mk x []) := by
    apply polyDecode
    exact polyAppend polyDelimit (polyConst [])
  have he : IsPolyTime Tape.acc := by
    convert polyEncode.comp (polyField false true) using 1
    funext z
    change _ = field false true (delimit z.rest ++ z.acc)
    simp [field_delimit]
  exact (hi.comp (loop_poly hf hb)).comp he

private theorem step_poly {d : Bits → Bits} {a : Bits → Bits → Bits}
    (hd : IsPolyTime d)
    (ha : ∀ {r o : Bits → Bits}, IsPolyTime r → IsPolyTime o →
      IsPolyTime (fun x => a (r x) (o x))) :
    IsPolyTime (fun z : Tape => Tape.mk (d z.rest) (a z.rest z.acc)) := by
  apply polyEncoded (polyAppend (((polyField true false).comp hd).comp polyDelimit)
    (ha (polyField true false) (polyField false true)))
  intro z
  change delimit (d (field true false (delimit z.rest ++ z.acc))) ++
    a (field true false (delimit z.rest ++ z.acc)) (field false true (delimit z.rest ++ z.acc)) =
      delimit (d z.rest) ++ a z.rest z.acc
  simp [field_delimit]

open Cslib.Complexity.ClosestBinarySucc

private def flag (x : Bits) := [!x.isEmpty]

private theorem flag_poly : IsPolyTime flag := by
  let step (_ _ : Bool) : Bool × Bits := (true, [])
  have h (x : Bits) (q : Bool) : scan step (fun b => [b]) q x = [q || !x.isEmpty] := by
    induction x generalizing q <;> simp [scan, step, *]
  convert polyScan step (fun b => [b]) false using 1
  funext x
  simp [flag, h]

private def conditional (inc : Bool) : Option Bool → Bool → Option Bool × Bits
  | none, b => (some b, [])
  | some b, c => if inc then (some (b && c), [xor b c])
    else (some b, if b then [c] else [])

private def finish (inc : Bool) (q : Option Bool) : Bits :=
  if inc && q == some true then [true] else []

private theorem conditional_poly (inc : Bool) {r o : Bits → Bits}
    (hr : IsPolyTime r) (ho : IsPolyTime o) :
    IsPolyTime (fun x => if (r x).isEmpty then (if inc then o x else [])
      else (if inc then incBits (o x) else o x)) := by
  have keep (l : Bits) : scan (conditional true) (finish true) (some false) l = l := by
    induction l with
    | nil => rfl
    | cons b l ih => cases b <;> simp [scan, conditional, ih]
  have carry (l : Bits) : scan (conditional true) (finish true) (some true) l = incBits l := by
    induction l with
    | nil => rfl
    | cons b l ih => cases b <;> simp [scan, conditional, incBits, keep, ih]
  have gate (b : Bool) (l : Bits) :
      scan (conditional false) (finish false) (some b) l = if b then l else [] := by
    induction l with
    | nil => cases b <;> rfl
    | cons c l ih => cases b <;> simp_all [scan, conditional]
  convert (polyAppend (hr.comp flag_poly) ho).comp
    (polyScan (conditional inc) (finish inc) none) using 1
  funext x
  cases inc <;> cases h : (r x).isEmpty <;>
    simp [flag, h, scan, conditional, keep, carry, gate]

private def skip (first : Bool) : Bool → Bool → Bool × Bits
  | false, b => (false, if first then [] else [b])
  | true, b => (b, if first && b then [true] else [])

private def front (x : Bits) := x.takeWhile id
private def more (x : Bits) := (x.dropWhile id).tail

private theorem skip_poly (first : Bool) :
    IsPolyTime (if first then front else more) := by
  have h (x : Bits) : scan (skip first) (fun _ => []) false x = if first then [] else x := by
    induction x with
    | nil => cases first <;> rfl
    | cons b x ih => cases first <;> simp_all [scan, skip]
  convert polyScan (skip first) (fun _ => []) true using 1
  funext x
  induction x with
  | nil => cases first <;> rfl
  | cons b x ih => cases first <;> cases b <;> simp_all [scan, skip, front, more]

private theorem front_poly : IsPolyTime front := skip_poly true
private theorem more_poly : IsPolyTime more := skip_poly false

private theorem tail_poly : IsPolyTime (List.tail (α := Bool)) := by
  let st (q b : Bool) : Bool × Bits := (true, if q then [b] else [])
  have h (x : Bits) : scan st (fun _ => []) true x = x := by
    induction x <;> simp [scan, st, *]
  convert polyScan st (fun _ => []) false using 1
  funext x
  cases x <;> simp [scan, st, h]

private def countStep (z : Tape) : Tape :=
  ⟨z.rest.tail, if z.rest.isEmpty then z.acc else incBits z.acc⟩

private theorem count_poly : IsPolyTime (fun x : Bits => bitEncode x.length) := by
  have step : IsPolyTime countStep := by
    apply step_poly (d := List.tail) (a := fun r o => if r.isEmpty then o else incBits o) tail_poly
    intro r o hr ho
    exact conditional_poly true hr ho
  have size (l : Bits) : (incBits l).length ≤ l.length + 1 := by
    induction l with
    | nil => decide
    | cons b l ih =>
      cases b <;> simp [incBits]
      omega
  have run (r : Bits) (n k : ℕ) (hk : r.length ≤ k) :
      (countStep^[k] ⟨r, bitEncode n⟩).acc = bitEncode (n + r.length) := by
    induction k generalizing r n with
    | zero => simp [List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hk)]
    | succ k ih =>
      rw [iterate_succ_apply]
      cases r with
      | nil => exact ih [] n (by simp)
      | cons b r =>
        change (countStep^[k] ⟨r, incBits (Computability.encodeNat n)⟩).acc = _
        rw [incBits_encodeNat]
        exact (ih r (n + 1) (by simpa using hk)).trans (by congr 1; simp; omega)
  convert applyLoop_poly step (fun z => by
    have := size z.acc
    simp only [countStep, List.length_tail]
    split <;> omega) using 1
  funext x
  have hr := (run x 0 ((bitEncode (Tape.mk x [])).length + 1)
    (by rw [tape_len]; simp; omega)).symm
  rw [Nat.zero_add] at hr
  exact hr

private def emitStep (d e : Bits → Bits) (z : Tape) : Tape :=
  ⟨d z.rest, z.acc ++ (if z.rest.isEmpty then [] else e z.rest)⟩

private theorem emit_poly {d e : Bits → Bits} (hd : IsPolyTime d) (he : IsPolyTime e)
    (hd' : ∀ r, (d r).length ≤ r.length)
    (he' : ∀ r, (e r).length ≤ 100 * (r.length + 1)) :
    IsPolyTime (applyLoop (emitStep d e)) := by
  apply applyLoop_poly
  · apply step_poly (d := d) (a := fun r o => o ++ if r.isEmpty then [] else e r) hd
    intro r o hr ho
    exact polyAppend ho (conditional_poly false hr (hr.comp he))
  · intro z
    refine ⟨hd' _, ?_⟩
    simp only [emitStep, List.length_append]
    split
    · simp
    · exact Nat.add_le_add_left (he' _) _

private theorem emit_done {d e : Bits → Bits} (hd : d [] = []) (o : Bits) (k : ℕ) :
    ((emitStep d e)^[k] ⟨[], o⟩).acc = o := by
  rw [iterate_fixed (show emitStep d e ⟨[], o⟩ = ⟨[], o⟩ by simp [emitStep, hd])]


private def pairBits (u v : ℕ) := delimit (bitEncode (u, v))

private theorem pairBits_poly {u v : Bits → Bits} (hu : IsPolyTime u) (hv : IsPolyTime v)
    (i j : ℕ) : IsPolyTime (fun x => pairBits (4 * (u x).length + i) (4 * (v x).length + j)) := by
  have num {w : Bits → Bits} (hw : IsPolyTime w) (k : ℕ) :
      IsPolyTime (fun x => bitEncode (4 * (w x).length + k)) := by
    convert (polyAppend (polyAppend hw (polyAppend hw (polyAppend hw hw)))
      (polyConst (List.replicate k true))).comp count_poly using 1
    funext x
    simp only [comp_apply, List.length_append, List.length_replicate]
    congr 1
    omega
  exact (polyAppend ((num hu i).comp polyDelimit) (num hv j)).comp polyDelimit

private theorem pairBits_le (u v : ℕ) : (pairBits u v).length ≤ 4 * u + 2 * v + 3 := by
  rw [pairBits, length_delimit, BinaryNatEncoding.bitEncode_pair_nat_length]
  have hu : u.size ≤ u := Nat.size_le.mpr Nat.lt_two_pow_self
  have hv : v.size ≤ v := Nat.size_le.mpr Nat.lt_two_pow_self
  dsimp
  omega

private def internal (x : Bits) :=
  pairBits (4 * x.tail.length + 2) (4 * x.tail.length + 3) ++
    (pairBits (4 * x.tail.length + 3) (4 * x.tail.length + 4) ++
      pairBits (4 * x.tail.length + 4) (4 * x.tail.length + 5))

private def external (x : Bits) :=
  pairBits (4 * (front x).length + 5) (4 * (front (more x)).length + 2)

private def vertices := emitStep List.tail internal
private def arcs := emitStep (more ∘ more) external

private theorem more_le (x : Bits) : (more x).length ≤ x.length := by
  unfold more
  rw [List.length_tail]
  have := congrArg List.length (show x.takeWhile id ++ x.dropWhile id = x from
    List.takeWhile_append_dropWhile)
  rw [List.length_append] at this
  omega

private theorem vertices_poly : IsPolyTime (applyLoop vertices) := by
  apply emit_poly tail_poly (polyAppend (pairBits_poly tail_poly tail_poly 2 3)
    (polyAppend (pairBits_poly tail_poly tail_poly 3 4) (pairBits_poly tail_poly tail_poly 4 5)))
  · simp
  · intro x
    change (internal x).length ≤ _
    unfold internal
    rw [List.length_append, List.length_append]
    have := pairBits_le (4 * x.tail.length + 2) (4 * x.tail.length + 3)
    have := pairBits_le (4 * x.tail.length + 3) (4 * x.tail.length + 4)
    have := pairBits_le (4 * x.tail.length + 4) (4 * x.tail.length + 5)
    rw [List.length_tail] at *
    omega

private theorem arcs_poly : IsPolyTime (applyLoop arcs) := by
  apply emit_poly (more_poly.comp more_poly)
    (pairBits_poly front_poly (more_poly.comp front_poly) 5 2)
  · exact fun x => (more_le _).trans (more_le x)
  · intro x
    apply (pairBits_le _ _).trans
    simp only [comp_apply]
    have h (y : Bits) : (front y).length ≤ y.length := by
      have := congrArg List.length (show y.takeWhile id ++ y.dropWhile id = y from
        List.takeWhile_append_dropWhile)
      rw [List.length_append] at this
      unfold front
      omega
    have := h x
    have := h (more x)
    have := more_le x
    omega

private theorem encode_append (l r : List (ℕ × ℕ)) :
    bitEncode (l ++ r) = bitEncode l ++ bitEncode r := by
  change ((((l ++ r).map bitEncode).map delimit).flatten) =
    ((l.map bitEncode).map delimit).flatten ++ ((r.map bitEncode).map delimit).flatten
  simp

private theorem vertices_run (x o : Bits) (k : ℕ) (hk : x.length ≤ k) :
    (vertices^[k] ⟨x, o⟩).acc =
      o ++ bitEncode ((List.range x.length).reverse.flatMap strip) := by
  induction x generalizing k o with
  | nil =>
    change _ = o ++ []
    rw [List.append_nil]
    exact emit_done (d := List.tail) (e := internal) rfl o k
  | cons b x ih =>
    cases k with
    | zero => simp at hk
    | succ k =>
      rw [iterate_succ_apply]
      change (vertices^[k] ⟨x, o ++ internal (b :: x)⟩).acc = _
      rw [ih _ k (by simpa using hk), List.length_cons, List.range_succ, List.reverse_append,
        List.reverse_singleton, List.singleton_append, List.flatMap_cons, encode_append,
        List.append_assoc]
      have eq : bitEncode (strip x.length) = internal (b :: x) := by
        change _ ++ (_ ++ (_ ++ ([] : Bits))) = _ ++ (_ ++ _)
        rw [List.append_nil]
        rfl
      rw [eq]

private theorem unary (n : ℕ) (r : Bits) :
    front (List.replicate n true ++ false :: r) = List.replicate n true ∧
    more (List.replicate n true ++ false :: r) = r := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih => simp_all [List.replicate_succ, front, more]

private theorem arcs_run (es : List (ℕ × ℕ)) (o : Bits) (k : ℕ)
    (hk : (edgeBits es).length ≤ k) :
    (arcs^[k] ⟨edgeBits es, o⟩).acc = o ++ bitEncode (es.map arcEdge) := by
  induction es generalizing k o with
  | nil =>
    change _ = o ++ []
    rw [List.append_nil]
    exact emit_done (d := more ∘ more) (e := external) rfl o k
  | cons e es ih =>
    obtain ⟨u, v⟩ := e
    have he : edgeBits ((u, v) :: es) = List.replicate u true ++
        false :: (List.replicate v true ++ false :: edgeBits es) := by
      simp [edgeBits, List.append_assoc]
    have hne : edgeBits ((u, v) :: es) ≠ [] := by simp [he]
    have ha : arcs ⟨edgeBits ((u, v) :: es), o⟩ =
        ⟨edgeBits es, o ++ pairBits (4 * u + 5) (4 * v + 2)⟩ := by
      have h0 : (edgeBits ((u, v) :: es)).isEmpty = false := by simpa using hne
      simp only [arcs, emitStep, comp_apply, h0, Bool.false_eq_true, ↓reduceIte, external]
      rw [he, (unary _ _).2, (unary _ _).2, (unary _ _).1, (unary _ _).1]
      simp
    rw [he] at hk
    simp only [List.length_append, List.length_cons, List.length_replicate] at hk
    cases k with
    | zero => omega
    | succ k =>
      rw [iterate_succ_apply, ha, ih _ k (by omega), List.append_assoc]
      rfl

private def convertInst (x : Bits) : Bits :=
  let s := front x
  let t := front (more x)
  let r := more (more x)
  let n := front r
  delimit (bitEncode (4 * n.length + 2)) ++ (pairBits 0 1 ++ (pairBits 1 (4 * s.length + 2) ++
    (pairBits (4 * t.length + 5) 0 ++ (applyLoop vertices n ++ applyLoop arcs (more r)))))

private theorem convert_poly : IsPolyTime convertInst := by
  have hn := (more_poly.comp more_poly).comp front_poly
  have num : IsPolyTime
      (fun x => delimit (bitEncode (4 * (front (more (more x))).length + 2))) := by
    convert ((polyAppend hn (polyAppend hn (polyAppend hn (polyAppend hn
      (polyConst [true, true]))))).comp count_poly).comp polyDelimit using 1
    funext x
    simp only [comp_apply, List.length_append, List.length_cons, List.length_nil]
    congr 2
    omega
  exact polyAppend num (polyAppend (pairBits_poly (polyConst []) (polyConst []) 0 1)
    (polyAppend (pairBits_poly (polyConst []) front_poly 1 2)
      (polyAppend (pairBits_poly (more_poly.comp front_poly) (polyConst []) 5 0)
        (polyAppend (hn.comp vertices_poly) (((more_poly.comp more_poly).comp more_poly).comp
          arcs_poly)))))

private theorem convert_eq (s t n : ℕ) (es : List (ℕ × ℕ)) :
    convertInst (Cslib.Complexity.Path.encodeP s t n es) = bitEncode (graphData s t n es) := by
  have hv (x : Bits) : applyLoop vertices x =
      bitEncode ((List.range x.length).reverse.flatMap strip) := by
    exact vertices_run x [] _ (by rw [tape_len]; simp; omega)
  have ha : applyLoop arcs (edgeBits es) = bitEncode (es.map arcEdge) := by
    exact arcs_run es [] _ (by rw [tape_len]; simp; omega)
  simp only [convertInst, Cslib.Complexity.Path.encodeP, encodeE_eq, (unary _ _).1,
    (unary _ _).2, hv, ha, List.length_replicate, ← encode_append]
  rfl

open Cslib.Logic.LegacyPL

-- Each arc in a diamond has a row endpoint strictly between its two tops.
private theorem diamond_shape (φ : CNF) (i x u v : ℕ) (h : (u, v) ∈ diamondEdges φ i x) :
    let a := hpT φ.length i
    let b := a + 3 * φ.length + 2
    (a < u ∧ u < b ∧ (v < φ.length ∨ a ≤ v ∧ v ≤ b)) ∨
    (a < v ∧ v < b ∧ (u < φ.length ∨ a ≤ u ∧ u ≤ b)) := by
  simp only [diamondEdges, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_flatMap, List.mem_range, List.mem_ite_nil_right, Prod.mk.injEq, hpR, hpT_succ] at h
  dsimp only
  rcases h with (h | ⟨l, hl, h⟩) | ⟨j, hj, ⟨_, h⟩ | ⟨_, h⟩⟩ <;> omega

private theorem diamond_nodup (φ : CNF) (i x : ℕ) (hm : 0 < φ.length) :
    (diamondEdges φ i x).Nodup := by
  have := le_hpT φ.length i
  unfold diamondEdges
  dsimp only
  refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
      Prod.mk.injEq, hpR, hpT_succ, or_false, and_true, not_false_eq_true]
    omega
  · refine List.nodup_flatMap.mpr ⟨fun l _ => ?_,
      List.pairwise_lt_range.imp fun {l k} hl => ?_⟩
    · simp [hpR]
    · rintro ⟨u, v⟩ hu hv
      simp only [List.mem_cons, List.not_mem_nil, Prod.mk.injEq, hpR, or_false] at hu hv
      omega
  · rintro ⟨u, v⟩ hu _ hv rfl
    simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
      Prod.mk.injEq, hpR, hpT_succ, or_false] at hu hv
    obtain ⟨l, hl, hv⟩ := hv
    omega
  · refine List.nodup_flatMap.mpr ⟨fun j _ => ?_,
      List.pairwise_lt_range.imp fun {j k} hj => ?_⟩
    · split <;> split <;> simp [hpR] <;> omega
    · rintro ⟨u, v⟩ hu hv
      simp only [List.mem_append, List.mem_ite_nil_right, List.mem_cons, List.not_mem_nil,
        Prod.mk.injEq, hpR, or_false] at hu hv
      rcases hu with ⟨_, hu⟩ | ⟨_, hu⟩ <;> rcases hv with ⟨_, hv⟩ | ⟨_, hv⟩ <;> omega
  · rintro ⟨u, v⟩ hu _ hv rfl
    simp only [List.mem_append, List.mem_flatMap, List.mem_range, List.mem_ite_nil_right,
      List.mem_cons, List.not_mem_nil, Prod.mk.injEq, hpR, hpT_succ, or_false] at hu hv
    obtain ⟨j, hj, ⟨_, hv⟩ | ⟨_, hv⟩⟩ := hv <;>
      rcases hu with hu | ⟨l, hl, hu⟩ <;> omega

private theorem ham_nodup (φ : CNF) : (hamEdges φ).Nodup := by
  by_cases h : φ = []
  · subst φ
    exact List.nodup_nil
  refine List.nodup_flatMap.mpr ⟨fun i _ => diamond_nodup φ i _ (List.length_pos_iff.mpr h),
    List.pairwise_lt_range.imp fun {i j} hij => ?_⟩
  rintro ⟨u, v⟩ hu hv
  have := hpT_add_le (m := φ.length) hij
  have := le_hpT φ.length i
  have := diamond_shape φ i _ u v hu
  have := diamond_shape φ j _ u v hv
  dsimp only at *
  omega

variable {s t n : ℕ} {es : List (ℕ × ℕ)}

private theorem correct (hs : s < n) (ht : t < n) (hes : es.Nodup)
    (he : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    hamiltonianCircuitBipartiteDec (bitEncode (graphData s t n es)) = true ↔
      ∃ p, IsHamPath n es s t p := by
  have hw := well hs ht hes he
  simp only [hamiltonianCircuitBipartiteDec, bitDecode_bitEncode, decide_eq_true_eq]
  constructor
  · rintro ⟨-, -, h⟩
    exact backward ht h
  · rintro ⟨p, hp⟩
    exact ⟨hw, by change 3 ≤ 4 * n + 2; omega, forward hs ht he hp⟩

private theorem reduceHam_shape (x : Bits) : ∃ s t n : ℕ, ∃ es : List (ℕ × ℕ), s < n ∧ t < n ∧
    es.Nodup ∧ (∀ e ∈ es, e.1 < n ∧ e.2 < n) ∧
      reduceHam x = Cslib.Complexity.Path.encodeP s t n es := by
  unfold reduceHam
  split
  · next φ _ =>
    refine ⟨_, _, _, hamEdges φ, ?_, Nat.lt_succ_self _, ham_nodup φ, fun e he => ?_, rfl⟩
    · exact Nat.lt_succ_of_le (hpT_mono (Nat.zero_le _))
    · have := EmitHam.hamEdges_bound φ e he
      omega
  · exact ⟨0, 0, 2, [], by omega, by omega, List.nodup_nil, by simp, rfl⟩

end Helpers

open Cslib.Complexity.Karp in
/-- **SAT reduces to HAMILTONIAN CIRCUIT for bipartite graphs.** The reduction is polynomial-time
and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT37]; Krishnamoorthy (1975);
Akiyama, Nishizeki and Saito (1980). -/
public theorem satDec_polyManyOneRed_hamiltonianCircuitBipartite :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec hamiltonianCircuitBipartiteDec
    := by
  refine ⟨convertInst ∘ reduceHam, isPolyTime_reduceHam.comp convert_poly, fun x => ?_⟩
  obtain ⟨s, t, n, es, hs, ht, he, hb, hx⟩ := reduceHam_shape x
  rw [satDec_eq_hamPathDec_reduceHam, Function.comp_apply, hx, convert_eq, Bool.eq_iff_iff,
    hamPathDec_encodeP, correct hs ht he hb]

end MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitBipartite
