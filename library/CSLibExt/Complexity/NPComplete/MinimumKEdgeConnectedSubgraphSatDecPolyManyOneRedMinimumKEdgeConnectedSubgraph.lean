/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MinimumKEdgeConnectedSubgraphDefs

import CSLibExt.Complexity.NPComplete.HamiltonianCycleUndirectedDefs
import CSLibExt.Computability.Complexity.Karp.HamPathCorrect
import MathlibExt.Combinatorics.SimpleGraph.HamiltonianCycle
import CSLibExt.Computability.Complexity.Karp.HamPathEmitSpec
import CSLibExt.Computability.Complexity.Karp.HamPathComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.Frame
import CSLibExt.Computability.Complexity.PolynomialEncoding.Copy
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.Host
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Data.List.TakeWhile

/-!
# SAT reduces to MINIMUM K-EDGE-CONNECTED SUBGRAPH

This module proves `satDec_polyManyOneRed_minimumKEdgeConnectedSubgraph`: SAT has a
polynomial-time many-one reduction to MINIMUM K-EDGE-CONNECTED SUBGRAPH.

The reduction goes through HAMILTONIAN CYCLE (UNDIRECTED). Karp's SAT to directed Hamiltonian
path construction is followed by a vertex-splitting step. Each vertex `v` of the directed graph on
`0, …, n - 1` becomes the path `3 v, 3 v + 1, 3 v + 2`, each arc `(u, v)` becomes the edge
`(3 u + 2, 3 v)`, and an extra triple for the vertex `n` joins the target `t` back to the source
`s`. Every Hamiltonian cycle of the split graph runs through each triple in order, so the split
graph has a Hamiltonian cycle exactly when the directed graph has a Hamiltonian path from `s` to
`t`. The splitting step is an explicit multi-stack machine that runs in time quadratic in the
input length.

The last step sends the encoding of a graph `(N, E)` to the encoding of the instance
`(N, E, 2, N)`: connectivity `K = 2` and edge budget `B = N`. A 2-edge-connected spanning
subgraph on `N ≥ 2` vertices has minimum degree at least 2, so with at most `N` edges it is
connected and 2-regular, hence a Hamiltonian cycle; conversely the edges of a Hamiltonian cycle
form a 2-edge-connected spanning subgraph with `N` edges. The step copies the first field of the
encoding to the end behind the constant field `2`. It is a composition of polynomial-time field
extractions and concatenations, which extracts the first field twice and the second field once.

Source: M. R. Garey and D. S. Johnson, *Computers and Intractability* (1979), [GT31] MINIMUM
K-CONNECTED SUBGRAPH and [GT37] HAMILTONIAN CIRCUIT; R. M. Karp, "Reducibility among combinatorial
problems" (1972).
-/

@[expose] public section


namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianCycleUndirected

section Helpers

open Cslib.Complexity.Karp Cslib.Complexity.Karp.EmitHam BitstringEncoding SimpleGraph

local notation "DirectedArc" => Cslib.Complexity.Path.arc

/-- The two edges inside the vertex triple of `v`. -/
private def tripleAt (v : ℕ) : List (ℕ × ℕ) := [(3 * v, 3 * v + 1), (3 * v + 1, 3 * v + 2)]

/-- The edges inside the vertex triples of `v, v - 1, …, 0`. -/
private def tripleEdges : ℕ → List (ℕ × ℕ)
  | 0 => tripleAt 0
  | v + 1 => tripleAt (v + 1) ++ tripleEdges v

private theorem mem_tripleEdges {a b : ℕ} : ∀ n, (a, b) ∈ tripleEdges n ↔
    ∃ v ≤ n, (a = 3 * v ∧ b = 3 * v + 1) ∨ (a = 3 * v + 1 ∧ b = 3 * v + 2)
  | 0 => by
    simp only [tripleEdges, tripleAt, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false]
    constructor
    · intro h
      exact ⟨0, le_rfl, h⟩
    · rintro ⟨v, hv, h⟩
      obtain rfl : v = 0 := by omega
      exact h
  | n + 1 => by
    rw [tripleEdges, List.mem_append, mem_tripleEdges n]
    simp only [tripleAt, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false]
    constructor
    · rintro (h | ⟨v, hv, h⟩)
      · exact ⟨n + 1, le_rfl, h⟩
      · exact ⟨v, by omega, h⟩
    · rintro ⟨v, hv, h⟩
      by_cases hvn : v = n + 1
      · subst hvn
        exact Or.inl h
      · exact Or.inr ⟨v, by omega, h⟩

/-- The edge list of the split instance before removing duplicates: one edge per listed arc,
the two edges closing the extra triple, and the edges inside the triples. -/
private def splitList (n s t : ℕ) (es : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (es ++ [(t, n), (n, s)]).map (fun (e : ℕ × ℕ) => (3 * e.1 + 2, 3 * e.2)) ++ tripleEdges n

/-- Replace each directed vertex with a three-vertex path. An extra path joins the target back
to the source. Its middle vertex gives a starting point for orienting an undirected cycle. -/
private def splitInstance (n s t : ℕ) (es : List (ℕ × ℕ)) :
    HamiltonianCycleUndirectedInstance :=
  (3 * (n + 1), (splitList n s t (es.filter (fun (e : ℕ × ℕ) => e.1 < n && e.2 < n))).dedup)

private theorem mem_splitEdges {n s t : ℕ} {es : List (ℕ × ℕ)} {a b : ℕ} :
    (a, b) ∈ (splitInstance n s t es).2 ↔
      (∃ v ≤ n, (a = 3 * v ∧ b = 3 * v + 1) ∨ (a = 3 * v + 1 ∧ b = 3 * v + 2)) ∨
      (∃ u v, a = 3 * u + 2 ∧ b = 3 * v ∧
        ((u = t ∧ v = n) ∨ (u = n ∧ v = s) ∨ DirectedArc n es u v)) := by
  simp only [splitInstance, splitList, List.mem_dedup, List.mem_append, List.mem_map,
    mem_tripleEdges]
  constructor
  · rintro (⟨⟨u, v⟩, h, he⟩ | h)
    · simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      refine Or.inr ⟨u, v, rfl, rfl, ?_⟩
      simp only [List.mem_filter, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false,
        Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨h, hu, hv⟩ | h | h
      · exact Or.inr (Or.inr ⟨h, hu, hv⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · exact Or.inl h
  · rintro (h | ⟨u, v, rfl, rfl, h⟩)
    · exact Or.inr h
    · refine Or.inl ⟨(u, v), ?_, rfl⟩
      simp only [List.mem_filter, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false,
        Bool.and_eq_true, decide_eq_true_eq]
      rcases h with h | h | ⟨h, hu, hv⟩
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
      · exact Or.inl ⟨h, hu, hv⟩
private theorem splitEdge_residues {n s t : ℕ} {es : List (ℕ × ℕ)} {a b : ℕ}
    (h : (a, b) ∈ (splitInstance n s t es).2) : b % 3 = (a + 1) % 3 := by
  rcases mem_splitEdges.mp h with ⟨v, -, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
    ⟨u, v, rfl, rfl, -⟩ <;> omega

private theorem splitInstance_wellFormed {n s t : ℕ} (hs : s < n) (ht : t < n)
    (es : List (ℕ × ℕ)) : WellFormed (splitInstance n s t es) := by
  refine ⟨by simp [splitInstance], List.nodup_dedup _, ?_⟩
  rintro ⟨a, b⟩ he
  have hr := splitEdge_residues he
  have hb : a < 3 * (n + 1) ∧ b < 3 * (n + 1) := by
    rcases mem_splitEdges.mp he with ⟨v, hv, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩ |
      ⟨u, v, ha, hb, hc⟩
    · omega
    · omega
    · rcases hc with ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨_, hu, hv⟩ <;> omega
  refine ⟨hb.1, hb.2, by omega, fun h' => ?_⟩
  have := splitEdge_residues h'
  omega

/-- The three vertices replacing a directed vertex, in traversal order. -/
private def splitVertices (v : ℕ) : List ℕ := [3 * v, 3 * v + 1, 3 * v + 2]

private theorem mem_splitVertices {a v : ℕ} :
    a ∈ splitVertices v ↔ a / 3 = v := by
  simp only [splitVertices, List.mem_cons, List.not_mem_nil, or_false]
  omega

private theorem nodup_splitVertices {p : List ℕ} (hp : p.Nodup) :
    (p.flatMap splitVertices).Nodup := by
  refine List.nodup_flatMap.mpr ⟨?_, hp.imp ?_⟩
  · intro v _
    simp [splitVertices, List.nodup_cons]
  · intro u v huv a ha hb
    exact huv ((mem_splitVertices.mp ha).symm.trans (mem_splitVertices.mp hb))

private theorem splitVertices_chain {n s t : ℕ} {es : List (ℕ × ℕ)} {p : List ℕ}
    (hp : p.IsChain (Cslib.Complexity.Path.arc n es)) (hb : ∀ v ∈ p, v < n) (hh : p.head? = some s)
    (hl : p.getLast? = some t) :
    ((3 * n + 2) :: (p.flatMap splitVertices ++ [3 * n, 3 * n + 1])).IsChain
      (fun a b => (a, b) ∈ (splitInstance n s t es).2) := by
  let R := fun a b => (a, b) ∈ (splitInstance n s t es).2
  have internal (v : ℕ) (hv : v ≤ n) : R (3 * v) (3 * v + 1) ∧
      R (3 * v + 1) (3 * v + 2) :=
    ⟨mem_splitEdges.mpr (Or.inl ⟨v, hv, Or.inl ⟨rfl, rfl⟩⟩),
      mem_splitEdges.mpr (Or.inl ⟨v, hv, Or.inr ⟨rfl, rfl⟩⟩)⟩
  have cross (u v : ℕ) (h : (u = t ∧ v = n) ∨ (u = n ∧ v = s) ∨ DirectedArc n es u v) :
      R (3 * u + 2) (3 * v) :=
    mem_splitEdges.mpr (Or.inr ⟨u, v, rfl, rfl, h⟩)
  have suffix : ∀ (v : ℕ) (q : List ℕ), (v :: q).IsChain (Cslib.Complexity.Path.arc n es) →
      (∀ u ∈ v :: q, u < n) → (v :: q).getLast? = some t →
      (splitVertices v ++ q.flatMap splitVertices ++ [3 * n, 3 * n + 1]).IsChain R := by
    intro v q
    induction q generalizing v with
    | nil =>
      intro _ hv hlast
      have h := internal v (Nat.le_of_lt (hv v (by simp)))
      have he : v = t := by simpa using hlast
      simpa [splitVertices, List.isChain_cons_cons] using
        And.intro h.1 (And.intro h.2
          (And.intro (cross v n (Or.inl ⟨he, rfl⟩)) (internal n le_rfl).1))
    | cons u q ih =>
      intro hc hb' hl'
      have h := internal v (Nat.le_of_lt (hb' v (by simp)))
      obtain ⟨hvu, hq⟩ := List.isChain_cons_cons.mp hc
      have hrest := ih u hq (fun x hx => hb' x (by simp [hx])) (by simpa using hl')
      change List.IsChain R (3 * u :: _) at hrest
      apply List.isChain_cons_cons.mpr
      refine ⟨h.1, List.isChain_cons_cons.mpr ⟨h.2, List.isChain_cons_cons.mpr ⟨?_, hrest⟩⟩⟩
      exact cross v u (Or.inr (Or.inr hvu))
  cases p with
  | nil => simp at hh
  | cons v q =>
    have he : v = s := by simpa using hh
    have hrest := suffix v q hp hb hl
    change List.IsChain R (3 * v :: _) at hrest
    exact List.isChain_cons_cons.mpr ⟨cross n v (Or.inr (Or.inl ⟨rfl, he⟩)), hrest⟩

private theorem splitInstance_feasible_of_isHamPath {n s t : ℕ} {es : List (ℕ × ℕ)}
    {p : List ℕ} (hp : IsHamPath n es s t p) :
    HamiltonianCycleUndirectedFeasible (splitInstance n s t es) := by
  have hmem : ∀ v < n, v ∈ p := fun _ hv => mem_of_isHamPath hp hv
  obtain ⟨hnodup, -, hbound, hhead, hlast, hchain⟩ := hp
  have hs : s < n := hbound s (List.mem_of_head? hhead)
  have ht : t < n := hbound t (List.mem_of_getLast? hlast)
  let N := 3 * (n + 1)
  have hN : 0 < N := by dsimp [N]; omega
  let vertex (a : ℕ) : Fin (splitInstance n s t es).1 := ⟨a % N, Nat.mod_lt _ hN⟩
  let tail := (3 * n + 2) :: (p.flatMap splitVertices ++ [3 * n, 3 * n + 1])
  let support := (3 * n + 1) :: tail
  have htail : ∀ a ∈ tail, a < N := by
    intro a ha
    simp only [tail, List.mem_cons, List.mem_append, List.mem_flatMap,
      mem_splitVertices, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | ⟨v, hv, h⟩ | rfl | rfl
    · dsimp [N]; omega
    · have := hbound v hv
      dsimp [N]; omega
    · dsimp [N]; omega
    · dsimp [N]; omega
  have hnodup_tail : tail.Nodup := by
    have hdisj (a : ℕ) (ha : a ∈ p.flatMap splitVertices) : a / 3 < n := by
      obtain ⟨v, hv, he⟩ := List.mem_flatMap.mp ha
      rw [mem_splitVertices.mp he]
      exact hbound v hv
    refine List.nodup_cons.mpr ⟨?_, List.nodup_append.mpr ⟨nodup_splitVertices hnodup, ?_, ?_⟩⟩
    · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      rintro (h | h | h)
      · have := hdisj _ h
        omega
      · omega
      · omega
    · simp
    · intro a ha b hb hab
      have := hdisj a ha
      subst b
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      omega
  have hcover (a : Fin (splitInstance n s t es).1) : a.val ∈ tail := by
    have ha : a.val < N := a.isLt
    simp only [tail, List.mem_cons, List.mem_append, List.mem_flatMap, mem_splitVertices,
      List.not_mem_nil, or_false]
    by_cases h : a.val / 3 < n
    · exact Or.inr (Or.inl ⟨_, hmem _ h, rfl⟩)
    · dsimp [N] at ha
      omega
  have hchain' : support.IsChain (fun a b => (a, b) ∈ (splitInstance n s t es).2) :=
    List.isChain_cons_cons.mpr ⟨mem_splitEdges.mpr (Or.inl ⟨n, le_rfl, Or.inr ⟨rfl, rfl⟩⟩),
      splitVertices_chain hchain hbound hhead hlast⟩
  have hw := splitInstance_wellFormed hs ht es
  refine ⟨by change 3 ≤ N; dsimp [N]; omega, IsHamiltonian.of_cyclic_list _ (support.map vertex)
    (by simp [support]) ?_ ?_ ?_ ?_ ?_⟩
  · simp [support, tail, List.map_append]
  · rw [List.isChain_map]
    apply hchain'.imp
    intro a b he
    have hb := hw.2.2 (a, b) he
    change a < N ∧ b < N ∧ a ≠ b ∧ _ at hb
    change vertex a ≠ vertex b ∧
      (((vertex a).val, (vertex b).val) ∈ (splitInstance n s t es).2 ∨
        ((vertex b).val, (vertex a).val) ∈ (splitInstance n s t es).2)
    simp only [Fin.ne_iff_vne, vertex, Nat.mod_eq_of_lt hb.1, Nat.mod_eq_of_lt hb.2.1]
    exact ⟨hb.2.2.1, Or.inl he⟩
  · change (tail.map vertex).Nodup
    apply hnodup_tail.map_on
    intro a ha b hb he
    have he' := congrArg Fin.val he
    simpa [vertex, Nat.mod_eq_of_lt (htail a ha), Nat.mod_eq_of_lt (htail b hb)] using he'
  · intro a
    change a ∈ tail.map vertex
    exact List.mem_map.mpr ⟨a.val, hcover a, Fin.ext (Nat.mod_eq_of_lt a.isLt)⟩
  · simp [support, tail]

/-- Edge membership after assigning each listed edge its direction. -/
private def SplitEdge (n s t : ℕ) (es : List (ℕ × ℕ)) (a b : ℕ) : Prop :=
  (a, b) ∈ (splitInstance n s t es).2

private theorem splitEdge_middle {n s t v a : ℕ} {es : List (ℕ × ℕ)}
    (h : SplitEdge n s t es a (3 * v + 1) ∨ SplitEdge n s t es (3 * v + 1) a) :
    a = 3 * v ∨ a = 3 * v + 2 := by
  rcases h with h | h
  · rcases mem_splitEdges.mp h with ⟨w, _, (⟨ha, hb⟩ | ⟨ha, hb⟩)⟩ |
      ⟨u, w, ha, hb, _⟩ <;> omega
  · rcases mem_splitEdges.mp h with ⟨w, _, (⟨ha, hb⟩ | ⟨ha, hb⟩)⟩ |
      ⟨u, w, ha, hb, _⟩ <;> omega

private theorem splitEdge_incoming_unique {n s t a b c : ℕ} {es : List (ℕ × ℕ)}
    (hb : b % 3 ≠ 0) (hab : SplitEdge n s t es a b) (hcb : SplitEdge n s t es c b) :
    a = c := by
  rcases mem_splitEdges.mp hab with ⟨v, _, (⟨ha, hb'⟩ | ⟨ha, hb'⟩)⟩ |
    ⟨u, v, ha, hb', _⟩ <;>
    rcases mem_splitEdges.mp hcb with ⟨v', _, (⟨hc, hb''⟩ | ⟨hc, hb''⟩)⟩ |
      ⟨u', v', hc, hb'', _⟩ <;> omega

private theorem splitChain_orient {n s t : ℕ} {es : List (ℕ × ℕ)}
    {a b : ℕ} {rest : List ℕ}
    (hnd : (a :: b :: rest).Nodup)
    (hc : (a :: b :: rest).IsChain (fun x y =>
      SplitEdge n s t es x y ∨ SplitEdge n s t es y x))
    (hfirst : SplitEdge n s t es a b)
    (hused : ∀ v, [3 * v, 3 * v + 1] <:+: a :: b :: rest ∨
      [3 * v + 1, 3 * v] <:+: a :: b :: rest ∨ 3 * v ∉ a :: b :: rest) :
    (a :: b :: rest).IsChain (SplitEdge n s t es) := by
  let q := a :: b :: rest
  have step (x y z : ℕ) (ht : [x, y, z] <:+: q)
      (hxy : SplitEdge n s t es x y) : SplitEdge n s t es y z := by
    have hyz : [y, z] <:+: q := (List.IsInfix.trans (by exact ⟨[x], [], rfl⟩) ht)
    have hxy' : [x, y] <:+: q := (List.IsInfix.trans (by exact ⟨[], [z], rfl⟩) ht)
    rcases List.isChain_pair.mp (hc.infix hyz) with hyz' | hzy
    · exact hyz'
    · by_cases hy : y % 3 = 0
      · have hex : ∃ v, y = 3 * v := ⟨y / 3, by omega⟩
        obtain ⟨v, rfl⟩ := hex
        rcases hused v with h | h | h
        · have hz := pair_infix_right_unique hnd hyz h
          have hr := splitEdge_residues hzy
          omega
        · have hx := pair_infix_left_unique hnd hxy' h
          have hr := splitEdge_residues hxy
          omega
        · exact False.elim (h (hxy'.sublist.subset (by simp)))
      · have h := splitEdge_incoming_unique hy hxy hzy
        subst z
        exact False.elim (not_pair_infix_swap hnd hxy' hyz)
  have go : ∀ (r : List ℕ) (x y : ℕ), (x :: y :: r) <:+: q →
      SplitEdge n s t es x y → (x :: y :: r).IsChain (SplitEdge n s t es) := by
    intro r
    induction r with
    | nil =>
      intro x y _ h
      exact List.isChain_pair.mpr h
    | cons z r ih =>
      intro x y hsub hxy
      refine List.isChain_cons_cons.mpr ⟨hxy, ih y z ?_ ?_⟩
      · exact (List.IsInfix.trans (by exact ⟨[x], [], by simp⟩) hsub)
      · exact step x y z (List.IsInfix.trans (by exact ⟨[], r, rfl⟩) hsub) hxy
  exact go rest a b ⟨[], [], by simp [q]⟩ hfirst

/-- A directed edge between triples comes from the original arc list or one of the two
connections to the extra triple. -/
private def SplitArc (n s t : ℕ) (es : List (ℕ × ℕ)) (u v : ℕ) : Prop :=
  (u = t ∧ v = n) ∨ (u = n ∧ v = s) ∨ DirectedArc n es u v

private theorem splitEdge_right {n s t u a : ℕ} {es : List (ℕ × ℕ)}
    (h : SplitEdge n s t es (3 * u + 2) a) : ∃ v, a = 3 * v ∧ SplitArc n s t es u v := by
  rcases mem_splitEdges.mp h with ⟨v, _, (⟨ha, hb⟩ | ⟨ha, hb⟩)⟩ |
    ⟨u', v, hu, ha, hr⟩
  · omega
  · omega
  · have he : u' = u := by omega
    subst u'
    exact ⟨v, ha, hr⟩

private theorem splitEdge_left_next {n s t u a : ℕ} {es : List (ℕ × ℕ)}
    (h : SplitEdge n s t es (3 * u) a) : a = 3 * u + 1 := by
  rcases mem_splitEdges.mp h with ⟨v, _, (⟨ha, hb⟩ | ⟨ha, hb⟩)⟩ |
    ⟨u', v, hu, ha, hr⟩ <;> omega

private theorem splitEdge_middle_next {n s t u a : ℕ} {es : List (ℕ × ℕ)}
    (h : SplitEdge n s t es (3 * u + 1) a) : a = 3 * u + 2 := by
  rcases mem_splitEdges.mp h with ⟨v, _, (⟨ha, hb⟩ | ⟨ha, hb⟩)⟩ |
    ⟨u', v, hu, ha, hr⟩ <;> omega

private theorem splitChain_decode {n s t : ℕ} {es : List (ℕ × ℕ)}
    (hs : s < n) (ht : t < n) (q : List ℕ) (u : ℕ)
    (hnd : ((3 * u + 2) :: q).Nodup)
    (hc : ((3 * u + 2) :: q).IsChain (SplitEdge n s t es))
    (hl : q.getLast? = some (3 * n + 1)) :
    ∃ p : List ℕ, q = p.flatMap splitVertices ++ [3 * n, 3 * n + 1] ∧
      (∀ v ∈ p, v < n) ∧ (u :: p).IsChain (SplitArc n s t es) ∧
      (u :: p).getLast? = some t := by
  cases q with
  | nil => simp at hl
  | cons a q =>
    obtain ⟨h₀, hq⟩ := List.isChain_cons_cons.mp hc
    obtain ⟨v, rfl, hv⟩ := splitEdge_right h₀
    cases q with
    | nil => simp at hl; omega
    | cons b q =>
      obtain ⟨h₁, hq⟩ := List.isChain_cons_cons.mp hq
      obtain rfl := splitEdge_left_next h₁
      by_cases hvn : v = n
      · subst v
        have he : u = t := by
          rcases hv with ⟨hu, _⟩ | ⟨_, hv⟩ | ⟨_, _, hv⟩ <;> omega
        have hnil : q = [] := by
          cases q with
          | nil => rfl
          | cons c cs =>
            have hm : 3 * n + 1 ∈ c :: cs := List.mem_of_getLast? (by simpa using hl)
            have hno := (List.nodup_cons.mp
              (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).2).1
            exact (hno hm).elim
        subst q
        exact ⟨[], rfl, by simp, by simp, by simpa using he⟩
      · have hvlt : v < n := by
          rcases hv with ⟨_, he⟩ | ⟨_, he⟩ | ⟨_, _, he⟩ <;> omega
        cases q with
        | nil => simp at hl; omega
        | cons c q =>
          obtain ⟨h₂, hq⟩ := List.isChain_cons_cons.mp hq
          obtain rfl := splitEdge_middle_next h₂
          have hqnd := (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).2).2
          have hql : q.getLast? = some (3 * n + 1) := by
            cases q with
            | nil => simp at hl; omega
            | cons d q => simpa using hl
          obtain ⟨p, rfl, hpb, hpc, hpl⟩ := splitChain_decode hs ht q v hqnd hq hql
          refine ⟨v :: p, by simp [splitVertices], ?_, List.isChain_cons_cons.mpr ⟨hv, hpc⟩, ?_⟩
          · intro w hw
            rcases List.mem_cons.mp hw with rfl | hw
            · exact hvlt
            · exact hpb w hw
          · simpa using hpl
termination_by q.length

private theorem splitChain_left_used {n s t : ℕ} {es : List (ℕ × ℕ)} {q : List ℕ}
    (hnd : q.Nodup)
    (hc : q.IsChain (fun x y => SplitEdge n s t es x y ∨ SplitEdge n s t es y x))
    (hh : q.head? = some (3 * n + 2)) (hl : q.getLast? = some (3 * n + 1))
    (hanchor : [3 * n, 3 * n + 1] <:+: q)
    (hbound : ∀ a ∈ q, a < 3 * (n + 1))
    (hcover : ∀ a < 3 * (n + 1), a ∈ q) (v : ℕ) :
    [3 * v, 3 * v + 1] <:+: q ∨ [3 * v + 1, 3 * v] <:+: q ∨ 3 * v ∉ q := by
  obtain hv | rfl | hv := lt_trichotomy v n
  · have hm := hcover (3 * v + 1) (by omega)
    have hfirst : q.head? ≠ some (3 * v + 1) := by
      rw [hh]
      intro he
      have := Option.some.inj he
      omega
    have hlast : q.getLast? ≠ some (3 * v + 1) := by
      rw [hl]
      intro he
      have := Option.some.inj he
      omega
    obtain ⟨a, ha⟩ := exists_pair_infix_right (List.mem_reverse.mpr hm)
      (by simpa only [List.getLast?_reverse] using hfirst)
    obtain ⟨b, hb⟩ := exists_pair_infix_right hm hlast
    have ha' : [a, 3 * v + 1] <:+: q := by simpa using ha.reverse
    have hpre : SplitEdge n s t es a (3 * v + 1) ∨ SplitEdge n s t es (3 * v + 1) a :=
      by
        have h := hc.infix ha'
        rwa [List.isChain_pair] at h
    have hpost : SplitEdge n s t es (3 * v + 1) b ∨ SplitEdge n s t es b (3 * v + 1) :=
      by
        have h := hc.infix hb
        rwa [List.isChain_pair] at h
    have hA := splitEdge_middle hpre
    have hB := splitEdge_middle hpost.symm
    rcases hA with rfl | rfl
    · exact Or.inl ha'
    · rcases hB with rfl | rfl
      · exact Or.inr (Or.inl hb)
      · exact False.elim (not_pair_infix_swap hnd ha' hb)
  · exact Or.inl hanchor
  · exact Or.inr (Or.inr fun he => by have := hbound _ he; omega)

private theorem splitSupport_oriented_listing {n s t : ℕ} {es : List (ℕ × ℕ)}
    (hs : 0 < n) (l : List ℕ)
    (hchain : l.IsChain (fun x y => SplitEdge n s t es x y ∨ SplitEdge n s t es y x))
    (hh : l.head? = some (3 * n + 1)) (hl : l.getLast? = some (3 * n + 1))
    (hnd : l.tail.Nodup) (hlen : l.tail.length = 3 * (n + 1))
    (hbound : ∀ a ∈ l, a < 3 * (n + 1)) (hcover : ∀ a < 3 * (n + 1), a ∈ l) :
    ∃ q : List ℕ, ((3 * n + 2) :: q).Nodup ∧
      ((3 * n + 2) :: q).IsChain (SplitEdge n s t es) ∧
      q.getLast? = some (3 * n + 1) ∧ ((3 * n + 2) :: q).length = 3 * (n + 1) := by
  let R x y := SplitEdge n s t es x y ∨ SplitEdge n s t es y x
  change l.IsChain R at hchain
  cases l with
  | nil => simp at hh
  | cons k q =>
    have hk : k = 3 * n + 1 := by simpa using hh
    subst k
    cases q using List.reverseRecOn with
    | nil => simp at hlen
    | append_singleton q k _ =>
      have hk : k = 3 * n + 1 := by
        rw [← List.cons_append, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hl
        exact Option.some.inj hl
      subst k
      cases q with
      | nil => simp at hlen; omega
      | cons a q =>
        cases q using List.reverseRecOn with
        | nil => simp at hlen; omega
        | append_singleton body b _ =>
          simp only [List.cons_append, List.append_assoc, List.nil_append, List.tail_cons]
            at hchain hnd hlen hbound hcover
          have ha' : R (3 * n + 1) a := (List.isChain_cons_cons.mp hchain).1
          have hb' : R b (3 * n + 1) := by
            have hbpair : [b, 3 * n + 1] <:+:
                (3 * n + 1) :: a :: (body ++ [b, 3 * n + 1]) :=
              ⟨(3 * n + 1) :: a :: body, [], by simp⟩
            have h := hchain.infix hbpair
            rwa [List.isChain_pair] at h
          have ha := splitEdge_middle ha'.symm
          have hb := splitEdge_middle hb'
          have hab : a ≠ b := fun hab =>
            (List.nodup_cons.mp hnd).1 (by simp [hab])
          have hchoice : (a = 3 * n + 2 ∧ b = 3 * n) ∨
              (a = 3 * n ∧ b = 3 * n + 2) := by omega
          have hext : ∃ d : List ℕ,
              let q := (3 * n + 2) :: (d ++ [3 * n, 3 * n + 1])
              q.Nodup ∧ q.IsChain R ∧ q.length = 3 * (n + 1) ∧
                (∀ a ∈ q, a < 3 * (n + 1)) ∧ (∀ a < 3 * (n + 1), a ∈ q) := by
            rcases hchoice with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · refine ⟨body, hnd, (List.isChain_cons_cons.mp hchain).2, hlen, ?_, ?_⟩
              · exact fun a ha => hbound a (List.mem_cons_of_mem _ ha)
              · intro a ha
                rcases List.mem_cons.mp (hcover a ha) with rfl | hm
                · simp
                · exact hm
            · have hperm : ((3 * n + 2) :: (body.reverse ++ [3 * n, 3 * n + 1])).Perm
                  ((3 * n) :: (body ++ [3 * n + 2, 3 * n + 1])) := by
                simpa only [List.reverse_cons, List.reverse_append, List.reverse_nil,
                  List.nil_append, List.cons_append, List.append_assoc] using
                  (List.reverse_perm ((3 * n) :: (body ++ [3 * n + 2]))).append_right [3 * n + 1]
              have hr : ((3 * n + 1) :: ((3 * n) ::
                  (body ++ [3 * n + 2, 3 * n + 1]))).reverse.IsChain R := by
                rw [List.isChain_reverse]
                exact hchain.imp fun _ _ h => h.symm
              have hr' : ((3 * n + 1) :: (3 * n + 2) ::
                  (body.reverse ++ [3 * n, 3 * n + 1])).IsChain R := by
                simpa [List.reverse_cons, List.reverse_append, List.append_assoc] using hr
              refine ⟨body.reverse, hperm.nodup_iff.mpr hnd, (List.isChain_cons_cons.mp hr').2,
                hperm.length_eq.trans hlen, ?_, ?_⟩
              · exact fun a ha => hbound a (List.mem_cons_of_mem _ (hperm.mem_iff.mp ha))
              · intro a ha
                apply hperm.mem_iff.mpr
                rcases List.mem_cons.mp (hcover a ha) with rfl | hm
                · simp
                · exact hm
          obtain ⟨d, hnd, hc, hlen, hb, hcover⟩ := hext
          let q := d ++ [3 * n, 3 * n + 1]
          have hlast : q.getLast? = some (3 * n + 1) := by simp [q]
          refine ⟨q, hnd, ?_, hlast, hlen⟩
          have hlastFull : ((3 * n + 2) :: q).getLast? = some (3 * n + 1) := by
            dsimp only [q]
            rw [← List.cons_append, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
            rfl
          have hused := splitChain_left_used (q := (3 * n + 2) :: q) hnd hc rfl hlastFull
            (by exact ⟨(3 * n + 2) :: d, [], by simp [q]⟩) hb hcover
          cases hq : q with
          | nil => simp [hq] at hlast
          | cons c r =>
            have heq : d ++ [3 * n, 3 * n + 1] = c :: r := hq
            rw [heq] at hnd hc hlen
            rw [hq] at hused hlast
            have hmc : c ≠ 3 * n + 1 := by
              intro he
              subst c
              cases r with
              | nil => simp at hlen; omega
              | cons x r =>
                exact (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1
                  (List.mem_of_getLast? (by simpa using hlast))
            have hfirst : SplitEdge n s t es (3 * n + 2) c := by
              rcases (List.isChain_cons_cons.mp hc).1 with h | h
              · exact h
              · have hknown : SplitEdge n s t es (3 * n + 1) (3 * n + 2) :=
                  mem_splitEdges.mpr (Or.inl ⟨n, le_rfl, Or.inr ⟨rfl, rfl⟩⟩)
                exact False.elim <| hmc (splitEdge_incoming_unique (by omega) h hknown)
            exact splitChain_orient hnd hc hfirst hused

private theorem splitCycle_oriented_listing {n s t : ℕ} {es : List (ℕ × ℕ)}
    (hs : s < n) (h : (Graph (splitInstance n s t es)).IsHamiltonian) :
    ∃ q : List ℕ, ((3 * n + 2) :: q).Nodup ∧
      ((3 * n + 2) :: q).IsChain (SplitEdge n s t es) ∧
      q.getLast? = some (3 * n + 1) ∧ ((3 * n + 2) :: q).length = 3 * (n + 1) := by
  let i := splitInstance n s t es
  let m : Fin i.1 := ⟨3 * n + 1, by change 3 * n + 1 < 3 * (n + 1); omega⟩
  have : Nontrivial (Fin (splitInstance n s t es).1) :=
    ⟨⟨⟨0, by change 0 < 3 * (n + 1); omega⟩, m, by
      intro he
      have he' : 0 = 3 * n + 1 := congrArg Fin.val he
      omega⟩⟩
  obtain ⟨w, hw⟩ := h.exists_isHamiltonianCycle m
  let l := w.support.map Fin.val
  let R x y := SplitEdge n s t es x y ∨ SplitEdge n s t es y x
  have hchain : l.IsChain R := by
    change (w.support.map Fin.val).IsChain R
    rw [List.isChain_map]
    exact w.isChain_adj_support.imp fun _ _ ha => ha.2
  have hh : l.head? = some (3 * n + 1) := by
    simp [l, List.head?_eq_some_head w.support_ne_nil, w.head_support, m]
  have hl : l.getLast? = some (3 * n + 1) := by
    simp [l, List.getLast?_eq_some_getLast w.support_ne_nil, w.getLast_support, m]
  have hnd : l.tail.Nodup := by
    change (w.support.map Fin.val).tail.Nodup
    rw [← w.cons_tail_support, List.map_cons, List.tail_cons]
    exact hw.isCycle.support_nodup.map Fin.val_injective
  have hlen : l.tail.length = 3 * (n + 1) := by
    simp only [l, List.length_tail, List.length_map, Walk.length_support, Nat.add_sub_cancel]
    exact hw.length_eq.trans (Fintype.card_fin _)
  have hbound : ∀ a ∈ l, a < 3 * (n + 1) := by
    intro a ha
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp ha
    exact v.isLt
  have hcover : ∀ a < 3 * (n + 1), a ∈ l := by
    intro a ha
    exact List.mem_map.mpr ⟨⟨a, ha⟩, hw.mem_support _, rfl⟩
  exact splitSupport_oriented_listing (by omega) l hchain hh hl hnd hlen hbound hcover

private theorem splitVertices_flatMap_length (p : List ℕ) :
    (p.flatMap splitVertices).length = 3 * p.length := by
  induction p with
  | nil => simp
  | cons a p ih => simp [splitVertices, ih]; omega

private theorem splitVertices_nodup_of_flatMap {p : List ℕ}
    (hp : (p.flatMap splitVertices).Nodup) : p.Nodup := by
  induction p with
  | nil => simp
  | cons a p ih =>
    obtain ⟨_, hp2, hd⟩ := List.nodup_append.mp
      (show (splitVertices a ++ p.flatMap splitVertices).Nodup from hp)
    refine List.nodup_cons.mpr ⟨fun ha => ?_, ih hp2⟩
    have hm : 3 * a ∈ splitVertices a := by simp [splitVertices]
    exact hd _ hm _ (List.mem_flatMap.mpr ⟨a, ha, hm⟩) rfl

private theorem splitArc_chain_to_arc {n s t : ℕ} {es : List (ℕ × ℕ)} {p : List ℕ}
    (h : p.IsChain (SplitArc n s t es)) (hp : ∀ v ∈ p, v < n) :
    p.IsChain (DirectedArc n es) := by
  induction p with
  | nil => simp
  | cons u p ih =>
    cases p with
    | nil => simp
    | cons v p =>
      obtain ⟨h₁, h₂⟩ := List.isChain_cons_cons.mp h
      have hu := hp u List.mem_cons_self
      have hv := hp v (List.mem_cons_of_mem _ List.mem_cons_self)
      refine List.isChain_cons_cons.mpr ⟨?_, ih h₂ (fun v hv => hp v (List.mem_cons_of_mem _ hv))⟩
      rcases h₁ with ⟨_, h⟩ | ⟨h, _⟩ | h
      · omega
      · omega
      · exact h

private theorem isHamPath_of_splitInstance_feasible {n s t : ℕ} {es : List (ℕ × ℕ)}
    (hs : s < n) (ht : t < n) (hf : HamiltonianCycleUndirectedFeasible (splitInstance n s t es)) :
    ∃ p, IsHamPath n es s t p := by
  obtain ⟨q, hnd, hc, hl, hlen⟩ := splitCycle_oriented_listing hs hf.2
  obtain ⟨p, rfl, hpb, hpc, hpl⟩ := splitChain_decode hs ht q n hnd hc hl
  have hplen : p.length = n := by
    simp only [List.length_cons, List.length_append, List.length_nil,
      splitVertices_flatMap_length] at hlen
    omega
  have hpnd := splitVertices_nodup_of_flatMap
    (List.nodup_append.mp (List.nodup_cons.mp hnd).2).1
  cases p with
  | nil => simp at hplen; omega
  | cons v p =>
    obtain ⟨h₁, h₂⟩ := List.isChain_cons_cons.mp hpc
    have h₃ : v = s := by
      rcases h₁ with ⟨he, _⟩ | ⟨_, he⟩ | ⟨_, he, _⟩
      · omega
      · exact he
      · omega
    exact ⟨v :: p, hpnd, hplen, hpb, by simp [h₃], by simpa using hpl,
      splitArc_chain_to_arc h₂ hpb⟩

/-- Convert a directed Hamiltonian path instance into an undirected Hamiltonian cycle instance.
Inputs that fail to decode or have an out-of-range endpoint yield the empty bitstring. -/
private def pathBitsToCycleBits (x : List Bool) : List Bool :=
  match Cslib.Complexity.Path.decodeP x with
  | none => []
  | some (s, t, n, es) =>
    if s < n ∧ t < n then bitEncode (splitInstance n s t es) else []

private theorem pathBitsToCycleBits_accepts {x : List Bool} (hx : hamPathDec x = true) :
    hamiltonianCycleUndirectedDec (pathBitsToCycleBits x) = true := by
  classical
  unfold hamPathDec at hx
  obtain ⟨s, t, n, es, rfl, p, hp⟩ := of_decide_eq_true hx
  have hs := hp.2.2.1 s (List.mem_of_head? hp.2.2.2.1)
  have ht := hp.2.2.1 t (List.mem_of_getLast? hp.2.2.2.2.1)
  simp [pathBitsToCycleBits, Cslib.Complexity.Path.decodeP_encodeP, hs, ht,
    hamiltonianCycleUndirectedDec, splitInstance_wellFormed hs ht es,
    splitInstance_feasible_of_isHamPath hp]

private theorem pathBitsToCycleBits_correct (x : List Bool) :
    hamPathDec x = hamiltonianCycleUndirectedDec (pathBitsToCycleBits x) := by
  classical
  apply Bool.eq_iff_iff.mpr
  refine ⟨pathBitsToCycleBits_accepts, fun h => ?_⟩
  have hn : hamiltonianCycleUndirectedDec [] = false := rfl
  cases hd : Cslib.Complexity.Path.decodeP x with
  | none => simp [pathBitsToCycleBits, hd, hn] at h
  | some instanceData =>
    obtain ⟨s, t, n, es⟩ := instanceData
    by_cases hv : s < n ∧ t < n
    · have hf : HamiltonianCycleUndirectedFeasible (splitInstance n s t es) := by
        simpa [pathBitsToCycleBits, hd, hv, hamiltonianCycleUndirectedDec,
          splitInstance_wellFormed hv.1 hv.2 es] using h
      rw [← Cslib.Complexity.Path.decodeP_eq_some.mp hd]
      exact (hamPathDec_encodeP s t n es).mpr (isHamPath_of_splitInstance_feasible hv.1 hv.2 hf)
    · simp [pathBitsToCycleBits, hd, hv, hn] at h

/-! ### Instances without repeated or out-of-range arcs -/

private theorem tripleEdges_bound : ∀ (n : ℕ), ∀ e ∈ tripleEdges n,
    e.1 ≤ 3 * n + 1 ∧ e.1 % 3 ≠ 2
  | 0, e, he => by
    simp only [tripleEdges, tripleAt, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> simp
  | n + 1, e, he => by
    rw [tripleEdges, List.mem_append] at he
    rcases he with he | he
    · simp only [tripleAt, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> simp
    · have := tripleEdges_bound n e he
      omega

private theorem tripleEdges_nodup : ∀ n, (tripleEdges n).Nodup
  | 0 => by simp [tripleEdges, tripleAt]
  | n + 1 => by
    rw [tripleEdges, List.nodup_append]
    refine ⟨by simp [tripleAt], tripleEdges_nodup n, ?_⟩
    intro a ha b hb hab
    subst hab
    have := tripleEdges_bound n a hb
    simp only [tripleAt, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> (simp only at this; omega)

private theorem splitList_nodup {n s t : ℕ} {es : List (ℕ × ℕ)} (ht : t < n)
    (hnd : es.Nodup) (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) : (splitList n s t es).Nodup := by
  have hinj : Function.Injective (fun (e : ℕ × ℕ) => (3 * e.1 + 2, 3 * e.2)) := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    simp only [Prod.mk.injEq] at h
    ext <;> simp <;> omega
  refine List.nodup_append.mpr ⟨(List.nodup_append.mpr ⟨hnd, ?_, ?_⟩).map hinj,
    tripleEdges_nodup n, ?_⟩
  · simp only [List.nodup_cons, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false,
      not_false_eq_true, List.nodup_nil, and_true]
    omega
  · intro a ha b hb' hab
    subst hab
    have := hb a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb'
    rcases hb' with rfl | rfl <;> simp at this
  · intro a ha b hb hab
    subst hab
    have := tripleEdges_bound n a hb
    obtain ⟨e, -, rfl⟩ := List.mem_map.mp ha
    simp at this

private theorem splitInstance_eq {n s t : ℕ} {es : List (ℕ × ℕ)} (ht : t < n)
    (hnd : es.Nodup) (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    splitInstance n s t es = (3 * (n + 1), splitList n s t es) := by
  have hf : es.filter (fun (e : ℕ × ℕ) => e.1 < n && e.2 < n) = es :=
    List.filter_eq_self.mpr fun e he => by simp [hb e he]
  rw [splitInstance, hf, List.dedup_eq_self.mpr (splitList_nodup ht hnd hb)]

private theorem hamVars_eq_nil {φ : Cslib.CookLevin.CNF} (h : φ.length = 0) : hamVars φ = [] := by
  rw [List.length_eq_zero_iff] at h
  subst h
  rfl

private theorem diamond_max_bounds (φ : Cslib.CookLevin.CNF) (i x : ℕ) :
    ∀ e ∈ diamondEdges φ i x, hpT φ.length i + 1 ≤ max e.1 e.2 ∧
      max e.1 e.2 ≤ hpT φ.length i + 3 * φ.length + 2 := by
  intro e he
  rw [diamondEdges_eq] at he
  have hmT : φ.length ≤ hpT φ.length i := by simp [hpT]
  have hT : hpT φ.length (i + 1) = hpT φ.length i + 3 * φ.length + 2 := by
    rw [hpT_succ_eq_hpR]; simp only [hpR]; omega
  simp only [List.mem_append, List.mem_flatMap, List.mem_range, frameE, rowE, detE,
    List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ((h | h | h | h) | ⟨l, hl, h | h⟩) | ⟨j, hj, h⟩
  all_goals first
    | (subst h; simp only [hpR, hT, le_max_iff, max_le_iff]; omega)
    | (rcases h with h | h <;> split_ifs at h <;>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h <;>
        rcases h with rfl | rfl <;> simp only [hpR, le_max_iff, max_le_iff] <;> omega)

private theorem diamond_owner (φ : Cslib.CookLevin.CNF) (i x : ℕ) :
    ∀ e ∈ diamondEdges φ i x, (max e.1 e.2 - φ.length - 1) / (3 * φ.length + 2) = i := by
  intro e he
  obtain ⟨hlo, hhi⟩ := diamond_max_bounds φ i x e he
  simp only [hpT] at hlo hhi
  have hc : (3 * φ.length + 2) * i = i * (3 * φ.length + 2) := Nat.mul_comm _ _
  have key : max e.1 e.2 - φ.length - 1 =
      (max e.1 e.2 - φ.length - 1 - (3 * φ.length + 2) * i) + (3 * φ.length + 2) * i := by
    omega
  rw [key, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]

private theorem diamondEdges_nodup (φ : Cslib.CookLevin.CNF) (i x : ℕ) (hm : 0 < φ.length) :
    (diamondEdges φ i x).Nodup := by
  rw [diamondEdges_eq, show rowE φ.length i = fun l => [(hpR φ.length i l,
    hpR φ.length i (l + 1)), (hpR φ.length i (l + 1), hpR φ.length i l)] from rfl]
  have hmT : φ.length ≤ hpT φ.length i := by simp [hpT]
  have hT : hpT φ.length (i + 1) = hpT φ.length i + 3 * φ.length + 2 := by
    rw [hpT_succ_eq_hpR]; simp only [hpR]; omega
  simp only [frameE, detE, hpR, hT]
  generalize hpT φ.length i = T at hmT ⊢
  have hA : ∀ e ∈ [(T, T + 1 + 0), (T, T + 1 + 3 * φ.length),
      (T + 1 + 0, T + 3 * φ.length + 2), (T + 1 + 3 * φ.length, T + 3 * φ.length + 2)],
      T ≤ e.1 ∧ T ≤ e.2 ∧ (e.1 = T ∨ e.2 = T + 3 * φ.length + 2) := by
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;> simp <;> omega
  have hB : ∀ e ∈ (List.range (3 * φ.length)).flatMap (fun l =>
      [(T + 1 + l, T + 1 + (l + 1)), (T + 1 + (l + 1), T + 1 + l)]),
      T < e.1 ∧ T < e.2 ∧ e.1 < T + 3 * φ.length + 2 ∧ e.2 < T + 3 * φ.length + 2 := by
    intro e he
    simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
      or_false] at he
    obtain ⟨l, hl, rfl | rfl⟩ := he <;> simp <;> omega
  have hblock : ∀ j < φ.length, ∀ e ∈
      (if (x, true) ∈ φ.getD j [] then
          [(T + 1 + (3 * j + 1), j), (j, T + 1 + (3 * j + 2))] else []) ++
        (if (x, false) ∈ φ.getD j [] then
          [(T + 1 + (3 * j + 2), j), (j, T + 1 + (3 * j + 1))] else []),
      (e.1 = j ∧ T < e.2) ∨ (e.2 = j ∧ T < e.1) := by
    intro j hj e he
    simp only [List.mem_append] at he
    rcases he with h | h <;> split_ifs at h <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h <;>
      rcases h with rfl | rfl <;> simp <;> omega
  rw [List.nodup_append, List.nodup_append]
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · simp only [List.nodup_cons, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false,
      not_false_eq_true, List.nodup_nil, and_true]
    omega
  · refine List.nodup_flatMap.mpr ⟨fun l _ => ?_,
      List.pairwise_lt_range.imp fun {l l'} hll' e h₁ h₂ => ?_⟩
    · simp only [List.nodup_cons, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false,
        not_false_eq_true, List.nodup_nil, and_true]
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h₁ h₂
      rcases h₁ with rfl | rfl <;> rcases h₂ with h | h <;> simp only [Prod.mk.injEq] at h <;>
        omega
  · intro a ha b hb hab
    subst hab
    have h₁ := hA a ha
    have h₂ := hB a hb
    omega
  · refine List.nodup_flatMap.mpr ⟨fun j _ => ?_,
      List.pairwise_lt_range.imp_of_mem fun {j j'} hj hj' hjj' e h₁ h₂ => ?_⟩
    · rw [List.nodup_append]
      refine ⟨?_, ?_, ?_⟩
      · split_ifs
        · simp only [List.nodup_cons, List.mem_cons, Prod.mk.injEq, List.not_mem_nil,
            or_false, not_false_eq_true, List.nodup_nil, and_true]
          omega
        · exact List.nodup_nil
      · split_ifs
        · simp only [List.nodup_cons, List.mem_cons, Prod.mk.injEq, List.not_mem_nil,
            or_false, not_false_eq_true, List.nodup_nil, and_true]
          omega
        · exact List.nodup_nil
      · intro a ha b hb hab
        subst hab
        have e₁ : (a.1 = T + 1 + (3 * j + 1) ∧ a.2 = j) ∨
            (a.1 = j ∧ a.2 = T + 1 + (3 * j + 2)) := by
          split_ifs at ha
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
            rcases ha with rfl | rfl
            · exact Or.inl ⟨rfl, rfl⟩
            · exact Or.inr ⟨rfl, rfl⟩
          · simp at ha
        have e₂ : (a.1 = T + 1 + (3 * j + 2) ∧ a.2 = j) ∨
            (a.1 = j ∧ a.2 = T + 1 + (3 * j + 1)) := by
          split_ifs at hb
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
            rcases hb with rfl | rfl
            · exact Or.inl ⟨rfl, rfl⟩
            · exact Or.inr ⟨rfl, rfl⟩
          · simp at hb
        omega
    · rw [List.mem_range] at hj hj'
      have e₁ := hblock j hj e h₁
      have e₂ := hblock j' hj' e h₂
      omega
  · intro a ha b hb hab
    subst hab
    obtain ⟨j, hj, hjb⟩ := List.mem_flatMap.mp hb
    have hj' := List.mem_range.mp hj
    have h₂ := hblock j hj' a hjb
    rcases List.mem_append.mp ha with h | h
    · have := hA a h
      omega
    · have := hB a h
      omega

private theorem hamEdges_nodup (φ : Cslib.CookLevin.CNF) : (hamEdges φ).Nodup := by
  unfold hamEdges
  rcases Nat.eq_zero_or_pos φ.length with hm | hm
  · rw [hamVars_eq_nil hm]
    simp
  refine List.nodup_flatMap.mpr ⟨fun i _ => diamondEdges_nodup φ i _ hm,
    List.pairwise_lt_range.imp fun {i i'} hii' e h₁ h₂ => ?_⟩
  have e₁ := diamond_owner φ i _ e h₁
  have e₂ := diamond_owner φ i' _ e h₂
  omega

private theorem reduceHam_good (x : List Bool) : ∃ s t n es,
    reduceHam x = Cslib.Complexity.Path.encodeP s t n es ∧ s < n ∧ t < n ∧ es.Nodup ∧
      ∀ e ∈ es, e.1 < n ∧ e.2 < n := by
  unfold reduceHam
  split
  · rename_i φ _
    refine ⟨_, _, _, _, rfl, ?_, by omega, hamEdges_nodup φ, fun e he => ?_⟩
    · have := hpT_mono (m := φ.length) (Nat.zero_le (hamVars φ).length)
      omega
    · have := hamEdges_bound φ e he
      omega
  · exact ⟨0, 0, 2, [], rfl, by decide, by decide, List.nodup_nil, by simp⟩

/-! ### A transducer for the split instance -/

namespace Split

open Turing Function MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding
open Cslib.Complexity Cslib.Complexity.PolynomialEncoding

/-- The transducer's own stacks: the input, unary copies of `3 s`, `3 t`, `3 n`, `3 n` (kept
for the vertex count), `3 u` and `3 v`, a copy buffer, the reversed output accumulator and a
garbage stack. -/
private inductive Own | inp | sv | tv | nv | cv | uv | vv | tmp | acc | gb
  deriving DecidableEq

private instance : Fintype Own where
  elems := ⟨↑[Own.inp, .sv, .tv, .nv, .cv, .uv, .vv, .tmp, .acc, .gb], by decide⟩
  complete := fun x => by cases x <;> decide

/-- Stacks: the unary-to-binary converter's workspace and the transducer's own stacks. -/
private inductive TK | ss (k : EmitSS.K) | own (o : Own)
  deriving DecidableEq

private noncomputable instance : Fintype TK := Fintype.ofEquiv (EmitSS.K ⊕ Own)
  { toFun := fun | .inl k => .ss k | .inr o => .own o
    invFun := fun | .ss k => .inl k | .own o => .inr o
    left_inv := fun x => by cases x <;> rfl
    right_inv := fun x => by cases x <;> rfl }

@[reducible] private def TΓ : TK → Type
  | .ss k => EmitSS.Γ k
  | .own _ => Bool

private instance instFintypeTΓ : ∀ k : TK, Fintype (TΓ k)
  | .ss k => by cases k <;> infer_instance
  | .own _ => inferInstanceAs (Fintype Bool)

/-- The six unary counts, each held three times over on its stack. -/
private structure Vals where
  s : ℕ
  t : ℕ
  n : ℕ
  c : ℕ
  u : ℕ
  v : ℕ

/-- Where a number written at a call site comes from. -/
private inductive Src | s | t | n | c | u | v
  deriving DecidableEq

private def Src.stack : Src → Own
  | .s => .sv
  | .t => .tv
  | .n => .nv
  | .c => .cv
  | .u => .uv
  | .v => .vv

private def Src.val : Src → Vals → ℕ
  | .s, V => V.s
  | .t, V => V.t
  | .n, V => V.n
  | .c, V => V.c
  | .u, V => V.u
  | .v, V => V.v

/-- The eleven call sites of the converter: for each of five pairs, first the second component
(raw), then the first component (framed); the last site writes the vertex count. -/
private def src (j : Fin 11) : Src :=
  match j.val with
  | 0 => .v
  | 1 => .u
  | 3 => .t
  | 4 => .s
  | 10 => .c
  | _ => .n

/-- Offset added at a call site. -/
private def offs (j : Fin 11) : ℕ :=
  match j.val with
  | 1 | 3 | 5 | 8 => 2
  | 6 | 9 => 1
  | 10 => 3
  | _ => 0

/-- Whether a call site writes a framed number. -/
private def framed (j : Fin 11) : Bool := j.val % 2 == 1 || j.val == 10

/-- Labels. -/
private inductive TLab
  | rdS | popS | rdT | popT | rdN | popN | top | rdU | popU | rdV | popV
  | cp1 (j : Fin 11) | cp2 (j : Fin 11) | off (j : Fin 11) | un (j : Fin 11) (l : UnaryNat.Lab)
  | fr (k : Fin 5) | clU | clV | dec | fin | done
  deriving DecidableEq

/-- Label after a call site. -/
private def next (j : Fin 11) : TLab :=
  if h : j.val = 10 then .done
  else if j.val % 2 = 1 then .fr ⟨j.val / 2, by have := j.isLt; omega⟩
  else .cp1 ⟨j.val + 1, by have := j.isLt; omega⟩

/-- Label after framing a pair. -/
private def nextFr (k : Fin 5) : TLab :=
  match k.val with
  | 0 => .clU
  | 1 => .cp1 4
  | 2 => .cp1 6
  | 3 => .cp1 8
  | _ => .dec

private def unLabel (j : Fin 11) (l : UnaryNat.Lab) : TLab :=
  if l = .done then next j else .un j l

private def emb : SEmb EmitSS.Γ TΓ where
  e := TK.ss
  inj _ _ h := TK.ss.inj h
  ι _ := Equiv.refl _

/-- Read the ones of a unary number, pushing three ones onto `k` and onto `k'` for each. -/
private def tri (k k' : Own) (self nxt : TLab) : TM2.Stmt TΓ TLab Bool :=
  .peek (.own .inp) (fun _ o => o.getD false) <| .branch id
    (.pop (.own .inp) (fun v _ => v) <| pushList (.own k) [true, true, true] <|
      pushList (.own k') [true, true, true] <| .goto fun _ => self)
    (.goto fun _ => nxt)

/-- Pop the separator after a unary number, halting if the input has ended. -/
private def popTo (yes : TLab) : TM2.Stmt TΓ TLab Bool :=
  .pop (.own .inp) (fun _ o => o.isSome) <|
    .branch id (.goto fun _ => yes) (.goto fun _ => .done)

private def tprog : TLab → TM2.Stmt TΓ TLab Bool
  | .rdS => tri .sv .gb .rdS .popS
  | .popS => popTo .rdT
  | .rdT => tri .tv .gb .rdT .popT
  | .popT => popTo .rdN
  | .rdN => tri .nv .cv .rdN .popN
  | .popN => popTo .top
  | .top => .peek (.own .inp) (fun _ o => o.isSome) <|
      .branch id (.goto fun _ => .rdU) (.goto fun _ => .cp1 2)
  | .rdU => tri .uv .gb .rdU .popU
  | .popU => popTo .rdV
  | .rdV => tri .vv .gb .rdV .popV
  | .popV => popTo (.cp1 0)
  | .cp1 j => moveB (.own (src j).stack) (.own .tmp) some id (.cp1 j) (.cp2 j)
  | .cp2 j => splitB (.own .tmp) (.own (src j).stack) (.ss .A) some id (fun _ => EmitSS.U)
      (.cp2 j) (.off j)
  | .off j => emitR (.ss .A) (cnt EmitSS.U (offs j)) (.un j (.emit .hv))
  | .un j l => mapS emb (unLabel j) (UnaryNat.prog (framed j) l)
  | .fr k => emitFrame (.ss .O) (.own .acc) some id (.fr k) (nextFr k)
  | .clU => moveB (.own .uv) (.own .gb) some id .clU .clV
  | .clV => moveB (.own .vv) (.own .gb) some id .clV .top
  | .dec => .peek (.own .nv) (fun _ o => o.isSome) <| .branch id
      (.pop (.own .nv) (fun v _ => v) <| .pop (.own .nv) (fun v _ => v) <|
        .pop (.own .nv) (fun v _ => v) <| .goto fun _ => .cp1 6)
      (.goto fun _ => .fin)
  | .fin => moveB (.own .acc) (.ss .O) some id .fin (.cp1 10)
  | .done => .halt

private theorem unLabel_of_ne {j : Fin 11} {l : UnaryNat.Lab} (h : l ≠ .done) :
    unLabel j l = .un j l := by
  simp [unLabel, h]

private theorem embeds (j : Fin 11) :
    Embeds emb (unLabel j) (UnaryNat.prog (framed j)) tprog := by
  intro l
  by_cases h : l = .done
  · subst h
    exact Or.inr rfl
  · rw [unLabel_of_ne h]
    exact Or.inl rfl

/-- The configurations the transducer passes through between primitives. -/
private def tcfg (x : List Bool) (V : Vals) (o acc g : List Bool) : ∀ k, List (TΓ k)
  | .ss .O => o
  | .ss _ => []
  | .own .inp => x
  | .own .sv => List.replicate (3 * V.s) true
  | .own .tv => List.replicate (3 * V.t) true
  | .own .nv => List.replicate (3 * V.n) true
  | .own .cv => List.replicate (3 * V.c) true
  | .own .uv => List.replicate (3 * V.u) true
  | .own .vv => List.replicate (3 * V.v) true
  | .own .tmp => []
  | .own .acc => acc
  | .own .gb => g

private theorem tcfg_src (r : Src) (x : List Bool) (V : Vals) (o acc g : List Bool) :
    tcfg x V o acc g (.own r.stack) = List.replicate (3 * r.val V) true := by
  cases r <;> rfl

/-- The number written at call site `j`. -/
private def siteVal (j : Fin 11) (V : Vals) : ℕ := 3 * (src j).val V + offs j

/-- The bits written at call site `j` above the current output. -/
private def siteOut (j : Fin 11) (V : Vals) : List Bool :=
  if framed j then delimit (Computability.encodeNat (siteVal j V))
  else Computability.encodeNat (siteVal j V)

private theorem tcfg_ext {S : ∀ k, List (TΓ k)} {x : List Bool} {V : Vals}
    {o acc g : List Bool}
    (hss : ∀ k, k ≠ EmitSS.K.O → S (.ss k) = []) (hO : S (.ss .O) = o)
    (hi : S (.own .inp) = x) (hs : S (.own .sv) = List.replicate (3 * V.s) true)
    (ht : S (.own .tv) = List.replicate (3 * V.t) true)
    (hn : S (.own .nv) = List.replicate (3 * V.n) true)
    (hc : S (.own .cv) = List.replicate (3 * V.c) true)
    (hu : S (.own .uv) = List.replicate (3 * V.u) true)
    (hv : S (.own .vv) = List.replicate (3 * V.v) true)
    (htmp : S (.own .tmp) = []) (ha : S (.own .acc) = acc) (hg : S (.own .gb) = g) :
    S = tcfg x V o acc g := by
  funext k
  rcases k with k | q
  · by_cases hk : k = .O
    · subst hk
      exact hO
    · rw [hss k hk]
      cases k <;> first | rfl | exact absurd rfl hk
  · cases q <;> assumption

private theorem tcfg_ss_ne (x : List Bool) (V : Vals) (o acc g : List Bool) (k : EmitSS.K)
    (hk : k ≠ .O) : tcfg x V o acc g (.ss k) = [] := by
  cases k <;> first | rfl | exact absurd rfl hk

private theorem tcfg_update_inp (x r : List Bool) (V : Vals) (o acc g : List Bool) :
    update (tcfg x V o acc g) (.own .inp) r = tcfg r V o acc g := by
  funext k
  rcases k with k | q
  · rw [update_of_ne (by simp)]
    cases k <;> rfl
  · cases q <;> simp [tcfg]

private theorem tcfg_update_O (x : List Bool) (V : Vals) (o o' acc g : List Bool) :
    update (tcfg x V o acc g) (.ss .O) o' = tcfg x V o' acc g := by
  funext k
  rcases k with k | q
  · by_cases hk : k = .O
    · subst hk
      simp [tcfg]
    · rw [update_of_ne (by simpa using hk)]
      cases k <;> first | rfl | exact absurd rfl hk
  · rw [update_of_ne (by simp)]
    cases q <;> rfl

private theorem rep3 (m : ℕ) (l : List Bool) :
    List.replicate (3 * m) true ++ ([true, true, true].reverse ++ l) =
      List.replicate (3 * (m + 1)) true ++ l := by
  rw [show 3 * (m + 1) = 3 * m + 3 by ring, ← List.replicate_append_replicate,
    List.append_assoc]
  rfl

/-- Reading the ones of a unary number. -/
private theorem tri_run {self nxt : TLab} {k k' : Own} (hp : tprog self = tri k k' self nxt)
    (hk : k ≠ .inp) (hk' : k' ≠ .inp) (hkk : k ≠ k') (rest : List Bool)
    (hr : rest.head?.getD false = false) :
    ∀ (m : ℕ) (w : Bool) (S : ∀ q, List (TΓ q)), S (.own .inp) = List.replicate m true ++ rest →
      ∃ S', Run tprog (m + 1) ⟨some self, w, S⟩ ⟨some nxt, false, S'⟩ ∧
        S' (.own .inp) = rest ∧ S' (.own k) = List.replicate (3 * m) true ++ S (.own k) ∧
        S' (.own k') = List.replicate (3 * m) true ++ S (.own k') ∧
        ∀ q, q ≠ TK.own .inp → q ≠ TK.own k → q ≠ TK.own k' → S' q = S q := by
  have e₁ : TK.own k ≠ TK.own .inp := fun h => hk (TK.own.inj h)
  have e₂ : TK.own k' ≠ TK.own .inp := fun h => hk' (TK.own.inj h)
  have e₃ : TK.own k ≠ TK.own k' := fun h => hkk (TK.own.inj h)
  intro m
  induction m with
  | zero =>
    intro w S hS
    simp only [List.replicate_zero, List.nil_append] at hS
    refine ⟨S, Run.single ?_, hS, by simp, by simp, fun _ _ _ _ => rfl⟩
    simp [hp, tri, TM2.stepAux, hS, hr]
  | succ m ih =>
    intro w S hS
    let S₀ := update S (TK.own .inp) (List.replicate m true ++ rest)
    let S₁ := update S₀ (TK.own k) ([true, true, true].reverse ++ S₀ (TK.own k))
    let S₂ := update S₁ (TK.own k') ([true, true, true].reverse ++ S₁ (TK.own k'))
    have hstep : Run tprog 1 ⟨some self, w, S⟩ ⟨some self, true, S₂⟩ := by
      apply Run.single
      rw [hp]
      simp only [tri, TM2.stepAux, hS, List.replicate_succ, List.cons_append, List.head?_cons,
        Option.getD_some, id, Bool.cond_true, List.tail_cons]
      rw [stepAux_pushList, stepAux_pushList]
      rfl
    have h₀ : S₂ (TK.own .inp) = List.replicate m true ++ rest := by
      simp [S₂, S₁, S₀, e₁.symm, e₂.symm]
    obtain ⟨S', hr', h1, h2, h3, h4⟩ := ih true S₂ h₀
    refine ⟨S', (hstep.trans hr').of_eq (by omega), h1, ?_, ?_, ?_⟩
    · rw [h2]
      simp only [S₂, S₁, S₀, update_of_ne e₃, update_self, update_of_ne e₁]
      exact rep3 m _
    · rw [h3]
      simp only [S₂, S₁, S₀, update_self, update_of_ne e₃.symm, update_of_ne e₂]
      exact rep3 m _
    · intro q hq hqk hqk'
      rw [h4 q hq hqk hqk']
      simp only [S₂, S₁, S₀, update_of_ne hqk', update_of_ne hqk, update_of_ne hq]

private theorem pop_step (self yes : TLab) (hp : tprog self = popTo yes)
    (x : List Bool) (V : Vals) (o acc g : List Bool) (w b : Bool) (rest : List Bool)
    (hx : x = b :: rest) :
    Run tprog 1 ⟨some self, w, tcfg x V o acc g⟩ ⟨some yes, true, tcfg rest V o acc g⟩ := by
  apply Run.single
  subst hx
  rw [← tcfg_update_inp (b :: rest) rest]
  simp only [hp, popTo, TM2.stepAux]
  rw [show tcfg (b :: rest) V o acc g (.own .inp) = b :: rest from rfl]
  simp

private theorem pop_fail (self yes : TLab) (hp : tprog self = popTo yes)
    (V : Vals) (o acc g : List Bool) (w : Bool) :
    Run tprog 1 ⟨some self, w, tcfg [] V o acc g⟩ ⟨some .done, false, tcfg [] V o acc g⟩ := by
  apply Run.single
  conv_rhs => rw [← tcfg_update_inp [] []]
  simp only [hp, popTo, TM2.stepAux]
  rw [show tcfg [] V o acc g (.own .inp) = [] from rfl]
  simp

private theorem top_step (x : List Bool) (hx : x ≠ []) (V : Vals) (o acc g : List Bool)
    (w : Bool) :
    Run tprog 1 ⟨some .top, w, tcfg x V o acc g⟩ ⟨some .rdU, true, tcfg x V o acc g⟩ := by
  obtain ⟨b, r, rfl⟩ := List.exists_cons_of_ne_nil hx
  exact Run.single (by simp [tprog, TM2.stepAux, tcfg])

private theorem top_empty (V : Vals) (o acc g : List Bool) (w : Bool) :
    Run tprog 1 ⟨some .top, w, tcfg [] V o acc g⟩ ⟨some (.cp1 2), false, tcfg [] V o acc g⟩ :=
  Run.single (by simp [tprog, TM2.stepAux, tcfg])

/-- One call site: copy the source count into the converter, add the offset, and convert. -/
private theorem site_run (j : Fin 11) (x : List Bool) (V : Vals) (o acc g : List Bool)
    (w : Bool) :
    ∃ w', RunLe tprog (720 * siteVal j V + 400)
      ⟨some (.cp1 j), w, tcfg x V o acc g⟩
      ⟨some (next j), w', tcfg x V (siteOut j V ++ o) acc g⟩ := by
  set s := 3 * (src j).val V with hs
  have hsrc : (src j).stack ≠ Own.tmp := by cases src j <;> decide
  obtain ⟨w₁, S₁, r₁, h1a, h1b, h1f⟩ := moveB_run (M := tprog) (self := TLab.cp1 j)
    (next := .cp2 j) (a := TK.own (src j).stack) (b := .own .tmp) (d := some) (g := id) rfl
    (by simp [hsrc]) (List.replicate s true) (List.replicate s true) [] w
    (tcfg x V o acc g) (by rw [tcfg_src]; simp [hs]) (by simp [IsBitBlock]) rfl
  obtain ⟨S₂, r₂, h2a, h2b, h2c, h2f⟩ := splitB_run (M := tprog) (self := TLab.cp2 j)
    (next := .off j) (a := TK.own .tmp) (b := .own (src j).stack) (c := .ss .A) (d := some)
    (gb := id) (gc := fun _ => EmitSS.U) rfl (by simp [Ne.symm hsrc]) (by simp) (by simp)
    id (fun _ => rfl) (List.replicate s true) [] w₁ S₁ rfl (by simpa [tcfg] using h1b)
  have r₃ := emitR_run (M := tprog) (self := TLab.off j) (next := .un j (.emit .hv))
    (k := TK.ss .A) (ys := cnt EmitSS.U (offs j)) rfl false S₂
  set S₃ := update S₂ (TK.ss .A) (cnt EmitSS.U (offs j) ++ S₂ (TK.ss .A)) with hS₃
  have hA3 : S₃ (.ss .A) = cnt EmitSS.U (siteVal j V) := by
    rw [hS₃, update_self, h2c, h1f _ (by simp) (by simp)]
    simp only [tcfg, List.map_replicate, List.reverse_replicate, List.append_nil, cnt,
      List.replicate_append_replicate, siteVal]
    congr 1
    omega
  have hss3 : ∀ k, k ≠ EmitSS.K.A → S₃ (.ss k) = tcfg x V o acc g (.ss k) := by
    intro k hk
    rw [hS₃, update_of_ne (by simpa using hk), h2f _ (by simp) (by simp) (by simpa using hk),
      h1f _ (by simp) (by simp)]
  have hown3 : ∀ q, S₃ (.own q) = tcfg x V o acc g (.own q) := by
    intro q
    rw [hS₃, update_of_ne (by simp)]
    by_cases hq : q = Own.tmp
    · subst hq
      rw [h2a]
      rfl
    by_cases hq' : q = (src j).stack
    · subst hq'
      rw [h2b, h1a, tcfg_src]
      simp [hs]
    · rw [h2f _ (by simpa using hq) (by simpa using hq') (by simp),
        h1f _ (by simpa using hq') (by simpa using hq)]
  let Si : ∀ k, List (EmitSS.Γ k) := fun k => S₃ (.ss k)
  have hag : Agree emb Si S₃ := fun k => by
    change S₃ (.ss k) = (S₃ (.ss k)).map id
    simp
  have hstart : unLabel j (.emit .hv) = .un j (.emit .hv) := unLabel_of_ne (by simp)
  have hdone : unLabel j .done = next j := by simp [unLabel]
  have finish : ∀ (w₂ : Bool) (U : ∀ k, List (EmitSS.Γ k)) (B : ℕ),
      RunLe (UnaryNat.prog (framed j)) B ⟨some (.emit .hv), false, Si⟩
        ⟨some .done, w₂, U⟩ →
      U .O = siteOut j V ++ o → (∀ k, k ≠ EmitSS.K.O → U k = []) →
      B ≤ 710 * siteVal j V + 306 →
      ∃ w', RunLe tprog (720 * siteVal j V + 400)
        ⟨some (.cp1 j), w, tcfg x V o acc g⟩
        ⟨some (next j), w', tcfg x V (siteOut j V ++ o) acc g⟩ := by
    intro w₂ U B hr hUO hU hB
    obtain ⟨T, hT, hTa, hTf⟩ := runLe_embed (unLabel j) (embeds j) hr hag
    rw [hstart, hdone] at hT
    have hTss : ∀ k, T (.ss k) = U k := fun k => by
      have := hTa k
      change T (.ss k) = (U k).map id at this
      simpa using this
    have hTeq : T = tcfg x V (siteOut j V ++ o) acc g := by
      apply tcfg_ext
      · intro k hk
        rw [hTss, hU k hk]
      · rw [hTss, hUO]
      all_goals first
        | (rw [hTf _ (fun k => by simp [emb])]; exact hown3 _)
    subst hTeq
    refine ⟨w₂, ((((r₁.trans r₂).trans r₃).le le_rfl).trans hT).mono ?_⟩
    have : s ≤ siteVal j V := by simp [siteVal, hs]
    simp only [List.length_replicate]
    omega
  cases hf : framed j
  · obtain ⟨w₂, U, hr, hUO, hUA, hUH, hUT, hUX, hUf⟩ := UnaryNat.run_raw (siteVal j V) o
      false Si hA3 ((hss3 .H (by decide)).trans rfl)
      ((hss3 .T (by decide)).trans rfl) ((hss3 .O (by decide)).trans rfl)
      ((hss3 .X (by decide)).trans rfl)
    rw [hf] at finish
    refine finish w₂ U _ hr (by simp [hUO, siteOut, hf]) (fun k hk => ?_) le_rfl
    by_cases hkA : k = .A
    · subst hkA
      exact hUA
    by_cases hkH : k = .H
    · subst hkH
      exact hUH
    by_cases hkT : k = .T
    · subst hkT
      exact hUT
    by_cases hkX : k = .X
    · subst hkX
      exact hUX
    rw [hUf k hkA hkH hkT hk hkX]
    exact (hss3 k hkA).trans (by cases k <;> first | rfl | exact absurd rfl hk)
  · obtain ⟨U, hr, hUO, hUA, hUH, hUT, hUf⟩ := UnaryNat.run_framed (siteVal j V) o
      false Si hA3 ((hss3 .H (by decide)).trans rfl)
      ((hss3 .T (by decide)).trans rfl) ((hss3 .O (by decide)).trans rfl)
    rw [hf] at finish
    refine finish false U _ hr (by simp [hUO, siteOut, hf]) (fun k hk => ?_) (by omega)
    by_cases hkA : k = .A
    · subst hkA
      exact hUA
    by_cases hkH : k = .H
    · subst hkH
      exact hUH
    by_cases hkT : k = .T
    · subst hkT
      exact hUT
    rw [hUf k hkA hkH hkT hk]
    exact (hss3 k hkA).trans (by cases k <;> first | rfl | exact absurd rfl hk)

private theorem next_even (k : Fin 5) :
    next ⟨2 * k.val, by omega⟩ = .cp1 ⟨2 * k.val + 1, by omega⟩ := by
  have := k.isLt
  simp only [next]
  split_ifs <;> first | omega | rfl

private theorem next_odd (k : Fin 5) : next ⟨2 * k.val + 1, by omega⟩ = .fr k := by
  have := k.isLt
  simp only [next]
  split_ifs <;> first | omega | (congr 1; ext; simp only; omega)

/-- The sum of the six counts. -/
private def tot (V : Vals) : ℕ := V.s + V.t + V.n + V.c + V.u + V.v

private theorem siteVal_le (j : Fin 11) (V : Vals) : siteVal j V ≤ 3 * tot V + 3 := by
  have h1 : offs j ≤ 3 := by
    unfold offs
    split <;> omega
  have h2 : (src j).val V ≤ tot V := by
    cases src j <;> simp [Src.val, tot] <;> omega
  unfold siteVal
  omega

private theorem siteOut_length_le (j : Fin 11) (V : Vals) :
    (siteOut j V).length ≤ 2 * siteVal j V + 1 := by
  have h := EmitSS.encodeNat_length_le (siteVal j V)
  unfold siteOut
  split
  · simp only [length_delimit]
    omega
  · omega

/-- The frame of the pair written by call sites `2 k + 1` and `2 k`. -/
private def pairOut (k : Fin 5) (V : Vals) : List Bool :=
  delimit (siteOut ⟨2 * k.val + 1, by omega⟩ V ++ siteOut ⟨2 * k.val, by omega⟩ V)

private theorem pairOut_length_le (k : Fin 5) (V : Vals) :
    (pairOut k V).length ≤ 30 * (tot V + 1) := by
  have h1 := siteVal_le ⟨2 * k.val, by omega⟩ V
  have h2 := siteVal_le ⟨2 * k.val + 1, by omega⟩ V
  have h3 := siteOut_length_le ⟨2 * k.val, by omega⟩ V
  have h4 := siteOut_length_le ⟨2 * k.val + 1, by omega⟩ V
  simp only [pairOut, length_delimit, List.length_append]
  omega

/-- One pair: write its second component raw, then its first component framed, and frame the
pair onto the reversed accumulator. -/
private theorem pair_run (k : Fin 5) (x : List Bool) (V : Vals) (acc g : List Bool) (w : Bool) :
    ∃ w', RunLe tprog (4400 * (tot V + 2))
      ⟨some (.cp1 ⟨2 * k.val, by omega⟩), w, tcfg x V [] acc g⟩
      ⟨some (nextFr k), w', tcfg x V [] ((pairOut k V).reverse ++ acc) g⟩ := by
  obtain ⟨w₁, r₁⟩ := site_run ⟨2 * k.val, by omega⟩ x V [] acc g w
  rw [next_even] at r₁
  obtain ⟨w₂, r₂⟩ := site_run ⟨2 * k.val + 1, by omega⟩ x V
    (siteOut ⟨2 * k.val, by omega⟩ V ++ []) acc g w₁
  rw [next_odd] at r₂
  set P := siteOut ⟨2 * k.val + 1, by omega⟩ V ++ siteOut ⟨2 * k.val, by omega⟩ V with hP
  obtain ⟨S, r₃, h3a, h3b, h3f⟩ := emitFrame_run (M := tprog) (self := TLab.fr k)
    (next := nextFr k) (a := TK.ss .O) (b := .own .acc) (d := some) (g := id) rfl (by simp)
    id (fun _ => rfl) P [] w₂ (tcfg x V (siteOut ⟨2 * k.val + 1, by omega⟩ V ++
      (siteOut ⟨2 * k.val, by omega⟩ V ++ [])) acc g) rfl (by simp [tcfg, P])
  have hS : S = tcfg x V [] ((pairOut k V).reverse ++ acc) g := by
    apply tcfg_ext
    · intro k hk
      rw [h3f _ (by simpa using hk) (by simp)]
      exact tcfg_ss_ne _ _ _ _ _ k hk
    · exact h3a
    all_goals first
      | (rw [h3f _ (by simp) (by simp)]; rfl)
      | (rw [h3b]; simp [tcfg, pairOut, P])
  subst hS
  refine ⟨false, ((r₁.trans r₂).trans (r₃.le le_rfl)).mono ?_⟩
  have h1 := siteVal_le ⟨2 * k.val, by omega⟩ V
  have h2 := siteVal_le ⟨2 * k.val + 1, by omega⟩ V
  have h3 := siteOut_length_le ⟨2 * k.val, by omega⟩ V
  have h4 := siteOut_length_le ⟨2 * k.val + 1, by omega⟩ V
  simp only [P, List.length_append]
  omega

/-- The bits of one encoded edge `(p, q)` inside an encoded edge list. -/
private def pairBits (p q : ℕ) : List Bool :=
  delimit (delimit (Computability.encodeNat p) ++ Computability.encodeNat q)

private theorem pairOut_zero (V : Vals) : pairOut 0 V = pairBits (3 * V.u + 2) (3 * V.v) := by
  simp [pairOut, siteOut, siteVal, src, offs, framed, Src.val, pairBits]

private theorem pairOut_one (V : Vals) : pairOut 1 V = pairBits (3 * V.t + 2) (3 * V.n) := by
  simp [pairOut, siteOut, siteVal, src, offs, framed, Src.val, pairBits]

private theorem pairOut_two (V : Vals) : pairOut 2 V = pairBits (3 * V.n + 2) (3 * V.s) := by
  simp [pairOut, siteOut, siteVal, src, offs, framed, Src.val, pairBits]

private theorem pairOut_three (V : Vals) : pairOut 3 V = pairBits (3 * V.n) (3 * V.n + 1) := by
  simp [pairOut, siteOut, siteVal, src, offs, framed, Src.val, pairBits]

private theorem pairOut_four (V : Vals) :
    pairOut 4 V = pairBits (3 * V.n + 1) (3 * V.n + 2) := by
  simp [pairOut, siteOut, siteVal, src, offs, framed, Src.val, pairBits]

/-! #### Reading the unary numbers -/

private theorem rdS_run (m : ℕ) (rest : List Bool) (hr : rest.head?.getD false = false)
    (w : Bool) :
    Run tprog (m + 1)
      ⟨some .rdS, w, tcfg (List.replicate m true ++ rest) ⟨0, 0, 0, 0, 0, 0⟩ [] [] []⟩
      ⟨some .popS, false, tcfg rest ⟨m, 0, 0, 0, 0, 0⟩ [] [] (List.replicate (3 * m) true)⟩ := by
  obtain ⟨S', r, ha, hb, hc, hf⟩ := tri_run (self := .rdS) (nxt := .popS) (k := .sv)
    (k' := .gb) rfl (by decide) (by decide) (by decide) rest hr m w
    (tcfg (List.replicate m true ++ rest) ⟨0, 0, 0, 0, 0, 0⟩ [] [] []) rfl
  have e : S' = tcfg rest ⟨m, 0, 0, 0, 0, 0⟩ [] [] (List.replicate (3 * m) true) := by
    apply tcfg_ext
    all_goals first
      | (intro k hk; rw [hf _ (by simp) (by simp) (by simp)]; exact tcfg_ss_ne _ _ _ _ _ k hk)
      | (simpa [tcfg] using ha)
      | (simpa [tcfg] using hb)
      | (simpa [tcfg] using hc)
      | (rw [hf _ (by simp) (by simp) (by simp)]; rfl)
  rwa [e] at r

private theorem rdT_run (m s : ℕ) (rest g : List Bool) (hr : rest.head?.getD false = false)
    (w : Bool) :
    Run tprog (m + 1)
      ⟨some .rdT, w, tcfg (List.replicate m true ++ rest) ⟨s, 0, 0, 0, 0, 0⟩ [] [] g⟩
      ⟨some .popT, false,
        tcfg rest ⟨s, m, 0, 0, 0, 0⟩ [] [] (List.replicate (3 * m) true ++ g)⟩ := by
  obtain ⟨S', r, ha, hb, hc, hf⟩ := tri_run (self := .rdT) (nxt := .popT) (k := .tv)
    (k' := .gb) rfl (by decide) (by decide) (by decide) rest hr m w
    (tcfg (List.replicate m true ++ rest) ⟨s, 0, 0, 0, 0, 0⟩ [] [] g) rfl
  have e : S' = tcfg rest ⟨s, m, 0, 0, 0, 0⟩ [] [] (List.replicate (3 * m) true ++ g) := by
    apply tcfg_ext
    all_goals first
      | (intro k hk; rw [hf _ (by simp) (by simp) (by simp)]; exact tcfg_ss_ne _ _ _ _ _ k hk)
      | (simpa [tcfg] using ha)
      | (simpa [tcfg] using hb)
      | (simpa [tcfg] using hc)
      | (rw [hf _ (by simp) (by simp) (by simp)]; rfl)
  rwa [e] at r

private theorem rdN_run (m s t : ℕ) (rest g : List Bool) (hr : rest.head?.getD false = false)
    (w : Bool) :
    Run tprog (m + 1)
      ⟨some .rdN, w, tcfg (List.replicate m true ++ rest) ⟨s, t, 0, 0, 0, 0⟩ [] [] g⟩
      ⟨some .popN, false, tcfg rest ⟨s, t, m, m, 0, 0⟩ [] [] g⟩ := by
  obtain ⟨S', r, ha, hb, hc, hf⟩ := tri_run (self := .rdN) (nxt := .popN) (k := .nv)
    (k' := .cv) rfl (by decide) (by decide) (by decide) rest hr m w
    (tcfg (List.replicate m true ++ rest) ⟨s, t, 0, 0, 0, 0⟩ [] [] g) rfl
  have e : S' = tcfg rest ⟨s, t, m, m, 0, 0⟩ [] [] g := by
    apply tcfg_ext
    all_goals first
      | (intro k hk; rw [hf _ (by simp) (by simp) (by simp)]; exact tcfg_ss_ne _ _ _ _ _ k hk)
      | (simpa [tcfg] using ha)
      | (simpa [tcfg] using hb)
      | (simpa [tcfg] using hc)
      | (rw [hf _ (by simp) (by simp) (by simp)]; rfl)
  rwa [e] at r

private theorem rdU_run (m s t n c : ℕ) (rest acc g : List Bool)
    (hr : rest.head?.getD false = false) (w : Bool) :
    Run tprog (m + 1)
      ⟨some .rdU, w, tcfg (List.replicate m true ++ rest) ⟨s, t, n, c, 0, 0⟩ [] acc g⟩
      ⟨some .popU, false,
        tcfg rest ⟨s, t, n, c, m, 0⟩ [] acc (List.replicate (3 * m) true ++ g)⟩ := by
  obtain ⟨S', r, ha, hb, hc, hf⟩ := tri_run (self := .rdU) (nxt := .popU) (k := .uv)
    (k' := .gb) rfl (by decide) (by decide) (by decide) rest hr m w
    (tcfg (List.replicate m true ++ rest) ⟨s, t, n, c, 0, 0⟩ [] acc g) rfl
  have e : S' = tcfg rest ⟨s, t, n, c, m, 0⟩ [] acc (List.replicate (3 * m) true ++ g) := by
    apply tcfg_ext
    all_goals first
      | (intro k hk; rw [hf _ (by simp) (by simp) (by simp)]; exact tcfg_ss_ne _ _ _ _ _ k hk)
      | (simpa [tcfg] using ha)
      | (simpa [tcfg] using hb)
      | (simpa [tcfg] using hc)
      | (rw [hf _ (by simp) (by simp) (by simp)]; rfl)
  rwa [e] at r

private theorem rdV_run (m s t n c u : ℕ) (rest acc g : List Bool)
    (hr : rest.head?.getD false = false) (w : Bool) :
    Run tprog (m + 1)
      ⟨some .rdV, w, tcfg (List.replicate m true ++ rest) ⟨s, t, n, c, u, 0⟩ [] acc g⟩
      ⟨some .popV, false,
        tcfg rest ⟨s, t, n, c, u, m⟩ [] acc (List.replicate (3 * m) true ++ g)⟩ := by
  obtain ⟨S', r, ha, hb, hc, hf⟩ := tri_run (self := .rdV) (nxt := .popV) (k := .vv)
    (k' := .gb) rfl (by decide) (by decide) (by decide) rest hr m w
    (tcfg (List.replicate m true ++ rest) ⟨s, t, n, c, u, 0⟩ [] acc g) rfl
  have e : S' = tcfg rest ⟨s, t, n, c, u, m⟩ [] acc (List.replicate (3 * m) true ++ g) := by
    apply tcfg_ext
    all_goals first
      | (intro k hk; rw [hf _ (by simp) (by simp) (by simp)]; exact tcfg_ss_ne _ _ _ _ _ k hk)
      | (simpa [tcfg] using ha)
      | (simpa [tcfg] using hb)
      | (simpa [tcfg] using hc)
      | (rw [hf _ (by simp) (by simp) (by simp)]; rfl)
  rwa [e] at r

/-! #### One edge of the input -/

/-- Discard the endpoints of the current edge. -/
private theorem clean_run (x : List Bool) (s t n c u v : ℕ) (acc g : List Bool) (w : Bool) :
    ∃ w' g', Run tprog (3 * u + 3 * v + 2) ⟨some .clU, w, tcfg x ⟨s, t, n, c, u, v⟩ [] acc g⟩
      ⟨some .top, w', tcfg x ⟨s, t, n, c, 0, 0⟩ [] acc g'⟩ := by
  obtain ⟨w₁, S₁, r₁, h1a, h1b, h1f⟩ := moveB_run (M := tprog) (self := TLab.clU)
    (next := .clV) (a := TK.own .uv) (b := .own .gb) (d := some) (g := id) rfl (by simp)
    (List.replicate (3 * u) true) (List.replicate (3 * u) true) [] w
    (tcfg x ⟨s, t, n, c, u, v⟩ [] acc g) (by simp [tcfg]) (by simp [IsBitBlock]) rfl
  have e₁ : S₁ = tcfg x ⟨s, t, n, c, 0, v⟩ [] acc (List.replicate (3 * u) true ++ g) := by
    apply tcfg_ext
    · intro k hk
      rw [h1f _ (by simp) (by simp)]
      exact tcfg_ss_ne _ _ _ _ _ k hk
    · rw [h1f _ (by simp) (by simp)]
      rfl
    all_goals first
      | (simpa [tcfg] using h1a)
      | (simpa [tcfg] using h1b)
      | (rw [h1f _ (by simp) (by simp)]; rfl)
  subst e₁
  obtain ⟨w₂, S₂, r₂, h2a, h2b, h2f⟩ := moveB_run (M := tprog) (self := TLab.clV)
    (next := .top) (a := TK.own .vv) (b := .own .gb) (d := some) (g := id) rfl (by simp)
    (List.replicate (3 * v) true) (List.replicate (3 * v) true) [] w₁
    (tcfg x ⟨s, t, n, c, 0, v⟩ [] acc (List.replicate (3 * u) true ++ g))
    (by simp [tcfg]) (by simp [IsBitBlock]) rfl
  have e₂ : S₂ = tcfg x ⟨s, t, n, c, 0, 0⟩ [] acc
      (List.replicate (3 * v) true ++ (List.replicate (3 * u) true ++ g)) := by
    apply tcfg_ext
    · intro k hk
      rw [h2f _ (by simp) (by simp)]
      exact tcfg_ss_ne _ _ _ _ _ k hk
    · rw [h2f _ (by simp) (by simp)]
      rfl
    all_goals first
      | (simpa [tcfg] using h2a)
      | (simpa [tcfg] using h2b)
      | (rw [h2f _ (by simp) (by simp)]; rfl)
  subst e₂
  exact ⟨w₂, _, (r₁.trans r₂).of_eq (by simp; omega)⟩

/-- One complete edge `(u, v)` of the input. -/
private theorem edge_run (u v : ℕ) (r : List Bool) (s t n c : ℕ) (acc g : List Bool)
    (w : Bool) :
    ∃ w' g', RunLe tprog (4410 * (s + t + n + c + u + v + 2))
      ⟨some .top, w, tcfg (List.replicate u true ++ false :: (List.replicate v true ++ false :: r))
        ⟨s, t, n, c, 0, 0⟩ [] acc g⟩
      ⟨some .top, w', tcfg r ⟨s, t, n, c, 0, 0⟩ []
        ((pairBits (3 * u + 2) (3 * v)).reverse ++ acc) g'⟩ := by
  have r₀ := top_step (List.replicate u true ++ false :: (List.replicate v true ++ false :: r))
    (by simp) ⟨s, t, n, c, 0, 0⟩ [] acc g w
  have r₁ := rdU_run u s t n c (false :: (List.replicate v true ++ false :: r)) acc g rfl true
  have r₂ := pop_step .popU .rdV rfl (false :: (List.replicate v true ++ false :: r))
    ⟨s, t, n, c, u, 0⟩ [] acc (List.replicate (3 * u) true ++ g) false false _ rfl
  have r₃ := rdV_run v s t n c u (false :: r) acc (List.replicate (3 * u) true ++ g) rfl true
  have r₄ := pop_step .popV (.cp1 0) rfl (false :: r) ⟨s, t, n, c, u, v⟩ [] acc
    (List.replicate (3 * v) true ++ (List.replicate (3 * u) true ++ g)) false false _ rfl
  obtain ⟨w₅, r₅⟩ := pair_run 0 r ⟨s, t, n, c, u, v⟩ acc
    (List.replicate (3 * v) true ++ (List.replicate (3 * u) true ++ g)) true
  rw [pairOut_zero] at r₅
  obtain ⟨w₆, g₆, r₆⟩ := clean_run r s t n c u v ((pairBits (3 * u + 2) (3 * v)).reverse ++ acc)
    (List.replicate (3 * v) true ++ (List.replicate (3 * u) true ++ g)) w₅
  refine ⟨w₆, g₆, ((((r₀.trans r₁).trans r₂).trans r₃).trans r₄).le le_rfl |>.trans r₅ |>.trans
    (r₆.le le_rfl) |>.mono ?_⟩
  simp only [tot]
  omega

/-! #### The edges inside the triples, and the end of the run -/

private theorem tcfg_nv_succ (x : List Bool) (s t n c u v : ℕ) (o acc g : List Bool) :
    tcfg x ⟨s, t, n + 1, c, u, v⟩ o acc g = update (tcfg x ⟨s, t, n, c, u, v⟩ o acc g) (.own .nv)
      (true :: true :: true :: List.replicate (3 * n) true) := by
  funext k
  rcases k with k | q
  · rw [update_of_ne (by simp)]
    cases k <;> rfl
  · cases q
    case nv =>
      simp only [update_self]
      change List.replicate (3 * (n + 1)) true =
        true :: true :: true :: List.replicate (3 * n) true
      rw [show 3 * (n + 1) = 3 * n + 1 + 1 + 1 by ring]
      rfl
    all_goals rfl

private theorem dec_zero (s t c : ℕ) (A g : List Bool) (w : Bool) :
    Run tprog 1 ⟨some .dec, w, tcfg [] ⟨s, t, 0, c, 0, 0⟩ [] A g⟩
      ⟨some .fin, false, tcfg [] ⟨s, t, 0, c, 0, 0⟩ [] A g⟩ :=
  Run.single (by simp [tprog, TM2.stepAux, tcfg])

private theorem dec_succ (s t n c : ℕ) (A g : List Bool) (w : Bool) :
    Run tprog 1 ⟨some .dec, w, tcfg [] ⟨s, t, n + 1, c, 0, 0⟩ [] A g⟩
      ⟨some (.cp1 6), true, tcfg [] ⟨s, t, n, c, 0, 0⟩ [] A g⟩ := by
  apply Run.single
  rw [tcfg_nv_succ]
  simp only [tprog, TM2.stepAux, update_self, update_idem, List.head?_cons, Option.isSome_some,
    id, Bool.cond_true, List.tail_cons]
  congr
  rw [show List.replicate (3 * n) true = tcfg [] ⟨s, t, n, c, 0, 0⟩ [] A g (.own .nv) from rfl,
    update_eq_self]

/-- The edges inside the triples `n, n - 1, …, 0`, in this order. -/
private def tripBits : ℕ → List Bool
  | 0 => pairBits (3 * 0) (3 * 0 + 1) ++ pairBits (3 * 0 + 1) (3 * 0 + 2)
  | v + 1 => pairBits (3 * (v + 1)) (3 * (v + 1) + 1) ++
      pairBits (3 * (v + 1) + 1) (3 * (v + 1) + 2) ++ tripBits v

/-- The loop writing the edges inside the triples. -/
private theorem gad_run (s t c : ℕ) (g : List Bool) :
    ∀ (n : ℕ) (A : List Bool) (w : Bool), n ≤ c →
      ∃ w', RunLe tprog ((n + 1) * (8800 * (s + t + c + c + 2) + 1))
        ⟨some (.cp1 6), w, tcfg [] ⟨s, t, n, c, 0, 0⟩ [] A g⟩
        ⟨some .fin, w', tcfg [] ⟨s, t, 0, c, 0, 0⟩ [] ((tripBits n).reverse ++ A) g⟩
  | 0, A, w, _ => by
    obtain ⟨w₃, r₃⟩ := pair_run 3 [] ⟨s, t, 0, c, 0, 0⟩ A g w
    rw [pairOut_three] at r₃
    obtain ⟨w₄, r₄⟩ := pair_run 4 [] ⟨s, t, 0, c, 0, 0⟩
      ((pairBits (3 * 0) (3 * 0 + 1)).reverse ++ A) g w₃
    rw [pairOut_four] at r₄
    have r₅ := dec_zero s t c ((pairBits (3 * 0 + 1) (3 * 0 + 2)).reverse ++
      ((pairBits (3 * 0) (3 * 0 + 1)).reverse ++ A)) g w₄
    have hA : (tripBits 0).reverse ++ A = (pairBits (3 * 0 + 1) (3 * 0 + 2)).reverse ++
        ((pairBits (3 * 0) (3 * 0 + 1)).reverse ++ A) := by
      simp [tripBits, List.reverse_append]
    rw [hA]
    refine ⟨false, ((r₃.trans r₄).trans (r₅.le le_rfl)).mono ?_⟩
    simp only [tot, Nat.zero_add, Nat.one_mul]
    omega
  | n + 1, A, w, hn => by
    obtain ⟨w₃, r₃⟩ := pair_run 3 [] ⟨s, t, n + 1, c, 0, 0⟩ A g w
    rw [pairOut_three] at r₃
    obtain ⟨w₄, r₄⟩ := pair_run 4 [] ⟨s, t, n + 1, c, 0, 0⟩
      ((pairBits (3 * (n + 1)) (3 * (n + 1) + 1)).reverse ++ A) g w₃
    rw [pairOut_four] at r₄
    have r₅ := dec_succ s t n c ((pairBits (3 * (n + 1) + 1) (3 * (n + 1) + 2)).reverse ++
      ((pairBits (3 * (n + 1)) (3 * (n + 1) + 1)).reverse ++ A)) g w₄
    obtain ⟨w₆, r₆⟩ := gad_run s t c g n ((pairBits (3 * (n + 1) + 1) (3 * (n + 1) + 2)).reverse ++
      ((pairBits (3 * (n + 1)) (3 * (n + 1) + 1)).reverse ++ A)) true (by omega)
    have hA : (tripBits (n + 1)).reverse ++ A = (tripBits n).reverse ++
        ((pairBits (3 * (n + 1) + 1) (3 * (n + 1) + 2)).reverse ++
          ((pairBits (3 * (n + 1)) (3 * (n + 1) + 1)).reverse ++ A)) := by
      simp [tripBits, List.reverse_append]
    rw [hA]
    refine ⟨w₆, (((r₃.trans r₄).trans (r₅.le le_rfl)).trans r₆).mono ?_⟩
    rw [Nat.succ_mul (n + 1)]
    simp only [tot]
    omega

private theorem pairBits_length_le (p q : ℕ) : (pairBits p q).length ≤ 4 * p + 2 * q + 3 := by
  have hp := EmitSS.encodeNat_length_le p
  have hq := EmitSS.encodeNat_length_le q
  simp only [pairBits, length_delimit, List.length_append]
  omega

private theorem tripBits_length_le : ∀ n, (tripBits n).length ≤ (n + 1) * (36 * n + 16)
  | 0 => by
    have h1 := pairBits_length_le (3 * 0) (3 * 0 + 1)
    have h2 := pairBits_length_le (3 * 0 + 1) (3 * 0 + 2)
    simp only [tripBits, List.length_append]
    omega
  | n + 1 => by
    have h1 := pairBits_length_le (3 * (n + 1)) (3 * (n + 1) + 1)
    have h2 := pairBits_length_le (3 * (n + 1) + 1) (3 * (n + 1) + 2)
    have h3 := tripBits_length_le n
    simp only [tripBits, List.length_append]
    nlinarith

/-- The end of the input: write the two edges closing the extra triple, the edges inside the
triples, move the accumulated edge list to the output and write the vertex count. -/
private theorem tail_run (s t n : ℕ) (acc g : List Bool) (w : Bool) :
    ∃ w' T, RunLe tprog (acc.length + 30000 * (s + t + n + n + 2) ^ 2)
      ⟨some (.cp1 2), w, tcfg [] ⟨s, t, n, n, 0, 0⟩ [] acc g⟩ ⟨some .done, w', T⟩ ∧
      T (.ss .O) = delimit (Computability.encodeNat (3 * n + 3)) ++
        (acc.reverse ++ pairBits (3 * t + 2) (3 * n) ++ pairBits (3 * n + 2) (3 * s) ++
          tripBits n) := by
  obtain ⟨w₁, r₁⟩ := pair_run 1 [] ⟨s, t, n, n, 0, 0⟩ acc g w
  rw [pairOut_one] at r₁
  obtain ⟨w₂, r₂⟩ := pair_run 2 [] ⟨s, t, n, n, 0, 0⟩
    ((pairBits (3 * t + 2) (3 * n)).reverse ++ acc) g w₁
  rw [pairOut_two] at r₂
  set A := (pairBits (3 * n + 2) (3 * s)).reverse ++ ((pairBits (3 * t + 2) (3 * n)).reverse ++
    acc) with hA
  obtain ⟨w₃, r₃⟩ := gad_run s t n g n A w₂ le_rfl
  set F := (tripBits n).reverse ++ A with hF
  obtain ⟨w₄, S₄, r₄, h4a, h4b, h4f⟩ := moveB_run (M := tprog) (self := TLab.fin)
    (next := .cp1 10) (a := TK.own .acc) (b := .ss .O) (d := some) (g := id) rfl (by simp)
    F F [] w₃ (tcfg [] ⟨s, t, 0, n, 0, 0⟩ [] F g) (by simp [tcfg]) (by simp [IsBitBlock]) rfl
  have e₄ : S₄ = tcfg [] ⟨s, t, 0, n, 0, 0⟩ F.reverse [] g := by
    apply tcfg_ext
    all_goals first
      | (intro k hk; rw [h4f _ (by simp) (by simpa using hk)];
          exact tcfg_ss_ne _ _ _ _ _ k hk)
      | (simpa [tcfg] using h4a)
      | (simpa [tcfg] using h4b)
      | (rw [h4f _ (by simp) (by simp)]; rfl)
  subst e₄
  obtain ⟨w₅, r₅⟩ := site_run 10 [] ⟨s, t, 0, n, 0, 0⟩ F.reverse [] g w₄
  have hn : next 10 = .done := rfl
  rw [hn] at r₅
  refine ⟨w₅, _, ((((r₁.trans r₂).trans r₃).trans (r₄.le le_rfl)).trans r₅).mono ?_, ?_⟩
  · have hFl : F.length ≤ acc.length + (12 * t + 6 * n + 11) + (12 * n + 6 * s + 11) +
        (n + 1) * (36 * n + 16) := by
      have := pairBits_length_le (3 * t + 2) (3 * n)
      have := pairBits_length_le (3 * n + 2) (3 * s)
      have := tripBits_length_le n
      simp only [hF, hA, List.length_append, List.length_reverse]
      omega
    have hsv : siteVal 10 ⟨s, t, 0, n, 0, 0⟩ = 3 * n + 3 := rfl
    simp only [tot, hsv]
    nlinarith
  · have : siteOut 10 ⟨s, t, 0, n, 0, 0⟩ = delimit (Computability.encodeNat (3 * n + 3)) := rfl
    simp [tcfg, this, hF, hA, List.reverse_append, List.append_assoc]

/-! #### The function the transducer computes -/

/-- The number of leading ones. -/
private def ones (x : List Bool) : ℕ := (x.takeWhile id).length

private theorem ones_split : ∀ x : List Bool, x = List.replicate (ones x) true ++ x.dropWhile id
  | [] => rfl
  | true :: t => by
    have := ones_split t
    simp only [ones, List.takeWhile_cons, id, ↓reduceIte, List.length_cons,
      List.dropWhile_cons, List.replicate_succ, List.cons_append] at this ⊢
    exact congrArg _ this
  | false :: t => by simp [ones]

private theorem dropWhile_head : ∀ x : List Bool, (x.dropWhile id).head?.getD false = false
  | [] => rfl
  | true :: t => by simpa using dropWhile_head t
  | false :: t => rfl

private theorem head_false {x r : List Bool} {b : Bool} (h : x.dropWhile id = b :: r) :
    b = false := by
  have := dropWhile_head x
  rw [h] at this
  simpa using this

private theorem length_split (x : List Bool) : x.length = ones x + (x.dropWhile id).length := by
  conv_lhs => rw [ones_split x]
  simp

/-- The edge loop as a function: the bits of the edges `(3 u + 2, 3 v)`, or `none` when the
input ends inside an edge. -/
private def edgesF (x : List Bool) : Option (List Bool) :=
  if x = [] then some [] else
  match h₁ : x.dropWhile id with
  | [] => none
  | _ :: r =>
    match h₂ : r.dropWhile id with
    | [] => none
    | _ :: t =>
      have : t.length < x.length := by
        have a := List.length_dropWhile_le id x
        have b := List.length_dropWhile_le id r
        rw [h₁] at a
        rw [h₂] at b
        simp only [List.length_cons] at a b
        omega
      (edgesF t).map fun p => pairBits (3 * ones x + 2) (3 * ones r) ++ p
termination_by x.length

private theorem edgesF_nil : edgesF [] = some [] := by
  rw [edgesF]
  simp

private theorem edgesF_none₁ {x : List Bool} (hx : x ≠ []) (h₁ : x.dropWhile id = []) :
    edgesF x = none := by
  rw [edgesF]
  simp only [hx, ite_false]
  split
  · rfl
  · rename_i h
    rw [h₁] at h
    cases h

private theorem edgesF_none₂ {x r : List Bool} {b : Bool} (hx : x ≠ [])
    (h₁ : x.dropWhile id = b :: r) (h₂ : r.dropWhile id = []) : edgesF x = none := by
  rw [edgesF]
  simp only [hx, ite_false]
  split
  · rfl
  · rename_i r' h
    rw [h₁] at h
    obtain ⟨-, rfl⟩ := List.cons.inj h
    split
    · rfl
    · rename_i h'
      rw [h₂] at h'
      cases h'

private theorem edgesF_cons {x r t : List Bool} {b b' : Bool} (hx : x ≠ [])
    (h₁ : x.dropWhile id = b :: r) (h₂ : r.dropWhile id = b' :: t) :
    edgesF x = (edgesF t).map fun p => pairBits (3 * ones x + 2) (3 * ones r) ++ p := by
  rw [edgesF]
  simp only [hx, ite_false]
  split
  · rename_i h
    rw [h₁] at h
    cases h
  · rename_i r' h
    rw [h₁] at h
    obtain ⟨-, rfl⟩ := List.cons.inj h
    split
    · rename_i h'
      rw [h₂] at h'
      cases h'
    · rename_i t' h'
      rw [h₂] at h'
      obtain ⟨-, rfl⟩ := List.cons.inj h'
      rfl

/-- The output of the edge loop started with accumulator `acc`. -/
private def loopOut (s t n : ℕ) (acc x : List Bool) : List Bool :=
  match edgesF x with
  | none => []
  | some be => delimit (Computability.encodeNat (3 * n + 3)) ++
      (acc.reverse ++ be ++ pairBits (3 * t + 2) (3 * n) ++ pairBits (3 * n + 2) (3 * s) ++
        tripBits n)

/-- The transducer's function on all bit strings. -/
private def convF (x : List Bool) : List Bool :=
  match x.dropWhile id with
  | [] => []
  | _ :: r =>
    match r.dropWhile id with
    | [] => []
    | _ :: r' =>
      match r'.dropWhile id with
      | [] => []
      | _ :: r'' => loopOut (ones x) (ones r) (ones r') [] r''

/-- The step bound of the edge loop. -/
private def bnd (M L A : ℕ) : ℕ := 5000 * (M + L + 2) * (L + 1) + 2 * A + 30000 * (M + 2) ^ 2

private theorem bnd_step (M u v L A G : ℕ) (hG : G ≤ 12 * (u + v + 1)) :
    4410 * (M + u + v + 2) + bnd M L (G + A) ≤ bnd M (L + u + v + 2) A := by
  unfold bnd
  have q1 : (M + L + 2) * (L + 1) ≤ (M + (L + u + v + 2) + 2) * (L + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  have q2 : (M + (L + u + v + 2) + 2) * (L + u + v + 2 + 1) =
      (M + (L + u + v + 2) + 2) * (L + 1) + (M + (L + u + v + 2) + 2) * (u + v + 2) := by ring
  have q3 : (M + u + v + 2) * 2 ≤ (M + (L + u + v + 2) + 2) * (u + v + 2) :=
    Nat.mul_le_mul (by omega) (by omega)
  have e1 : 5000 * (M + (L + u + v + 2) + 2) * (L + u + v + 2 + 1) =
      5000 * ((M + (L + u + v + 2) + 2) * (L + 1)) +
        5000 * ((M + (L + u + v + 2) + 2) * (u + v + 2)) := by
    rw [Nat.mul_assoc, q2, Nat.mul_add]
  have e0 : 5000 * (M + L + 2) * (L + 1) = 5000 * ((M + L + 2) * (L + 1)) := Nat.mul_assoc _ _ _
  rw [e0, e1]
  omega

private theorem loop_run (s t n : ℕ) (x : List Bool) (acc g : List Bool) (w : Bool) :
    ∃ w' T, RunLe tprog (bnd (s + t + n + n) x.length acc.length)
      ⟨some .top, w, tcfg x ⟨s, t, n, n, 0, 0⟩ [] acc g⟩ ⟨some .done, w', T⟩ ∧
      T (.ss .O) = loopOut s t n acc x := by
  by_cases hx : x = []
  · subst hx
    have r₀ := top_empty ⟨s, t, n, n, 0, 0⟩ [] acc g w
    obtain ⟨w', T, r, hT⟩ := tail_run s t n acc g false
    refine ⟨w', T, ((r₀.le le_rfl).trans r).mono ?_, ?_⟩
    · simp only [bnd, List.length_nil]
      nlinarith
    · rw [hT, loopOut, edgesF_nil]
      simp
  have hsplit := ones_split x
  have r₀ := top_step x hx ⟨s, t, n, n, 0, 0⟩ [] acc g w
  cases h₁ : x.dropWhile id with
  | nil =>
    rw [h₁, List.append_nil] at hsplit
    have r₁ := rdU_run (ones x) s t n n [] acc g rfl true
    rw [List.append_nil, ← hsplit] at r₁
    have r₂ := pop_fail .popU .rdV rfl ⟨s, t, n, n, ones x, 0⟩ [] acc
      (List.replicate (3 * ones x) true ++ g) false
    refine ⟨false, _, ((r₀.trans r₁).trans r₂).le le_rfl |>.mono ?_, ?_⟩
    · have : ones x ≤ x.length := by rw [length_split x]; omega
      simp only [bnd]
      nlinarith
    · simp [loopOut, edgesF_none₁ hx h₁, tcfg]
  | cons b r =>
    have hb := head_false h₁
    subst hb
    rw [h₁] at hsplit
    have hsplit' := ones_split r
    have r₁ := rdU_run (ones x) s t n n (false :: r) acc g rfl true
    rw [← hsplit] at r₁
    have r₂ := pop_step .popU .rdV rfl (false :: r) ⟨s, t, n, n, ones x, 0⟩ [] acc
      (List.replicate (3 * ones x) true ++ g) false false r rfl
    cases h₂ : r.dropWhile id with
    | nil =>
      rw [h₂, List.append_nil] at hsplit'
      have r₃ := rdV_run (ones r) s t n n (ones x) [] acc
        (List.replicate (3 * ones x) true ++ g) rfl true
      rw [List.append_nil, ← hsplit'] at r₃
      have r₄ := pop_fail .popV (.cp1 0) rfl ⟨s, t, n, n, ones x, ones r⟩ [] acc
        (List.replicate (3 * ones r) true ++ (List.replicate (3 * ones x) true ++ g)) false
      refine ⟨false, _, ((((r₀.trans r₁).trans r₂).trans r₃).trans r₄).le le_rfl |>.mono ?_,
        ?_⟩
      · have h1 : ones x + 1 + r.length ≤ x.length := by
          rw [length_split x, h₁, List.length_cons]
          omega
        have h2 : ones r ≤ r.length := by
          rw [length_split r]
          omega
        simp only [bnd]
        nlinarith
      · simp [loopOut, edgesF_none₂ hx h₁ h₂, tcfg]
    | cons b' t' =>
      have hb' := head_false h₂
      subst hb'
      rw [h₂] at hsplit'
      have hx' : x = List.replicate (ones x) true ++ false ::
          (List.replicate (ones r) true ++ false :: t') := by
        have h := hsplit
        rw [hsplit'] at h
        exact h
      obtain ⟨w₁, g₁, re⟩ := edge_run (ones x) (ones r) t' s t n n acc g w
      rw [← hx'] at re
      have hlt : t'.length + ones x + ones r + 2 = x.length := by
        rw [length_split x, h₁, List.length_cons, length_split r, h₂, List.length_cons]
        omega
      obtain ⟨w₂, T, rl, hT⟩ := loop_run s t n t'
        ((pairBits (3 * ones x + 2) (3 * ones r)).reverse ++ acc) g₁ w₁
      refine ⟨w₂, T, (re.trans rl).mono ?_, ?_⟩
      · have hg := pairBits_length_le (3 * ones x + 2) (3 * ones r)
        have hb := bnd_step (s + t + n + n) (ones x) (ones r) t'.length acc.length _
          (show (pairBits (3 * ones x + 2) (3 * ones r)).length ≤ 12 * (ones x + ones r + 1) by
            omega)
        simp only [List.length_append, List.length_reverse]
        rw [← hlt]
        convert hb using 2
      · rw [hT]
        unfold loopOut
        rw [edgesF_cons hx h₁ h₂]
        cases edgesF t' with
        | none => rfl
        | some p => simp [List.reverse_append, List.append_assoc]
termination_by x.length
decreasing_by omega


private theorem start_run (x : List Bool) :
    ∃ w' T, RunLe tprog (200000 * (x.length + 1) ^ 2)
      ⟨some .rdS, false, tcfg x ⟨0, 0, 0, 0, 0, 0⟩ [] [] []⟩ ⟨some .done, w', T⟩ ∧
      T (.ss .O) = convF x := by
  have hs := ones_split x
  have hl := length_split x
  have r₁ := rdS_run (ones x) (x.dropWhile id) (dropWhile_head x) false
  rw [← hs] at r₁
  cases h₁ : x.dropWhile id with
  | nil =>
    rw [h₁] at r₁ hl
    have r₂ := pop_fail .popS .rdT rfl ⟨ones x, 0, 0, 0, 0, 0⟩ [] []
      (List.replicate (3 * ones x) true) false
    refine ⟨false, _, (r₁.trans r₂).le le_rfl |>.mono ?_, ?_⟩
    · simp only [List.length_nil, Nat.add_zero] at hl
      nlinarith
    · simp [convF, h₁, tcfg]
  | cons b r =>
    have hb := head_false h₁
    subst hb
    rw [h₁] at r₁ hl
    have r₂ := pop_step .popS .rdT rfl (false :: r) ⟨ones x, 0, 0, 0, 0, 0⟩ [] []
      (List.replicate (3 * ones x) true) false false r rfl
    have hr := ones_split r
    have hrl := length_split r
    have r₃ := rdT_run (ones r) (ones x) (r.dropWhile id) (List.replicate (3 * ones x) true)
      (dropWhile_head r) true
    rw [← hr] at r₃
    cases h₂ : r.dropWhile id with
    | nil =>
      rw [h₂] at r₃ hrl
      have r₄ := pop_fail .popT .rdN rfl ⟨ones x, ones r, 0, 0, 0, 0⟩ [] []
        (List.replicate (3 * ones r) true ++ List.replicate (3 * ones x) true) false
      refine ⟨false, _, (((r₁.trans r₂).trans r₃).trans r₄).le le_rfl |>.mono ?_, ?_⟩
      · simp only [List.length_cons, List.length_nil, Nat.add_zero] at hl hrl
        nlinarith
      · simp [convF, h₁, h₂, tcfg]
    | cons b' r' =>
      have hb' := head_false h₂
      subst hb'
      rw [h₂] at r₃ hrl
      have r₄ := pop_step .popT .rdN rfl (false :: r') ⟨ones x, ones r, 0, 0, 0, 0⟩ [] []
        (List.replicate (3 * ones r) true ++ List.replicate (3 * ones x) true) false false r' rfl
      have hr' := ones_split r'
      have hrl' := length_split r'
      have r₅ := rdN_run (ones r') (ones x) (ones r) (r'.dropWhile id)
        (List.replicate (3 * ones r) true ++ List.replicate (3 * ones x) true)
        (dropWhile_head r') true
      rw [← hr'] at r₅
      cases h₃ : r'.dropWhile id with
      | nil =>
        rw [h₃] at r₅ hrl'
        have r₆ := pop_fail .popN .top rfl ⟨ones x, ones r, ones r', ones r', 0, 0⟩ [] []
          (List.replicate (3 * ones r) true ++ List.replicate (3 * ones x) true) false
        refine ⟨false, _, (((((r₁.trans r₂).trans r₃).trans r₄).trans r₅).trans r₆).le le_rfl
          |>.mono ?_, ?_⟩
        · simp only [List.length_cons, List.length_nil, Nat.add_zero] at hl hrl hrl'
          nlinarith
        · simp [convF, h₁, h₂, h₃, tcfg]
      | cons b'' r'' =>
        have hb'' := head_false h₃
        subst hb''
        rw [h₃] at r₅ hrl'
        have r₆ := pop_step .popN .top rfl (false :: r'') ⟨ones x, ones r, ones r', ones r', 0, 0⟩
          [] [] (List.replicate (3 * ones r) true ++ List.replicate (3 * ones x) true) false
          false r'' rfl
        obtain ⟨w₇, T, r₇, hT⟩ := loop_run (ones x) (ones r) (ones r') r'' []
          (List.replicate (3 * ones r) true ++ List.replicate (3 * ones x) true) true
        refine ⟨w₇, T, ((((((r₁.trans r₂).trans r₃).trans r₄).trans r₅).trans r₆).le
          le_rfl).trans r₇ |>.mono ?_, ?_⟩
        · simp only [List.length_cons] at hl hrl hrl'
          have hA : (ones x + ones r + ones r' + ones r' + r''.length + 2) * (r''.length + 1) ≤
              (3 * x.length + 3) * (x.length + 1) := Nat.mul_le_mul (by omega) (by omega)
          have hB : (ones x + ones r + ones r' + ones r' + 2) ^ 2 ≤ (2 * x.length + 2) ^ 2 :=
            Nat.pow_le_pow_left (by omega) 2
          simp only [bnd, List.length_nil]
          nlinarith
        · rw [hT]
          simp [convF, h₁, h₂, h₃]

private noncomputable instance : Fintype TLab := Fintype.ofList
  ([.rdS, .popS, .rdT, .popT, .rdN, .popN, .top, .rdU, .popU, .rdV, .popV, .clU, .clV, .dec,
      .fin, .done] ++
    (List.finRange 11).map .cp1 ++ (List.finRange 11).map .cp2 ++ (List.finRange 11).map .off ++
    (List.finRange 5).map .fr ++
    ((List.finRange 11).flatMap fun j => (Finset.univ : Finset UnaryNat.Lab).toList.map (.un j)))
  (by intro l; cases l <;> simp)

/-- The transducer as a host component. -/
private noncomputable abbrev comp : Host.Comp where
  K := TK
  Γ := TΓ
  L := TLab
  prog := tprog
  ks := Finset.univ.toList
  ks_nodup := Finset.nodup_toList _
  mem_ks k := by simp

private theorem init_eq (x : List Bool) :
    update (β := fun k => List (TΓ k)) (fun _ => []) (TK.own .inp) (x.map id) =
      tcfg x ⟨0, 0, 0, 0, 0, 0⟩ [] [] [] := by
  funext k
  rcases k with k | q
  · rw [update_of_ne (by simp)]
    cases k <;> rfl
  · cases q <;> simp [tcfg]

/-- The transducer runs in polynomial time. -/
private theorem isPolyTime_convF : ComplexityTheory.IsPolyTime convF := by
  apply Host.isPolyTime_reduction (c := comp) (cX := TK.own .inp) (cO := TK.ss .O)
    (gX := id) (start := TLab.rdS) (done := TLab.done) (Equiv.refl Bool) convF
    (Polynomial.C 200000 * (Polynomial.X + 1) ^ 2) rfl
  intro x
  obtain ⟨w, T, r, hT⟩ := start_run x
  refine ⟨w, T, ?_, ?_⟩
  · rw [init_eq]
    simpa using r
  · change T (.ss .O) = (convF x).map id
    simpa using hT

/-! #### The output on encoded instances -/

private theorem dropWhile_unary (u : ℕ) (r : List Bool) :
    (List.replicate u true ++ false :: r).dropWhile id = false :: r := by
  induction u with
  | zero => rfl
  | succ u ih => simp [List.replicate_succ]

private theorem ones_unary (u : ℕ) (r : List Bool) :
    ones (List.replicate u true ++ false :: r) = u := by
  induction u with
  | zero => rfl
  | succ u ih => simp [ones, List.replicate_succ]

private theorem bitEncode_edges_nil : bitEncode ([] : List (ℕ × ℕ)) = [] := rfl

private theorem bitEncode_edges_cons (e : ℕ × ℕ) (l : List (ℕ × ℕ)) :
    bitEncode (e :: l) = pairBits e.1 e.2 ++ bitEncode l := rfl

private theorem bitEncode_edges_append (l₁ l₂ : List (ℕ × ℕ)) :
    bitEncode (l₁ ++ l₂) = bitEncode l₁ ++ bitEncode l₂ := by
  change ((l₁ ++ l₂).map bitEncode |>.map delimit).flatten =
    (l₁.map bitEncode |>.map delimit).flatten ++ (l₂.map bitEncode |>.map delimit).flatten
  simp

private theorem edgesF_edgeBits : ∀ es : List (ℕ × ℕ),
    edgesF (edgeBits es) = some (bitEncode (es.map fun (e : ℕ × ℕ) => (3 * e.1 + 2, 3 * e.2)))
  | [] => by simp [edgeBits, edgesF_nil, bitEncode_edges_nil]
  | (u, v) :: es => by
    have hx : edgeBits ((u, v) :: es) = List.replicate u true ++ false ::
        (List.replicate v true ++ false :: edgeBits es) := by
      simp [edgeBits, List.append_assoc]
    rw [hx, edgesF_cons (by simp) (dropWhile_unary _ _) (dropWhile_unary _ _),
      edgesF_edgeBits es, ones_unary, ones_unary]
    simp [bitEncode_edges_cons]

private theorem bitEncode_tripleEdges : ∀ n, bitEncode (tripleEdges n) = tripBits n
  | 0 => by simp [tripleEdges, tripleAt, tripBits, bitEncode_edges_cons, bitEncode_edges_nil]
  | n + 1 => by
    rw [tripleEdges, bitEncode_edges_append, bitEncode_tripleEdges n]
    simp [tripleAt, tripBits, bitEncode_edges_cons, bitEncode_edges_nil]

private theorem convF_encodeP (s t n : ℕ) (es : List (ℕ × ℕ)) :
    convF (Cslib.Complexity.Path.encodeP s t n es) =
      bitEncode ((3 * (n + 1), splitList n s t es) : HamiltonianCycleUndirectedInstance) := by
  have hE : Cslib.Complexity.Path.encodeP s t n es = List.replicate s true ++ false ::
      (List.replicate t true ++ false :: (List.replicate n true ++ false :: edgeBits es)) := rfl
  have hI : bitEncode ((3 * (n + 1), splitList n s t es) : HamiltonianCycleUndirectedInstance) =
      delimit (Computability.encodeNat (3 * n + 3)) ++ bitEncode (splitList n s t es) := by
    rw [show 3 * n + 3 = 3 * (n + 1) by ring]
    rfl
  rw [hE, hI, convF]
  simp only [dropWhile_unary, ones_unary]
  rw [loopOut, edgesF_edgeBits]
  simp [splitList, bitEncode_edges_append, bitEncode_tripleEdges, bitEncode_edges_cons]

/-- On the outputs of the SAT to HAMPATH reduction, the transducer agrees with the split
construction. -/
private theorem convF_reduceHam (x : List Bool) :
    convF (reduceHam x) = pathBitsToCycleBits (reduceHam x) := by
  obtain ⟨s, t, n, es, h, hs, ht, hnd, hb⟩ := reduceHam_good x
  rw [h, convF_encodeP]
  simp only [pathBitsToCycleBits, Cslib.Complexity.Path.decodeP_encodeP, hs, ht, and_self,
    ite_true, splitInstance_eq ht hnd hb]

end Split

end Helpers

section Helpers

/-- The reduction from SAT to HAMILTONIAN CYCLE (UNDIRECTED). -/
private def hcRed (x : List Bool) : List Bool := Split.convF (Cslib.Complexity.Karp.reduceHam x)

private theorem isPolyTime_hcRed : ComplexityTheory.IsPolyTime hcRed :=
  ComplexityTheory.IsPolyTime.comp Cslib.Complexity.Karp.isPolyTime_reduceHam
    Split.isPolyTime_convF

private theorem satDec_eq_hcRed (x : List Bool) :
    Cslib.CookLevin.satDec x = hamiltonianCycleUndirectedDec (hcRed x) := by
  rw [hcRed, Split.convF_reduceHam]
  exact (Cslib.Complexity.Karp.satDec_eq_hamPathDec_reduceHam x).trans
    (pathBitsToCycleBits_correct _)

/-- Every output of the reduction encodes an instance. -/
private theorem hcRed_encodes (x : List Bool) :
    ∃ i : HamiltonianCycleUndirectedInstance, hcRed x = BitstringEncoding.bitEncode i := by
  obtain ⟨s, t, n, es, h, hs, ht, -⟩ := reduceHam_good x
  rw [hcRed, Split.convF_reduceHam, h]
  refine ⟨splitInstance n s t es, ?_⟩
  simp [pathBitsToCycleBits, Cslib.Complexity.Path.decodeP_encodeP, hs, ht]

end Helpers

end MetaMathlibExt.Complexity.NPComplete.HamiltonianCycleUndirected

namespace MetaMathlibExt.Complexity.NPComplete.MinimumKEdgeConnectedSubgraph

open MinimumKConnectedSubgraph (MinimumKConnectedSubgraphInstance Graph WellFormed)

section Helpers

open BitstringEncoding Cslib.Complexity.PolynomialEncoding.StreamScan SimpleGraph

/-- A graph given by an edge list has at most as many edges as the list. -/
private theorem ncard_edgeSet_edgeGraph_le (n : ℕ) (E : List (ℕ × ℕ)) :
    (Cslib.Complexity.Karp.edgeGraph n E).edgeSet.ncard ≤ E.length := by
  classical
  have hinj : Function.Injective (Sym2.map (Fin.val : Fin n → ℕ)) :=
    Sym2.map.injective Fin.val_injective
  have hsub : Sym2.map Fin.val '' (Cslib.Complexity.Karp.edgeGraph n E).edgeSet ⊆
      ((E.map fun e => s(e.1, e.2)).toFinset : Set (Sym2 ℕ)) := by
    rintro _ ⟨e, he, rfl⟩
    induction e using Sym2.ind with
    | h a b =>
      simp only [Cslib.Complexity.Karp.edgeGraph, mem_edgeSet, fromRel_adj] at he
      simp only [Sym2.map_mk, List.coe_toFinset, List.mem_map, Set.mem_ofPred_eq, Prod.exists]
      rcases he.2 with h | h
      · exact ⟨a, b, h, rfl⟩
      · exact ⟨b, a, h, Sym2.eq_swap⟩
  calc _ = (Sym2.map Fin.val '' (Cslib.Complexity.Karp.edgeGraph n E).edgeSet).ncard :=
        (Set.ncard_image_of_injective _ hinj).symm
    _ ≤ (((E.map fun e => s(e.1, e.2)).toFinset : Set (Sym2 ℕ))).ncard :=
        Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = (E.map fun e => s(e.1, e.2)).toFinset.card := Set.ncard_coe_finset _
    _ ≤ (E.map fun e => s(e.1, e.2)).length := List.toFinset_card_le _
    _ = E.length := List.length_map _

/-- A `2`-edge-connected spanning subgraph with at most `n` edges of a graph on `n ≥ 2`
vertices is a Hamiltonian cycle, so the graph is Hamiltonian and `n ≥ 3`. -/
private theorem isHamiltonian_of_isEdgeConnected {n : ℕ} {G H : SimpleGraph (Fin n)}
    (hHG : H ≤ G) (hn : 2 ≤ n) (hcard : H.edgeSet.ncard ≤ n)
    (hc : H.IsEdgeConnected ((2 : ℕ) : ℕ∞)) : 3 ≤ n ∧ G.IsHamiltonian := by
  classical
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  have hdeg : ∀ v, 2 ≤ H.degree v := fun v => by exact_mod_cast hc.le_degree (u := v)
  let v₀ : Fin n := ⟨0, by omega⟩
  have h3 : 3 ≤ n := by
    have h₁ := H.degree_lt_card_verts v₀
    have h₂ := hdeg v₀
    simp only [Fintype.card_fin] at h₁
    omega
  have hsum : ∑ v, H.degree v = 2 * H.edgeFinset.card := H.sum_degrees_eq_twice_card_edges
  have hE : H.edgeFinset.card = H.edgeSet.ncard := by
    rw [← Set.ncard_coe_finset, coe_edgeFinset]
  have hle : ∑ v, H.degree v ≤ ∑ _v : Fin n, 2 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    omega
  have heq : ∀ v, H.degree v = 2 := fun v =>
    ((Finset.sum_eq_sum_iff_of_le (fun v _ => hdeg v)).mp
      (le_antisymm (Finset.sum_le_sum fun v _ => hdeg v) hle) v (Finset.mem_univ v)).symm
  have hcyc : H.IsCycles := fun v _ => by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, card_neighborSet_eq_degree, heq]
  have hconn : H.Connected := hc.connected (by norm_num)
  obtain ⟨w, hw⟩ := (H.degree_pos_iff_exists_adj v₀).mp (by rw [heq]; omega)
  obtain ⟨p, hpc, hpv⟩ := hcyc.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
    (c := H.connectedComponentMk v₀) rfl ⟨w, hw⟩
  have hham : p.IsHamiltonianCycle := by
    refine Walk.isHamiltonianCycle_iff_isCycle_and_forall_mem_support.mpr ⟨hpc, fun x => ?_⟩
    rw [← Walk.mem_verts_toSubgraph, hpv, ConnectedComponent.mem_supp_iff]
    exact ConnectedComponent.eq.mpr (hconn.preconnected x v₀)
  exact ⟨h3, IsHamiltonian.mono hHG fun _ => ⟨v₀, p, hham⟩⟩

/-- The edges of a Hamiltonian cycle of a graph on `n ≥ 3` vertices form a `2`-edge-connected
spanning subgraph with at most `n` edges, and the graph has at least `n` edges. -/
private theorem exists_isEdgeConnected_of_isHamiltonian {n : ℕ} {G : SimpleGraph (Fin n)}
    (hn : 3 ≤ n) (h : G.IsHamiltonian) : n ≤ G.edgeSet.ncard ∧
      ∃ H : SimpleGraph (Fin n), H ≤ G ∧ H.edgeSet.ncard ≤ n ∧
        H.IsEdgeConnected ((2 : ℕ) : ℕ∞) := by
  classical
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  obtain ⟨p, hp⟩ := h.exists_isHamiltonianCycle ⟨0, by omega⟩
  have hlen : p.length = n := hp.length_eq.trans (Fintype.card_fin n)
  have hG := hp.isCycle.isTrail.length_le_ncard_edgeSet
  refine ⟨by omega, p.toSubgraph.spanningCoe, Subgraph.spanningCoe_le _, ?_, ?_⟩
  · have hsub : p.toSubgraph.spanningCoe.edgeSet ⊆ (p.edges.toFinset : Set (Sym2 (Fin n))) := by
      intro e he
      induction e using Sym2.ind with
      | h a b =>
        rw [mem_edgeSet, Subgraph.spanningCoe_adj, Walk.adj_toSubgraph_iff_mem_edges] at he
        simpa using he
    calc _ ≤ ((p.edges.toFinset : Set (Sym2 (Fin n)))).ncard :=
          Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      _ = p.edges.toFinset.card := Set.ncard_coe_finset _
      _ ≤ p.edges.length := List.toFinset_card_le _
      _ = n := by rw [Walk.length_edges, hlen]
  · have hedges : ∀ e, e ∈ p.edges → e ∈ p.toSubgraph.spanningCoe.edgeSet := by
      intro e he
      induction e using Sym2.ind with
      | h a b =>
        rw [mem_edgeSet, Subgraph.spanningCoe_adj, Walk.adj_toSubgraph_iff_mem_edges]
        exact he
    have htr := (hp.isCycle.isTrail).transfer hedges
    intro x y
    exact_mod_cast htr.isEdgeReachable_two (by rw [Walk.support_transfer]; exact hp.mem_support x)
      (by rw [Walk.support_transfer]; exact hp.mem_support y)

/-- On connectivity `K = 2` and budget `B = n`, the problem asks for a Hamiltonian cycle. -/
private theorem minimumKEdgeConnectedSubgraph_iff (n : ℕ) (E : List (ℕ × ℕ)) :
    (WellFormed ((n, E, 2, n) : MinimumKConnectedSubgraphInstance) ∧
        MinimumKEdgeConnectedSubgraphFeasible (n, E, 2, n)) ↔
      (HamiltonianCycleUndirected.WellFormed
          ((n, E) : HamiltonianCycleUndirected.HamiltonianCycleUndirectedInstance) ∧
        HamiltonianCycleUndirected.HamiltonianCycleUndirectedFeasible (n, E)) := by
  constructor
  · rintro ⟨⟨hw, -, h2, -, -⟩, H, hHG, hcard, hc⟩
    obtain ⟨h3, hh⟩ := isHamiltonian_of_isEdgeConnected hHG h2 hcard hc
    exact ⟨⟨by change 0 < n; omega, hw⟩, h3, hh⟩
  · rintro ⟨⟨-, hw⟩, h3, hh⟩
    obtain ⟨hE, H, hHG, hcard, hc⟩ := exists_isEdgeConnected_of_isHamiltonian h3 hh
    have hlen := ncard_edgeSet_edgeGraph_le n E
    refine ⟨⟨hw, by change 0 < 2; omega, by change 2 ≤ n; omega, by change 0 < n; omega, ?_⟩,
      H, hHG, hcard, hc⟩
    change n ≤ E.length
    exact hE.trans hlen

/-- A constant map on bit strings is polynomial-time. -/
private theorem polyConst (y : List Bool) :
    ComplexityTheory.IsPolyTime (fun _ : List Bool => y) := by
  let step (_ : Unit) (_ : Bool) : Unit × List Bool := ((), [])
  have he : scan step (fun _ => y) () = fun _ => y := by
    funext x
    induction x with
    | nil => rfl
    | cons b x ih => simpa [scan, step] using ih
  rw [← he]
  exact polyScan _ _ _

/-- Send the encoding of a pair `(n, E)` to the encoding of the quadruple `(n, E, 2, n)`. -/
private def addBounds (y : List Bool) : List Bool :=
  delimit (field true false y) ++ delimit (field false true y) ++
    (delimit (bitEncode (2 : ℕ)) ++ field true false y)

private theorem isPolyTime_addBounds : ComplexityTheory.IsPolyTime addBounds :=
  polyAppend (polyAppend ((polyField true false).comp polyDelimit)
    ((polyField false true).comp polyDelimit))
    (polyAppend (polyConst _) (polyField true false))

private theorem addBounds_bitEncode (n : ℕ) (E : List (ℕ × ℕ)) :
    addBounds (bitEncode
        ((n, E) : HamiltonianCycleUndirected.HamiltonianCycleUndirectedInstance)) =
      bitEncode ((n, E, 2, n) : MinimumKConnectedSubgraphInstance) := by
  change addBounds (delimit (bitEncode n) ++ bitEncode E) =
    delimit (bitEncode n) ++ (delimit (bitEncode E) ++ (delimit (bitEncode (2 : ℕ)) ++
      bitEncode n))
  simp [addBounds, field_delimit]

private theorem dec_addBounds (n : ℕ) (E : List (ℕ × ℕ)) :
    minimumKEdgeConnectedSubgraphDec (addBounds (bitEncode
        ((n, E) : HamiltonianCycleUndirected.HamiltonianCycleUndirectedInstance))) =
      HamiltonianCycleUndirected.hamiltonianCycleUndirectedDec (bitEncode
        ((n, E) : HamiltonianCycleUndirected.HamiltonianCycleUndirectedInstance)) := by
  rw [addBounds_bitEncode]
  simp only [minimumKEdgeConnectedSubgraphDec,
    HamiltonianCycleUndirected.hamiltonianCycleUndirectedDec, bitDecode_bitEncode]
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq]
  exact minimumKEdgeConnectedSubgraph_iff n E

end Helpers

/-- **SAT reduces to MINIMUM K-EDGE-CONNECTED SUBGRAPH.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT31]; Khuller and Vishkin
(1994). -/
public theorem satDec_polyManyOneRed_minimumKEdgeConnectedSubgraph :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec minimumKEdgeConnectedSubgraphDec
    := by
  refine ⟨addBounds ∘ HamiltonianCycleUndirected.hcRed,
    ComplexityTheory.IsPolyTime.comp HamiltonianCycleUndirected.isPolyTime_hcRed
      isPolyTime_addBounds, fun x => ?_⟩
  rw [Function.comp_apply, HamiltonianCycleUndirected.satDec_eq_hcRed]
  obtain ⟨⟨n, E⟩, h⟩ := HamiltonianCycleUndirected.hcRed_encodes x
  rw [h, dec_addBounds]

end MetaMathlibExt.Complexity.NPComplete.MinimumKEdgeConnectedSubgraph
