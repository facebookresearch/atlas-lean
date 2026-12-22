/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.QuadraticAssignmentDefs

import CSLibExt.Complexity.NPComplete.HamiltonianCycleUndirectedDefs
import CSLibExt.Complexity.NPComplete.TspDefs
import CSLibExt.Computability.Complexity.Karp.HamPathCorrect
import CSLibExt.Computability.Complexity.Karp.HamPathComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryNat
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import MathlibExt.Combinatorics.SimpleGraph.HamiltonianCycle
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# SAT reduces to QUADRATIC ASSIGNMENT

This module proves `satDec_polyManyOneRed_quadraticAssignment`: SAT has a polynomial-time
many-one reduction to the quadratic assignment problem.

The reduction starts from Karp's SAT to directed Hamiltonian path construction and splits every
vertex. Each vertex `v` of the directed graph on `0, …, n - 1` becomes the path
`3 v, 3 v + 1, 3 v + 2`, each arc `(u, v)` becomes the edge `(3 u + 2, 3 v)`, and an extra triple
for the vertex `n` joins the target `t` back to the source `s`. Every Hamiltonian circuit of the
split graph runs through each triple in order, so the split graph has a Hamiltonian circuit exactly
when the directed graph has a Hamiltonian path from `s` to `t`.

On the `N = 3 (n + 1)` vertices of the split graph, the flow matrix is the adjacency matrix of the
directed cycle `0 → 1 → ⋯ → N - 1 → 0`, the distance matrix has `1` on the edges of the split graph,
`2` between other distinct vertices and `0` on the diagonal, and the bound is `N`. The cost of a
permutation is then the length of the tour that visits the vertices in the order the permutation
lists them. It has `N` terms of at least `1`, so it meets the bound exactly when every step is an
edge, that is, when the tour is a Hamiltonian circuit of the split graph.

Both matrices are written by nested loops over unary frames; each entry is a test on these frames
and on the list of arcs.

Source: M. R. Garey and D. S. Johnson, *Computers and Intractability* (1979), [ND43] QUADRATIC
ASSIGNMENT PROBLEM and [GT37] HAMILTONIAN CIRCUIT; S. Sahni and T. Gonzalez, "P-complete
approximation problems" (1976); R. M. Karp, "Reducibility among combinatorial problems" (1972).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.QuadraticAssignment

section Helpers

open Cslib.Complexity.Karp BitstringEncoding SimpleGraph

open MetaMathlibExt.Complexity.NPComplete.HamiltonianCycleUndirected
  (HamiltonianCycleUndirectedInstance HamiltonianCycleUndirectedFeasible)

local notation "DirectedArc" => Cslib.Complexity.Path.arc

/-! ### The split graph -/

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
    (es : List (ℕ × ℕ)) : HamiltonianCycleUndirected.WellFormed (splitInstance n s t es) := by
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
    (hs : s < n) (h : (HamiltonianCycleUndirected.Graph (splitInstance n s t es)).IsHamiltonian) :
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

private theorem reduceHam_good (x : List Bool) : ∃ s t n es,
    reduceHam x = Cslib.Complexity.Path.encodeP s t n es ∧ s < n ∧ t < n := by
  unfold reduceHam
  split
  · rename_i φ _
    refine ⟨_, _, _, _, rfl, ?_, by omega⟩
    have := hpT_mono (m := φ.length) (Nat.zero_le (hamVars φ).length)
    omega
  · exact ⟨0, 0, 2, [], rfl, by decide, by decide⟩

/-! ### Weights one and two -/

/-- Weight `0` on the diagonal, `1` on an edge of `E` and `2` between other vertices. -/
private def wt (E : List (ℕ × ℕ)) (a b : ℕ) : ℕ :=
  if a = b then 0 else if (a, b) ∈ E ∨ (b, a) ∈ E then 1 else 2

/-- The `N × N` weight matrix of `wt E`. -/
private def mat (N : ℕ) (E : List (ℕ × ℕ)) : List (List ℕ) :=
  (List.range N).map fun a => (List.range N).map fun b => wt E a b

/-- The TSP instance of a graph: weights one and two, and bound the number of vertices. -/
private def tspOf (i : HamiltonianCycleUndirectedInstance) : Tsp.TspInstance :=
  (i.1, mat i.1 i.2, i.1)

private theorem mat_getD {N : ℕ} {E : List (ℕ × ℕ)} {a b : ℕ} (ha : a < N) (hb : b < N) :
    ((mat N E).getD a []).getD b 0 = wt E a b := by
  simp [mat, ha, hb]

private theorem one_le_wt {E : List (ℕ × ℕ)} {a b : ℕ} (h : a ≠ b) : 1 ≤ wt E a b := by
  unfold wt
  split_ifs <;> omega

private theorem wt_one {E : List (ℕ × ℕ)} {a b : ℕ} (hab : a ≠ b)
    (h : (a, b) ∈ E ∨ (b, a) ∈ E) : wt E a b = 1 := by
  simp [wt, hab, h]

private theorem wt_two {E : List (ℕ × ℕ)} {a b : ℕ} (hab : a ≠ b)
    (h : ¬((a, b) ∈ E ∨ (b, a) ∈ E)) : wt E a b = 2 := by
  simp only [not_or] at h
  simp [wt, hab, h]

private theorem le_sum_range (g : ℕ → ℕ) :
    ∀ N, (∀ j < N, 1 ≤ g j) → N ≤ ((List.range N).map g).sum
  | 0, _ => Nat.zero_le _
  | N + 1, h => by
    rw [List.range_succ, List.map_append, List.sum_append]
    have h₁ := le_sum_range g N (fun j hj => h j (by omega))
    have h₂ := h N (by omega)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega

private theorem eq_one_of_sum_le (g : ℕ → ℕ) : ∀ N, (∀ j < N, 1 ≤ g j) →
    ((List.range N).map g).sum ≤ N → ∀ j < N, g j = 1
  | 0, _, _, j, hj => absurd hj (Nat.not_lt_zero _)
  | N + 1, h, hs, j, hj => by
    rw [List.range_succ, List.map_append, List.sum_append] at hs
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hs
    have h₁ := le_sum_range g N (fun j hj => h j (by omega))
    have h₂ := h N (by omega)
    rcases Nat.lt_or_ge j N with hj' | hj'
    · exact eq_one_of_sum_le g N (fun j hj => h j (by omega)) (by omega) j hj'
    · obtain rfl : j = N := by omega
      omega

private theorem sum_range_one (g : ℕ → ℕ) :
    ∀ N, (∀ j < N, g j = 1) → ((List.range N).map g).sum = N
  | 0, _ => rfl
  | N + 1, h => by
    rw [List.range_succ, List.map_append, List.sum_append,
      sum_range_one g N (fun j hj => h j (by omega))]
    simp [h N (by omega)]

private theorem tour_lt {N : ℕ} {tour : List ℕ} (hlen : tour.length = N)
    (hcov : ∀ v < N, v ∈ tour) : ∀ a ∈ tour, a < N := by
  have hsub : (List.range N).Subperm tour :=
    List.nodup_range.subperm fun v hv => hcov v (List.mem_range.mp hv)
  have hperm := hsub.perm_of_length_le (by simp [hlen])
  intro a ha
  exact List.mem_range.mp (hperm.mem_iff.mpr ha)

private theorem tourLength_eq {N : ℕ} {E : List (ℕ × ℕ)} {tour : List ℕ}
    (hlen : tour.length = N) (hlt : ∀ a ∈ tour, a < N) :
    Tsp.TourLength (mat N E) tour = ((List.range N).map fun j =>
      wt E (tour.getD j 0) (tour.getD ((j + 1) % N) 0)).sum := by
  unfold Tsp.TourLength
  rw [hlen]
  congr 1
  apply List.map_congr_left
  intro j hj
  rw [List.mem_range] at hj
  have hN : 0 < N := by omega
  have h₁ : tour.getD j 0 < N := by
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact hlt _ (List.getElem_mem _)
  have h₂ : tour.getD ((j + 1) % N) 0 < N := by
    rw [List.getD_eq_getElem _ _ (by rw [hlen]; exact Nat.mod_lt _ hN)]
    exact hlt _ (List.getElem_mem _)
  exact mat_getD h₁ h₂

private theorem step_ne {N j : ℕ} (hN : 2 ≤ N) (hj : j < N) : (j + 1) % N ≠ j := by
  rcases Nat.lt_or_ge (j + 1) N with h | h
  · rw [Nat.mod_eq_of_lt h]
    omega
  · rw [show j + 1 = N by omega, Nat.mod_self]
    omega

private theorem graph_adj {N : ℕ} {E : List (ℕ × ℕ)} {a b : Fin N} :
    (HamiltonianCycleUndirected.Graph (N, E)).Adj a b ↔
      a ≠ b ∧ ((a.val, b.val) ∈ E ∨ (b.val, a.val) ∈ E) := by
  simp [HamiltonianCycleUndirected.Graph, edgeGraph, SimpleGraph.fromRel_adj]

/-- A tour meeting the bound `N` is a Hamiltonian circuit, and conversely. -/
private theorem tsp_iff (i : HamiltonianCycleUndirectedInstance) (h3 : 3 ≤ i.1) :
    Tsp.TspFeasible (tspOf i) ↔ HamiltonianCycleUndirectedFeasible i := by
  obtain ⟨N, E⟩ := i
  change 3 ≤ N at h3
  have hN : 0 < N := by omega
  let vx (a : ℕ) : Fin N := ⟨a % N, Nat.mod_lt _ hN⟩
  constructor
  · rintro ⟨tour, hnd, hlen, hcov, hle⟩
    change tour.length = N at hlen
    change ∀ v < N, v ∈ tour at hcov
    change Tsp.TourLength (mat N E) tour ≤ N at hle
    have hlt := tour_lt hlen hcov
    rw [tourLength_eq hlen hlt] at hle
    let f (j : ℕ) : ℕ := tour.getD j 0
    have hf (j : ℕ) (hj : j < N) : f j = tour[j]'(by omega) :=
      List.getD_eq_getElem _ _ (by omega)
    have hflt (j : ℕ) (hj : j < N) : f j < N := by
      rw [hf j hj]
      exact hlt _ (List.getElem_mem _)
    have hdist (j : ℕ) (hj : j < N) : f j ≠ f ((j + 1) % N) := by
      have hj' : (j + 1) % N < N := Nat.mod_lt _ hN
      rw [hf j hj, hf _ hj', Ne, hnd.getElem_inj_iff]
      exact (step_ne (by omega) hj).symm
    have hone := eq_one_of_sum_le _ N (fun j hj => one_le_wt (hdist j hj)) hle
    have hadj (j : ℕ) (hj : j < N) :
        (HamiltonianCycleUndirected.Graph (N, E)).Adj (vx (f j)) (vx (f ((j + 1) % N))) := by
      have h1 := hone j hj
      have hj' : (j + 1) % N < N := Nat.mod_lt _ hN
      rw [graph_adj]
      simp only [vx, Nat.mod_eq_of_lt (hflt j hj), Nat.mod_eq_of_lt (hflt _ hj'), ne_eq,
        Fin.mk.injEq]
      refine ⟨hdist j hj, ?_⟩
      by_contra hc
      have : wt E (f j) (f ((j + 1) % N)) = 2 := by
        simp [wt, hdist j hj, hc]
      change wt E (f j) (f ((j + 1) % N)) = 1 at h1
      omega
    obtain ⟨l, hl⟩ : ∃ l : List (Fin N), l = (List.range (N + 1)).map fun i => vx (f (i % N)) :=
      ⟨_, rfl⟩
    have htail : l.tail = (List.range N).map fun i => vx (f ((i + 1) % N)) := by
      rw [hl, List.range_succ_eq_map, List.map_cons, List.tail_cons, List.map_map]
      rfl
    have hmem : ∀ v : Fin N, v ∈ l.tail := by
      intro v
      obtain ⟨k, hk, hkv⟩ := List.getElem_of_mem (hcov v.val v.isLt)
      have hkN : k < N := hlen ▸ hk
      rw [htail, List.mem_map]
      refine ⟨(k + N - 1) % N, List.mem_range.mpr (Nat.mod_lt _ hN), ?_⟩
      have hk' : ((k + N - 1) % N + 1) % N = k := by
        rcases Nat.eq_zero_or_pos k with rfl | hpos
        · rw [show 0 + N - 1 = N - 1 by omega, Nat.mod_eq_of_lt (by omega : N - 1 < N),
            show N - 1 + 1 = N by omega, Nat.mod_self]
        · rw [show k + N - 1 = (k - 1) + N by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega : k - 1 < N), show k - 1 + 1 = k by omega,
            Nat.mod_eq_of_lt hkN]
      rw [hk']
      apply Fin.ext
      simp only [vx]
      rw [hf k hkN, hkv, Nat.mod_eq_of_lt v.isLt]
    have hnodup : l.tail.Nodup := by
      have hlen' : l.tail.length = N := by
        rw [htail]
        simp
      have huniv : l.tail.toFinset = Finset.univ :=
        Finset.eq_univ_of_forall fun v => List.mem_toFinset.mpr (hmem v)
      have hd : l.tail.dedup.length = l.tail.length := by
        rw [← List.card_toFinset, huniv, Finset.card_univ, Fintype.card_fin, hlen']
      rw [← (List.dedup_sublist _).eq_of_length hd]
      exact List.nodup_dedup _
    refine ⟨h3, IsHamiltonian.of_cyclic_list _ l (by simp [hl]) ?_ ?_ hnodup hmem
      (by simpa [hl] using h3)⟩
    · simp [hl, List.head_map, List.getLast_map, Nat.mod_self]
    · rw [hl, List.isChain_map, List.isChain_range_succ]
      intro m hm
      have := hadj m hm
      rwa [Nat.mod_eq_of_lt hm]
  · rintro ⟨-, hG⟩
    obtain ⟨a, p, hp⟩ := hG (by rw [Fintype.card_fin]; omega)
    have hplen : p.length = N := by simpa using hp.length_eq
    have hlen : p.support.tail.length = N := by
      rw [List.length_tail, SimpleGraph.Walk.length_support]
      omega
    have hnd : p.support.tail.Nodup := hp.isCycle.support_nodup
    have hget : ∀ i (h : i < p.support.tail.length), p.support.tail[i] = p.getVert (i + 1) := by
      intro i h
      rw [List.getElem_tail, SimpleGraph.Walk.support_getElem_eq_getVert]
    have hmem : ∀ v, v ∈ p.support.tail := by
      intro v
      by_cases hv : v = a
      · rw [hv]
        have h := hget (p.support.tail.length - 1) (by omega)
        rw [show p.support.tail.length - 1 + 1 = p.length by omega,
          SimpleGraph.Walk.getVert_length] at h
        have hm : p.support.tail[p.support.tail.length - 1] ∈ p.support.tail := List.getElem_mem _
        rwa [h] at hm
      · have h := hp.mem_support v
        rw [← SimpleGraph.Walk.cons_support_tail hp.isCycle.not_nil, List.mem_cons,
          SimpleGraph.Walk.support_tail_of_not_nil _ hp.isCycle.not_nil] at h
        exact h.resolve_left hv
    have hlen' : (p.support.tail.map Fin.val).length = N := by simpa using hlen
    refine ⟨p.support.tail.map Fin.val, hnd.map Fin.val_injective, hlen', ?_, ?_⟩
    · intro v hv
      exact List.mem_map.mpr ⟨⟨v, hv⟩, hmem _, rfl⟩
    · change Tsp.TourLength (mat N E) (p.support.tail.map Fin.val) ≤ N
      have hlt : ∀ x ∈ p.support.tail.map Fin.val, x < N := by
        intro x hx
        obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
        exact y.isLt
      rw [tourLength_eq hlen' hlt, sum_range_one _ N]
      intro j hj
      have hj' : (j + 1) % N < N := Nat.mod_lt _ hN
      rw [List.getD_eq_getElem _ _ (by rw [hlen']; exact hj),
        List.getD_eq_getElem _ _ (by rw [hlen']; exact hj'), List.getElem_map, List.getElem_map]
      have hadj : (HamiltonianCycleUndirected.Graph (N, E)).Adj
          (p.support.tail[j]'(by omega)) (p.support.tail[(j + 1) % N]'(by omega)) := by
        rw [hget, hget]
        rcases Nat.lt_or_ge (j + 1) N with h | h
        · rw [Nat.mod_eq_of_lt h]
          exact p.adj_getVert_succ (by omega)
        · rw [show j + 1 = p.length by omega, SimpleGraph.Walk.getVert_length, hplen,
            Nat.mod_self]
          simpa using p.adj_getVert_succ (i := 0) (by omega)
      rw [graph_adj] at hadj
      have hne : (p.support.tail[j]'(by omega)).val ≠
          (p.support.tail[(j + 1) % N]'(by omega)).val := fun h => hadj.1 (Fin.ext h)
      exact wt_one hne hadj.2

/-! ### The cycle flow -/

/-- Flow `1` from `a` to its successor `(a + 1) % N` on the cycle of length `N`, and `0`
otherwise. -/
private def cyc (N a b : ℕ) : ℕ := if b = (a + 1) % N then 1 else 0

/-- The `N × N` flow matrix of `cyc N`. -/
private def cycM (N : ℕ) : List (List ℕ) :=
  (List.range N).map fun a => (List.range N).map fun b => cyc N a b

/-- The quadratic assignment instance of a graph: the cycle flow, distances one and two, and bound
the number of vertices. -/
private def qapOf (i : HamiltonianCycleUndirectedInstance) : QuadraticAssignmentInstance :=
  (i.1, cycM i.1, mat i.1 i.2, i.1)

private theorem cycM_getD {N a b : ℕ} (ha : a < N) (hb : b < N) :
    ((cycM N).getD a []).getD b 0 = cyc N a b := by
  simp [cycM, ha, hb]

private theorem qapOf_wellFormed (i : HamiltonianCycleUndirectedInstance) :
    WellFormed (qapOf i) := by
  refine ⟨by simp [qapOf, cycM], ?_, by simp [qapOf, mat], ?_⟩
  · intro row hrow
    simp only [qapOf, cycM, List.mem_map, List.mem_range] at hrow
    obtain ⟨a, -, rfl⟩ := hrow
    simp [qapOf]
  · intro row hrow
    simp only [qapOf, mat, List.mem_map, List.mem_range] at hrow
    obtain ⟨a, -, rfl⟩ := hrow
    simp [qapOf]

private theorem finset_sum_range (g : ℕ → ℕ) :
    ∀ N, (Finset.range N).sum g = ((List.range N).map g).sum
  | 0 => rfl
  | N + 1 => by
    rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.sum_append,
      finset_sum_range g N]
    simp

/-- With the cycle flow, the cost of an assignment is the length of the tour it lists. -/
private theorem cost_eq {N : ℕ} {D : List (List ℕ)} {p : List ℕ} (hlen : p.length = N) :
    (Finset.range N).sum (fun a => (Finset.range N).sum (fun b =>
      ((cycM N).getD a []).getD b 0 * (D.getD (p.getD a 0) []).getD (p.getD b 0) 0)) =
      Tsp.TourLength D p := by
  unfold Tsp.TourLength
  rw [hlen, ← finset_sum_range]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Finset.mem_range] at ha
  have hN : 0 < N := by omega
  rw [Finset.sum_eq_single_of_mem ((a + 1) % N) (Finset.mem_range.mpr (Nat.mod_lt _ hN))]
  · rw [cycM_getD ha (Nat.mod_lt _ hN)]
    simp [cyc]
  · intro b hb hne
    rw [cycM_getD ha (Finset.mem_range.mp hb)]
    simp [cyc, hne]

/-- An assignment within the bound is a tour within the bound, and conversely. -/
private theorem qap_iff_tsp (i : HamiltonianCycleUndirectedInstance) :
    QuadraticAssignmentFeasible (qapOf i) ↔ Tsp.TspFeasible (tspOf i) := by
  obtain ⟨N, E⟩ := i
  constructor
  · rintro ⟨p, hp, hc⟩
    change p.Perm (List.range N) at hp
    have hlen : p.length = N := by simpa using hp.length_eq
    refine ⟨p, hp.nodup_iff.mpr List.nodup_range, hlen,
      fun v hv => hp.mem_iff.mpr (List.mem_range.mpr hv), ?_⟩
    change Tsp.TourLength (mat N E) p ≤ N
    rw [← cost_eq hlen]
    exact hc
  · rintro ⟨p, hnd, hlen, hcov, hle⟩
    change p.length = N at hlen
    change ∀ v < N, v ∈ p at hcov
    change Tsp.TourLength (mat N E) p ≤ N at hle
    refine ⟨p, (List.perm_ext_iff_of_nodup hnd List.nodup_range).mpr fun v =>
      ⟨fun h => List.mem_range.mpr (tour_lt hlen hcov v h),
        fun h => hcov v (List.mem_range.mp h)⟩, ?_⟩
    exact (cost_eq (D := mat N E) hlen).trans_le hle

open Classical in
private theorem qapDec_qapOf (i : HamiltonianCycleUndirectedInstance) :
    quadraticAssignmentDec (bitEncode (qapOf i)) =
      decide (WellFormed (qapOf i) ∧ QuadraticAssignmentFeasible (qapOf i)) := by
  simp only [quadraticAssignmentDec, bitDecode_bitEncode]

private theorem split_qap_iff {n s t : ℕ} {es : List (ℕ × ℕ)} (hs : s < n) (ht : t < n) :
    (WellFormed (qapOf (splitInstance n s t es)) ∧
        QuadraticAssignmentFeasible (qapOf (splitInstance n s t es))) ↔
      ∃ p, IsHamPath n es s t p := by
  have h3 : 3 ≤ (splitInstance n s t es).1 := by
    simp only [splitInstance]
    omega
  rw [qap_iff_tsp, tsp_iff _ h3]
  exact ⟨fun h => isHamPath_of_splitInstance_feasible hs ht h.2,
    fun ⟨_, hp⟩ => ⟨qapOf_wellFormed _, splitInstance_feasible_of_isHamPath hp⟩⟩
/-! ### Writing the instance in polynomial time -/

open ComplexityTheory Computability Turing Function TM2Program
open Cslib.Complexity Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polySize polyLengthLe)

private abbrev Bits := List Bool

private theorem polyId : IsPolyTime (fun x : Bits => x) :=
  ⟨Turing.idComputableInPolyTime bitEncode⟩

private theorem polyIter {f : Bits → Bits} (hf : IsPolyTime f) (c : ℕ)
    (h : ∀ x, (f x).length ≤ x.length + c) :
    IsPolyTime (fun x => f^[(bitEncode x).length + 1] x) :=
  IsPolyTime.iterate hf (3 * c) fun x => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := h x
    omega

-- Delete one bit of the reserve for each bit emitted.
private def trim (s : Bits) : Bits :=
  if (firstFrame s).isEmpty then s
  else delimit (firstFrame s).tail ++ (afterFrame s).tail

private theorem trim_run (a b : Bits) (k : ℕ) (hk : a.length ≤ k) :
    afterFrame (trim^[k] (delimit a ++ b)) = b.drop a.length := by
  induction a generalizing b k with
  | nil =>
    rw [iterate_fixed (show trim (delimit [] ++ b) = delimit [] ++ b by simp [trim])]
    simp
  | cons x a ih =>
    cases k with
    | zero => simp at hk
    | succ k =>
      rw [iterate_succ_apply, show trim (delimit (x :: a) ++ b) = delimit a ++ b.tail by
        simp [trim], ih _ _ (by simpa using hk)]
      simp

private theorem polyDrop {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime (fun x => (b x).drop (a x).length) := by
  have ht : IsPolyTime trim := polyIte (polyFirstFrame.comp polyIsEmpty) polyId
    (polyPack (polyFirstFrame.comp polyTail) (polyAfterFrame.comp polyTail))
  have hi := polyIter ht 1 fun s => by
    have := length_frames s
    unfold trim
    split
    · omega
    simp only [List.length_append, length_delimit, List.length_tail]
    omega
  convert ((polyPack ha hb).comp hi).comp polyAfterFrame using 2 with x
  exact (trim_run _ _ _ (by
    rw [length_bitEncode_bits, List.length_append, length_delimit]
    omega)).symm

private def unary (i : ℕ) : Bits := List.replicate i false

private def collect (f : Bits → Bits) (n : ℕ) (x : Bits) : Bits :=
  (List.range n).flatMap fun i => f (delimit (unary i) ++ x)

-- The state stores a unary countdown, the unchanged context, a reserve and the output.
private def state (c x p a : Bits) : Bits := delimit c ++ (delimit x ++ (delimit p ++ a))

private def step (f : Bits → Bits) (s : Bits) : Bits :=
  let c := firstFrame s
  let x := firstFrame (afterFrame s)
  let p := firstFrame (afterFrame (afterFrame s))
  let a := afterFrame (afterFrame (afterFrame s))
  let y := f (delimit c.tail ++ x)
  if c.isEmpty then s else
    if decide (y.length ≤ p.length) then state c.tail x (p.drop y.length) (y ++ a) else s

private theorem polyStep {f : Bits → Bits} (hf : IsPolyTime f) : IsPolyTime (step f) := by
  have hc := polyFirstFrame.comp polyTail
  have hx := polyAfterFrame.comp polyFirstFrame
  have hp := (polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame
  have ha := (polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame
  have hy := (polyPack hc hx).comp hf
  exact polyIte (polyFirstFrame.comp polyIsEmpty) polyId
    (polyIte ((polyPair hp hy).comp polyLengthLe)
      (polyPack hc (polyPack hx (polyPack (polyDrop hy hp) (polyAppend hy ha)))) polyId)

private theorem length_step (f : Bits → Bits) (s : Bits) :
    (step f s).length ≤ s.length + 3 := by
  have := length_frames s
  have h₁ := length_frames (afterFrame s)
  have h₂ := length_frames (afterFrame (afterFrame s))
  simp only [step, decide_eq_true_eq]
  split
  · omega
  split
  · simp only [state, List.length_append, length_delimit, List.length_tail, List.length_drop]
    omega
  · omega

private def output (s : Bits) := afterFrame (afterFrame (afterFrame s))

private theorem step_run (f : Bits → Bits) (x : Bits) (m : ℕ) (n k : ℕ) (p a : Bits)
    (hf : ∀ i < n, (f (delimit (unary i) ++ x)).length ≤ m)
    (hp : n * m ≤ p.length) (hk : n ≤ k) :
    output ((step f)^[k] (state (unary n) x p a)) = collect f n x ++ a := by
  induction n generalizing k p a with
  | zero =>
    rw [iterate_fixed (show step f (state (unary 0) x p a) = state (unary 0) x p a by
      simp [step, state, unary])]
    simp [output, state, collect]
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      let y := f (delimit (unary n) ++ x)
      have hy : y.length ≤ m := hf n (by omega)
      rw [Nat.succ_mul] at hp
      have h : y.length ≤ p.length := by omega
      have hs : step f (state (unary (n + 1)) x p a) =
          state (unary n) x (p.drop y.length) (y ++ a) := by
        rw [show unary (n + 1) = false :: unary n from List.replicate_succ]
        simp [step, state, ← show y = f (delimit (unary n) ++ x) from rfl, h]
      rw [iterate_succ_apply, hs, ih _ _ _ (fun i hi => hf i (by omega))
        (by rw [List.length_drop]; omega) (by omega)]
      simp [collect, List.range_succ, y]

private theorem polyCollect {f : Bits → Bits} (hf : IsPolyTime f) :
    IsPolyTime (fun s => collect f (firstFrame s).length (afterFrame s)) := by
  obtain ⟨q, hq⟩ := hf.length_bound
  let r := Polynomial.X * q.comp (Polynomial.X + 1)
  have hu : IsPolyTime (fun x : Bits => unary x.length) := by
    simpa [unary] using polySize Polynomial.X
  have hinit := polyPack (polyFirstFrame.comp hu)
    (polyPack polyAfterFrame (polyPack (polySize r) (polyConst [])))
  have hi := polyIter (polyStep hf) 3 (length_step f)
  convert (hinit.comp hi).comp ((polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame)
    using 2 with s
  symm
  have hs := length_frames s
  refine (step_run f (afterFrame s) (q.eval (s.length + 1)) (firstFrame s).length
    _ (unary (r.eval s.length)) [] ?_ ?_ ?_).trans (List.append_nil _)
  · intro i hi
    apply (hq _).trans
    apply TM2Composition.eval_mono
    simp only [List.length_append, length_delimit, unary, List.length_replicate]
    omega
  · simp only [unary, List.length_replicate, r, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_one]
    exact Nat.mul_le_mul_right _ (by omega)
  · simp only [length_bitEncode_bits, List.length_append, length_delimit, unary,
      List.length_replicate, comp_apply]
    omega

private theorem polyNumber : IsPolyTime (fun x : Bits => bitEncode x.length) := by
  let c := PolynomialEncoding.UnaryNat.component false
  apply Host.isPolyTime_reduction (c := c) (cX := EmitSS.K.A) (cO := EmitSS.K.O)
    (gX := fun _ => EmitSS.U) (start := .emit .hv) (done := .done) (Equiv.refl Bool)
    _ (Polynomial.C 710 * Polynomial.X + Polynomial.C 306) rfl
  intro x
  let S := update (fun k : EmitSS.K => ([] : List (EmitSS.Γ k))) .A (x.map fun _ => EmitSS.U)
  obtain ⟨w, U, hr, ho, _⟩ := PolynomialEncoding.UnaryNat.run_raw x.length [] false S
    (by simp [S, cnt]) (by simp [S]) (by simp [S]) (by simp [S]) (by simp [S])
  exact ⟨w, U, by simpa [c, S, PolynomialEncoding.UnaryNat.component] using hr,
    by change U .O = List.map id _; simpa using ho⟩

-- Reframe the unary graph as a count followed by a list of pairs of unary words.
private def readBit : Option Bool → Bool → Option Bool × Bits
  | none, true => (none, [true, false])
  | none, false => (some false, [false])
  | some false, true => (some false, [true, true, true, false])
  | some false, false => (some true, [true, false])
  | some true, true => (some true, [true, false])
  | some true, false => (some false, [false])

private def readGraph := scan readBit (fun _ => [])

private def rawPair (e : ℕ × ℕ) : Bits := delimit (unary e.1) ++ unary e.2

private def rawEdges (es : List (ℕ × ℕ)) : Bits := ((es.map rawPair).map delimit).flatten

private theorem readSecond (v : ℕ) (r : Bits) :
    readGraph (some true) (List.replicate v true ++ false :: r) =
      delimit (unary v) ++ readGraph (some false) r := by
  induction v with
  | zero => rfl
  | succ v ih =>
    unfold readGraph unary at *
    simp [List.replicate_succ, scan, readBit, delimit, ih]

private theorem readPair (u v : ℕ) (r : Bits) :
    readGraph (some false) (List.replicate u true ++ false ::
      (List.replicate v true ++ false :: r)) =
      delimit (rawPair (u, v)) ++ readGraph (some false) r := by
  induction u with
  | zero => exact congrArg (fun l => true :: false :: l) (readSecond v r)
  | succ u ih =>
    unfold readGraph rawPair unary at *
    simp [List.replicate_succ, scan, readBit, delimit, ih]

private theorem read_encodeE (n : ℕ) (es : List (ℕ × ℕ)) :
    readGraph none (encodeE n es) = delimit (unary n) ++ rawEdges es := by
  induction n with
  | zero =>
    suffices h : readGraph (some false) (es.flatMap fun e =>
        List.replicate e.1 true ++ false :: (List.replicate e.2 true ++ [false])) =
        rawEdges es from congrArg (false :: ·) h
    induction es with
    | nil => rfl
    | cons e es ih =>
      obtain ⟨u, v⟩ := e
      simp only [List.flatMap_cons, List.append_assoc, List.cons_append, List.nil_append]
      rw [readPair, ih]
      rfl
  | succ n ih =>
    unfold encodeE readGraph unary at *
    simp [List.replicate_succ, scan, readBit, delimit, ih]

private def equalSize (x y : Bits) : Bool :=
  decide (x.length ≤ y.length) && decide (y.length ≤ x.length)

private theorem polyEqualSize {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime (fun s => equalSize (a s) (b s)) :=
  IsPolyTime.combine Bool.and ((polyPair hb ha).comp polyLengthLe)
    ((polyPair ha hb).comp polyLengthLe)

private def sameDir (c b : Bits) : Bool :=
  equalSize (firstFrame c) (firstFrame b) && equalSize (afterFrame c) (afterFrame b)

private theorem polySameDir :
    IsPolyTime (fun s => sameDir (firstFrame s) (afterFrame s)) := by
  have hu := polyFirstFrame.comp polyFirstFrame
  have hv := polyFirstFrame.comp polyAfterFrame
  have ha := polyAfterFrame.comp polyFirstFrame
  have hb := polyAfterFrame.comp polyAfterFrame
  exact IsPolyTime.combine Bool.and (polyEqualSize hu ha) (polyEqualSize hv hb)

private theorem hasArc (u v : ℕ) (es : List (ℕ × ℕ)) :
    anyF sameDir (rawPair (u, v)) (rawEdges es) = true ↔ (u, v) ∈ es := by
  simp only [anyF, rawEdges, undelimitBlocks_flatten_delimit, List.any_eq_true, List.mem_map]
  constructor
  · rintro ⟨b, ⟨⟨i, j⟩, he, rfl⟩, h⟩
    simp only [sameDir, rawPair, firstFrame_delimit, afterFrame_delimit, equalSize, unary,
      List.length_replicate, Bool.and_eq_true, decide_eq_true_eq] at h
    rwa [show u = i by omega, show v = j by omega]
  · intro h
    exact ⟨_, ⟨_, h, rfl⟩, by simp [sameDir, equalSize]⟩


private def fr : ℕ → Bits → Bits
  | 0, x => firstFrame x
  | k + 1, x => fr k (afterFrame x)

private def skipF : ℕ → Bits → Bits
  | 0, x => x
  | k + 1, x => skipF k (afterFrame x)

private theorem polyFr : ∀ k, IsPolyTime (fr k)
  | 0 => polyFirstFrame
  | k + 1 => polyAfterFrame.comp (polyFr k)

private theorem polySkipF : ∀ k, IsPolyTime (skipF k)
  | 0 => polyId
  | k + 1 => polyAfterFrame.comp (polySkipF k)

@[simp] private theorem fr_zero (a x : Bits) : fr 0 (delimit a ++ x) = a := firstFrame_delimit _ _

@[simp] private theorem fr_succ (k : ℕ) (a x : Bits) : fr (k + 1) (delimit a ++ x) = fr k x := by
  simp only [fr, afterFrame_delimit]

@[simp] private theorem skipF_succ (k : ℕ) (a x : Bits) :
    skipF (k + 1) (delimit a ++ x) = skipF k x := by
  simp only [skipF, afterFrame_delimit]

@[simp] private theorem skipF_zero (x : Bits) : skipF 0 x = x := rfl

private def loop (cnt f : Bits → Bits) (x : Bits) : Bits := collect f (cnt x).length x

private theorem polyLoop {cnt f : Bits → Bits} (hc : IsPolyTime cnt) (hf : IsPolyTime f) :
    IsPolyTime (loop cnt f) := by
  have := (polyPack hc polyId).comp (polyCollect hf)
  convert this using 1
  funext x
  simp [loop, firstFrame_delimit, afterFrame_delimit]

private theorem loop_range (cnt f : Bits → Bits) (x : Bits) :
    loop cnt f x = (List.range (cnt x).length).flatMap fun i => f (delimit (unary i) ++ x) := rfl

@[simp] private theorem fr_two (k : ℕ) (a b x : Bits) :
    fr (k + 2) (delimit a ++ (delimit b ++ x)) = fr k x := by
  simp only [fr, afterFrame_delimit]

private theorem length_unary (i : ℕ) : (unary i).length = i := List.length_replicate

private theorem eqS (a b : ℕ) : equalSize (unary a) (unary b) = decide (a = b) := by
  rw [Bool.eq_iff_iff]
  simp only [equalSize, length_unary, Bool.and_eq_true, decide_eq_true_eq]
  omega

private theorem ltS (a b : ℕ) :
    decide ((unary 1 ++ unary a).length ≤ (unary b).length) = decide (a < b) := by
  simp only [List.length_append, length_unary, decide_eq_decide]
  omega

/-! #### Reading the path instance -/

/-- Read `s` and `t` (left states), then the graph (right states), as unary frames. -/
private def readP : Bool ⊕ Option Bool → Bool → (Bool ⊕ Option Bool) × Bits
  | .inl false, true => (.inl false, [true, false])
  | .inl false, false => (.inl true, [false])
  | .inl true, true => (.inl true, [true, false])
  | .inl true, false => (.inr none, [false])
  | .inr o, b => (.inr (readBit o b).1, (readBit o b).2)

private def readPath := scan readP (fun _ => [])

private theorem readPath_inr (o : Option Bool) (l : Bits) :
    readPath (.inr o) l = readGraph o l := by
  induction l generalizing o with
  | nil => rfl
  | cons b l ih =>
    unfold readPath readGraph at *
    simp only [scan, readP, ih]

private theorem readPath_t (t : ℕ) (r : Bits) :
    readPath (.inl true) (List.replicate t true ++ false :: r) =
      delimit (unary t) ++ readPath (.inr none) r := by
  induction t with
  | zero => rfl
  | succ t ih =>
    unfold readPath unary at *
    simp [List.replicate_succ, scan, readP, delimit, ih]

private theorem readPath_s (s : ℕ) (r : Bits) :
    readPath (.inl false) (List.replicate s true ++ false :: r) =
      delimit (unary s) ++ readPath (.inl true) r := by
  induction s with
  | zero => rfl
  | succ s ih =>
    unfold readPath unary at *
    simp [List.replicate_succ, scan, readP, delimit, ih]

/-- The frames `s`, `t`, `n` and the arc list. -/
private abbrev ctx (s t n : ℕ) (es : List (ℕ × ℕ)) : Bits :=
  delimit (unary s) ++ (delimit (unary t) ++ (delimit (unary n) ++ rawEdges es))

private theorem read_encodeP (s t n : ℕ) (es : List (ℕ × ℕ)) :
    readPath (.inl false) (Cslib.Complexity.Path.encodeP s t n es) = ctx s t n es := by
  rw [Cslib.Complexity.Path.encodeP, readPath_s, readPath_t, readPath_inr, read_encodeE]

/-! #### The entries -/

private def numB (k : ℕ) : Bits := delimit (bitEncode k)

private def eqF (j k : ℕ) (r : Bits) : Bool := equalSize (fr j r) (fr k r)

private def ltF (j k : ℕ) (r : Bits) : Bool :=
  decide ((unary 1 ++ fr j r).length ≤ (fr k r).length)

private def memF (i j : ℕ) (z : Bits) : Bool :=
  anyF sameDir (delimit (fr i z) ++ fr j z) (skipF 5 z)

-- At an entry, the frames `2`, `3`, `4` hold `s`, `t`, `n`, and `skipF 5` is the arc list.
private def arcF (i j : ℕ) (z : Bits) : Bool :=
  (eqF i 3 z && eqF j 4 z) || (eqF i 4 z && eqF j 2 z) ||
    (memF i j z && ltF i 4 z && ltF j 4 z)

private def cellD (z : Bits) : Bits := if eqF 0 1 z then numB 0 else numB 2

private def cellN (z : Bits) : Bits := if eqF 0 1 z then numB 1 else numB 2

private def cellA (i j : ℕ) (z : Bits) : Bits := if arcF i j z then numB 1 else numB 2

private def row0 (y : Bits) : Bits :=
  delimit (loop (fun y => fr 3 y ++ unary 1) (fun z => cellD z ++ (cellN z ++ cellA 0 1 z)) y)

private def row1 (y : Bits) : Bits :=
  delimit (loop (fun y => fr 3 y ++ unary 1) (fun z => cellN z ++ (cellD z ++ cellN z)) y)

private def row2 (y : Bits) : Bits :=
  delimit (loop (fun y => fr 3 y ++ unary 1) (fun z => cellA 1 0 z ++ (cellN z ++ cellD z)) y)

private def rows (x : Bits) : Bits :=
  loop (fun x => fr 2 x ++ unary 1) (fun y => row0 y ++ (row1 y ++ row2 y)) x

private def nbits (x : Bits) : Bits := loop (fun x => fr 2 x ++ unary 1) (fun _ => unary 3) x

/-- The flow entry in row `a` and column `b`, held in frames `1` and `0`: `1` exactly when `b`
follows `a` on the cycle through all `nbits` vertices. -/
private def cellF (z : Bits) : Bits :=
  if equalSize (unary 1 ++ fr 1 z) (fr 0 z) ||
      ((fr 0 z).isEmpty && equalSize (unary 1 ++ fr 1 z) (nbits (skipF 2 z))) then numB 1
  else numB 0

private def frow (y : Bits) : Bits := delimit (loop (fun y => nbits (skipF 1 y)) cellF y)

private def frows (x : Bits) : Bits := loop nbits frow x

private def out (x : Bits) : Bits :=
  delimit (bitEncode (nbits x).length) ++
    (delimit (frows x) ++ (delimit (rows x) ++ bitEncode (nbits x).length))

private theorem polyEqF (j k : ℕ) : IsPolyTime (eqF j k) := polyEqualSize (polyFr j) (polyFr k)

private theorem polyLtF (j k : ℕ) : IsPolyTime (ltF j k) :=
  (polyPair (polyFr k) (polyAppend (polyConst (unary 1)) (polyFr j))).comp polyLengthLe

private theorem polyMemF (i j : ℕ) : IsPolyTime (memF i j) :=
  polyAnyF polySameDir (polyPack (polyFr i) (polyFr j)) (polySkipF 5)

private theorem polyArcF (i j : ℕ) : IsPolyTime (arcF i j) :=
  IsPolyTime.combine Bool.or
    (IsPolyTime.combine Bool.or (IsPolyTime.combine Bool.and (polyEqF i 3) (polyEqF j 4))
      (IsPolyTime.combine Bool.and (polyEqF i 4) (polyEqF j 2)))
    (IsPolyTime.combine Bool.and (IsPolyTime.combine Bool.and (polyMemF i j) (polyLtF i 4))
      (polyLtF j 4))

private theorem polyCellD : IsPolyTime cellD := polyIte (polyEqF 0 1) (polyConst _) (polyConst _)

private theorem polyCellN : IsPolyTime cellN := polyIte (polyEqF 0 1) (polyConst _) (polyConst _)

private theorem polyCellA (i j : ℕ) : IsPolyTime (cellA i j) :=
  polyIte (polyArcF i j) (polyConst _) (polyConst _)

private theorem polyCntV : IsPolyTime (fun y => fr 3 y ++ unary 1) :=
  polyAppend (polyFr 3) (polyConst _)

private theorem polyCntU : IsPolyTime (fun y => fr 2 y ++ unary 1) :=
  polyAppend (polyFr 2) (polyConst _)

private theorem polyOut : IsPolyTime out := by
  have h0 : IsPolyTime row0 :=
    (polyLoop polyCntV (polyAppend polyCellD (polyAppend polyCellN (polyCellA 0 1)))).comp
      polyDelimit
  have h1 : IsPolyTime row1 :=
    (polyLoop polyCntV (polyAppend polyCellN (polyAppend polyCellD polyCellN))).comp polyDelimit
  have h2 : IsPolyTime row2 :=
    (polyLoop polyCntV (polyAppend (polyCellA 1 0) (polyAppend polyCellN polyCellD))).comp
      polyDelimit
  have hr : IsPolyTime rows := polyLoop polyCntU (polyAppend h0 (polyAppend h1 h2))
  have hb : IsPolyTime nbits := polyLoop polyCntU (polyConst _)
  have hn : IsPolyTime (fun x => bitEncode (nbits x).length) := hb.comp polyNumber
  have hc : IsPolyTime cellF := polyIte
    (IsPolyTime.combine Bool.or
      (polyEqualSize (polyAppend (polyConst _) (polyFr 1)) (polyFr 0))
      (IsPolyTime.combine Bool.and ((polyFr 0).comp polyIsEmpty)
        (polyEqualSize (polyAppend (polyConst _) (polyFr 1)) ((polySkipF 2).comp hb))))
    (polyConst _) (polyConst _)
  have hf : IsPolyTime frows :=
    polyLoop hb ((polyLoop ((polySkipF 1).comp hb) hc).comp polyDelimit)
  exact polyPack hn (polyPack hf (polyPack hr hn))

/-! #### Correctness of the entries -/

/-- The arcs of the directed graph with the two arcs through the extra vertex `n`. -/
private def SArc (n s t : ℕ) (es : List (ℕ × ℕ)) (u v : ℕ) : Prop :=
  (u = t ∧ v = n) ∨ (u = n ∧ v = s) ∨ DirectedArc n es u v

private instance {n s t : ℕ} {es : List (ℕ × ℕ)} {u v : ℕ} : Decidable (SArc n s t es u v) := by
  unfold SArc Cslib.Complexity.Path.arc
  infer_instance

/-- The context of the entry in row triple `u` and column triple `v`. -/
private abbrev fz (v u s t n : ℕ) (es : List (ℕ × ℕ)) : Bits :=
  delimit (unary v) ++ (delimit (unary u) ++ ctx s t n es)

private theorem arcF_eq {i j a b s t n : ℕ} {es : List (ℕ × ℕ)} {z : Bits}
    (hi : fr i z = unary a) (hj : fr j z = unary b) (h2 : fr 2 z = unary s)
    (h3 : fr 3 z = unary t) (h4 : fr 4 z = unary n) (h5 : skipF 5 z = rawEdges es) :
    arcF i j z = decide (SArc n s t es a b) := by
  have hm : memF i j z = decide ((a, b) ∈ es) := by
    rw [memF, hi, hj, h5, Bool.eq_iff_iff, decide_eq_true_eq]
    exact hasArc a b es
  simp only [arcF, eqF, ltF, hi, hj, h2, h3, h4, hm, eqS, ltS]
  rw [Bool.eq_iff_iff]
  simp [SArc, Cslib.Complexity.Path.arc, or_assoc, and_assoc]

private theorem arc10 (v u s t n : ℕ) (es : List (ℕ × ℕ)) :
    arcF 1 0 (fz v u s t n es) = decide (SArc n s t es u v) :=
  arcF_eq (a := u) (b := v) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)

private theorem arc01 (v u s t n : ℕ) (es : List (ℕ × ℕ)) :
    arcF 0 1 (fz v u s t n es) = decide (SArc n s t es v u) :=
  arcF_eq (a := v) (b := u) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)

private theorem eq01 (v u s t n : ℕ) (es : List (ℕ × ℕ)) :
    eqF 0 1 (fz v u s t n es) = decide (v = u) := by
  simp [eqF, eqS]

private theorem mem_split_iff {n s t u v r r' a b : ℕ} {es : List (ℕ × ℕ)}
    (ha : a = 3 * u + r) (hb : b = 3 * v + r') (hr : r < 3) (hr' : r' < 3) (hu : u ≤ n) :
    (a, b) ∈ (splitInstance n s t es).2 ↔
      (u = v ∧ r' = r + 1) ∨ (r = 2 ∧ r' = 0 ∧ SArc n s t es u v) := by
  subst ha hb
  rw [mem_splitEdges]
  constructor
  · rintro (⟨w, -, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨u', v', h1, h2, hc⟩)
    · left
      omega
    · left
      omega
    · obtain rfl : u' = u := by omega
      obtain rfl : v' = v := by omega
      exact Or.inr ⟨by omega, by omega, hc⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2, hc⟩)
    · exact Or.inl ⟨u, hu, by omega⟩
    · exact Or.inr ⟨u, v, by omega, by omega, hc⟩

/-- Membership of the edge between `3 u + r` and `3 v + r'` in either direction. -/
private theorem adj_split {n s t u v r r' a b : ℕ} {es : List (ℕ × ℕ)}
    (ha : a = 3 * u + r) (hb : b = 3 * v + r') (hr : r < 3) (hr' : r' < 3) (hu : u ≤ n)
    (hv : v ≤ n) :
    ((a, b) ∈ (splitInstance n s t es).2 ∨ (b, a) ∈ (splitInstance n s t es).2) ↔
      ((u = v ∧ r' = r + 1) ∨ (r = 2 ∧ r' = 0 ∧ SArc n s t es u v)) ∨
        ((v = u ∧ r = r' + 1) ∨ (r' = 2 ∧ r = 0 ∧ SArc n s t es v u)) := by
  rw [mem_split_iff ha hb hr hr' hu, mem_split_iff hb ha hr' hr hv]

private theorem cD {n s t u v r a b : ℕ} {es : List (ℕ × ℕ)} (ha : a = 3 * u + r)
    (hb : b = 3 * v + r) (hr : r < 3) (hu : u ≤ n) (hv : v ≤ n) :
    cellD (fz v u s t n es) = numB (wt (splitInstance n s t es).2 a b) := by
  by_cases h : u = v
  · subst h
    simp [cellD, eq01, wt, ha, hb]
  · rw [wt_two (by omega) (by
      rw [adj_split ha hb hr hr hu hv]
      rintro ((⟨h1, h2⟩ | ⟨h1, h2, -⟩) | (⟨h1, h2⟩ | ⟨h1, h2, -⟩)) <;> omega)]
    simp [cellD, eq01, Ne.symm h]

private theorem cN {n s t u v r r' a b : ℕ} {es : List (ℕ × ℕ)} (ha : a = 3 * u + r)
    (hb : b = 3 * v + r') (hr : r < 3) (hr' : r' < 3) (hrr : r' = r + 1 ∨ r = r' + 1)
    (hu : u ≤ n) (hv : v ≤ n) :
    cellN (fz v u s t n es) = numB (wt (splitInstance n s t es).2 a b) := by
  by_cases h : u = v
  · rw [wt_one (by omega) (by
      rw [adj_split ha hb hr hr' hu hv]
      rcases hrr with h' | h'
      · exact Or.inl (Or.inl ⟨h, h'⟩)
      · exact Or.inr (Or.inl ⟨h.symm, h'⟩))]
    simp [cellN, eq01, h]
  · rw [wt_two (by omega) (by
      rw [adj_split ha hb hr hr' hu hv]
      rintro ((⟨h1, h2⟩ | ⟨h1, h2, -⟩) | (⟨h1, h2⟩ | ⟨h1, h2, -⟩)) <;> omega)]
    simp [cellN, eq01, Ne.symm h]

private theorem cA10 {n s t u v a b : ℕ} {es : List (ℕ × ℕ)} (ha : a = 3 * u + 2)
    (hb : b = 3 * v + 0) (hu : u ≤ n) (hv : v ≤ n) :
    cellA 1 0 (fz v u s t n es) = numB (wt (splitInstance n s t es).2 a b) := by
  by_cases hA : SArc n s t es u v
  · rw [wt_one (by omega) (by
      rw [adj_split ha hb (by omega) (by omega) hu hv]
      exact Or.inl (Or.inr ⟨rfl, rfl, hA⟩))]
    simp [cellA, arc10, hA]
  · rw [wt_two (by omega) (by
      rw [adj_split ha hb (by omega) (by omega) hu hv]
      rintro ((⟨h1, h2⟩ | ⟨h1, h2, h3⟩) | (⟨h1, h2⟩ | ⟨h1, h2, h3⟩))
      · omega
      · exact hA h3
      · omega
      · omega)]
    simp [cellA, arc10, hA]

private theorem cA01 {n s t u v a b : ℕ} {es : List (ℕ × ℕ)} (ha : a = 3 * u + 0)
    (hb : b = 3 * v + 2) (hu : u ≤ n) (hv : v ≤ n) :
    cellA 0 1 (fz v u s t n es) = numB (wt (splitInstance n s t es).2 a b) := by
  by_cases hA : SArc n s t es v u
  · rw [wt_one (by omega) (by
      rw [adj_split ha hb (by omega) (by omega) hu hv]
      exact Or.inr (Or.inr ⟨rfl, rfl, hA⟩))]
    simp [cellA, arc01, hA]
  · rw [wt_two (by omega) (by
      rw [adj_split ha hb (by omega) (by omega) hu hv]
      rintro ((⟨h1, h2⟩ | ⟨h1, h2, h3⟩) | (⟨h1, h2⟩ | ⟨h1, h2, h3⟩))
      · omega
      · omega
      · omega
      · exact hA h3)]
    simp [cellA, arc01, hA]

private theorem cells0 {n s t u v : ℕ} {es : List (ℕ × ℕ)} (hu : u ≤ n) (hv : v ≤ n) :
    cellD (fz v u s t n es) ++ (cellN (fz v u s t n es) ++ cellA 0 1 (fz v u s t n es)) =
      numB (wt (splitInstance n s t es).2 (3 * u) (3 * v)) ++
        (numB (wt (splitInstance n s t es).2 (3 * u) (3 * v + 1)) ++
          numB (wt (splitInstance n s t es).2 (3 * u) (3 * v + 2))) := by
  exact congrArg₂ (· ++ ·) (cD (a := 3 * u) (b := 3 * v) (r := 0) rfl rfl (by omega) hu hv)
    (congrArg₂ (· ++ ·) (cN (r := 0) (r' := 1) rfl rfl (by omega) (by omega) (by omega) hu hv)
      (cA01 rfl rfl hu hv))

private theorem cells1 {n s t u v : ℕ} {es : List (ℕ × ℕ)} (hu : u ≤ n) (hv : v ≤ n) :
    cellN (fz v u s t n es) ++ (cellD (fz v u s t n es) ++ cellN (fz v u s t n es)) =
      numB (wt (splitInstance n s t es).2 (3 * u + 1) (3 * v)) ++
        (numB (wt (splitInstance n s t es).2 (3 * u + 1) (3 * v + 1)) ++
          numB (wt (splitInstance n s t es).2 (3 * u + 1) (3 * v + 2))) := by
  exact congrArg₂ (· ++ ·)
    (cN (b := 3 * v) (r := 1) (r' := 0) rfl rfl (by omega) (by omega) (by omega) hu hv)
    (congrArg₂ (· ++ ·) (cD (r := 1) rfl rfl (by omega) hu hv)
      (cN (r := 1) (r' := 2) rfl rfl (by omega) (by omega) (by omega) hu hv))

private theorem cells2 {n s t u v : ℕ} {es : List (ℕ × ℕ)} (hu : u ≤ n) (hv : v ≤ n) :
    cellA 1 0 (fz v u s t n es) ++ (cellN (fz v u s t n es) ++ cellD (fz v u s t n es)) =
      numB (wt (splitInstance n s t es).2 (3 * u + 2) (3 * v)) ++
        (numB (wt (splitInstance n s t es).2 (3 * u + 2) (3 * v + 1)) ++
          numB (wt (splitInstance n s t es).2 (3 * u + 2) (3 * v + 2))) := by
  exact congrArg₂ (· ++ ·) (cA10 (b := 3 * v) rfl rfl hu hv)
    (congrArg₂ (· ++ ·) (cN (r := 2) (r' := 1) rfl rfl (by omega) (by omega) (by omega) hu hv)
      (cD (r := 2) rfl rfl (by omega) hu hv))

private theorem flatMap_congr' {α β : Type} {l : List α} {f g : α → List β}
    (h : ∀ x ∈ l, f x = g x) : l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, List.flatMap_cons, h a List.mem_cons_self,
      ih fun x hx => h x (List.mem_cons_of_mem _ hx)]

private theorem cntV_eq (u s t n : ℕ) (es : List (ℕ × ℕ)) :
    (fr 3 (delimit (unary u) ++ ctx s t n es) ++ unary 1).length = n + 1 := by
  simp [length_unary]

private theorem row0_eq {n s t u : ℕ} {es : List (ℕ × ℕ)} (hu : u ≤ n) :
    row0 (delimit (unary u) ++ ctx s t n es) =
      delimit ((List.range (n + 1)).flatMap fun v =>
        numB (wt (splitInstance n s t es).2 (3 * u) (3 * v)) ++
          (numB (wt (splitInstance n s t es).2 (3 * u) (3 * v + 1)) ++
            numB (wt (splitInstance n s t es).2 (3 * u) (3 * v + 2)))) := by
  rw [row0, loop_range, cntV_eq]
  congr 1
  exact flatMap_congr' fun v hv => cells0 hu (by simp at hv; omega)

private theorem row1_eq {n s t u : ℕ} {es : List (ℕ × ℕ)} (hu : u ≤ n) :
    row1 (delimit (unary u) ++ ctx s t n es) =
      delimit ((List.range (n + 1)).flatMap fun v =>
        numB (wt (splitInstance n s t es).2 (3 * u + 1) (3 * v)) ++
          (numB (wt (splitInstance n s t es).2 (3 * u + 1) (3 * v + 1)) ++
            numB (wt (splitInstance n s t es).2 (3 * u + 1) (3 * v + 2)))) := by
  rw [row1, loop_range, cntV_eq]
  congr 1
  exact flatMap_congr' fun v hv => cells1 hu (by simp at hv; omega)

private theorem row2_eq {n s t u : ℕ} {es : List (ℕ × ℕ)} (hu : u ≤ n) :
    row2 (delimit (unary u) ++ ctx s t n es) =
      delimit ((List.range (n + 1)).flatMap fun v =>
        numB (wt (splitInstance n s t es).2 (3 * u + 2) (3 * v)) ++
          (numB (wt (splitInstance n s t es).2 (3 * u + 2) (3 * v + 1)) ++
            numB (wt (splitInstance n s t es).2 (3 * u + 2) (3 * v + 2)))) := by
  rw [row2, loop_range, cntV_eq]
  congr 1
  exact flatMap_congr' fun v hv => cells2 hu (by simp at hv; omega)

private theorem range_three {α : Type} (g : ℕ → List α) : ∀ m,
    (List.range (3 * m)).flatMap g =
      (List.range m).flatMap fun u => g (3 * u) ++ (g (3 * u + 1) ++ g (3 * u + 2))
  | 0 => rfl
  | m + 1 => by
    rw [show 3 * (m + 1) = 3 * m + 1 + 1 + 1 by ring]
    simp only [List.range_succ, List.flatMap_append, range_three g m, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.append_assoc]

private theorem bitEncode_row (row : List ℕ) : bitEncode row = row.flatMap numB := by
  induction row with
  | nil => rfl
  | cons b t ih =>
    rw [List.flatMap_cons, ← ih]
    rfl

private theorem bitEncode_rows (L : List (List ℕ)) :
    bitEncode L = L.flatMap fun row => delimit (row.flatMap numB) := by
  induction L with
  | nil => rfl
  | cons row t ih =>
    rw [List.flatMap_cons, ← ih, ← bitEncode_row]
    rfl

private theorem nbits_ctx (s t n : ℕ) (es : List (ℕ × ℕ)) :
    (nbits (ctx s t n es)).length = 3 * (n + 1) := by
  simp [nbits, loop_range, length_unary]
  ring

private theorem rows_eq (s t n : ℕ) (es : List (ℕ × ℕ)) :
    rows (ctx s t n es) = bitEncode (mat (3 * (n + 1)) (splitInstance n s t es).2) := by
  have hr : rows (ctx s t n es) = (List.range (n + 1)).flatMap fun u =>
      delimit ((List.range (3 * (n + 1))).flatMap fun b =>
        numB (wt (splitInstance n s t es).2 (3 * u) b)) ++
      (delimit ((List.range (3 * (n + 1))).flatMap fun b =>
        numB (wt (splitInstance n s t es).2 (3 * u + 1) b)) ++
      delimit ((List.range (3 * (n + 1))).flatMap fun b =>
        numB (wt (splitInstance n s t es).2 (3 * u + 2) b))) := by
    simp only [range_three]
    rw [rows, loop_range]
    simp only [show (fr 2 (ctx s t n es) ++ unary 1).length = n + 1 by simp [length_unary]]
    exact flatMap_congr' fun u hu => by
      have hu' : u ≤ n := by simp at hu; omega
      rw [row0_eq hu', row1_eq hu', row2_eq hu']
  rw [hr, bitEncode_rows, mat, List.flatMap_map, range_three]
  simp only [List.flatMap_map]

private theorem equalSize_eq (x y : Bits) : equalSize x y = decide (x.length = y.length) := by
  rw [Bool.eq_iff_iff]
  simp only [equalSize, Bool.and_eq_true, decide_eq_true_eq]
  omega

private theorem isEmpty_unary (b : ℕ) : (unary b).isEmpty = decide (b = 0) := by
  cases b <;> rfl

private theorem fr1z (a b : Bits) (x : Bits) : fr 1 (delimit b ++ (delimit a ++ x)) = a := by
  simp

private theorem skip1z (a x : Bits) : skipF 1 (delimit a ++ x) = x := by
  simp

private theorem skip2z (a b : Bits) (x : Bits) : skipF 2 (delimit b ++ (delimit a ++ x)) = x := by
  simp

private theorem cellF_eq {n a b : ℕ} (s t : ℕ) (es : List (ℕ × ℕ)) (ha : a < 3 * (n + 1))
    (hb : b < 3 * (n + 1)) :
    cellF (delimit (unary b) ++ (delimit (unary a) ++ ctx s t n es)) =
      numB (cyc (3 * (n + 1)) a b) := by
  have hcyc : b = (a + 1) % (3 * (n + 1)) ↔ (1 + a = b ∨ (b = 0 ∧ 1 + a = 3 * (n + 1))) := by
    rcases Nat.lt_or_ge (a + 1) (3 * (n + 1)) with h | h
    · rw [Nat.mod_eq_of_lt h]
      omega
    · rw [show a + 1 = 3 * (n + 1) by omega, Nat.mod_self]
      omega
  have hc : (equalSize (unary 1 ++ unary a) (unary b) || ((unary b).isEmpty &&
      equalSize (unary 1 ++ unary a) (nbits (ctx s t n es)))) =
      decide (b = (a + 1) % (3 * (n + 1))) := by
    rw [Bool.eq_iff_iff, decide_eq_true_eq, hcyc]
    simp only [Bool.or_eq_true, Bool.and_eq_true, equalSize_eq, decide_eq_true_eq,
      List.length_append, length_unary, nbits_ctx, isEmpty_unary]
  rw [cellF, fr1z, fr_zero, skip2z, hc, cyc]
  by_cases h : b = (a + 1) % (3 * (n + 1)) <;> simp [h]

private theorem frows_eq (s t n : ℕ) (es : List (ℕ × ℕ)) :
    frows (ctx s t n es) = bitEncode (cycM (3 * (n + 1))) := by
  rw [bitEncode_rows, cycM, frows, loop_range, nbits_ctx]
  simp only [List.flatMap_map]
  refine flatMap_congr' fun a ha => ?_
  have ha' : a < 3 * (n + 1) := List.mem_range.mp ha
  rw [frow, loop_range, skip1z, nbits_ctx]
  congr 1
  exact flatMap_congr' fun b hb => cellF_eq s t es ha' (List.mem_range.mp hb)

private theorem out_eq (s t n : ℕ) (es : List (ℕ × ℕ)) :
    out (ctx s t n es) = bitEncode (qapOf (splitInstance n s t es)) := by
  rw [out, nbits_ctx, frows_eq, rows_eq]
  rfl

private theorem polyRed :
    IsPolyTime (fun x => out (readPath (.inl false) (Cslib.Complexity.Karp.reduceHam x))) := by
  have h : IsPolyTime (readPath (.inl false)) := polyScan _ _ _
  have h₂ := Cslib.Complexity.Karp.isPolyTime_reduceHam.comp (h.comp polyOut)
  simpa only [Function.comp_def] using h₂

end Helpers

/-- **SAT reduces to QUADRATIC ASSIGNMENT.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: M. R. Garey and D. S. Johnson, *Computers and
Intractability* (1979), QUADRATIC ASSIGNMENT PROBLEM; S. Sahni and T. Gonzalez, "P-complete
approximation problems" (1976). -/
public theorem satDec_polyManyOneRed_quadraticAssignment :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec quadraticAssignmentDec
    := by
  refine ⟨fun x => out (readPath (.inl false) (Cslib.Complexity.Karp.reduceHam x)), polyRed,
    fun x => ?_⟩
  obtain ⟨s, t, n, es, h, hs, ht⟩ := reduceHam_good x
  change _ = quadraticAssignmentDec
    (out (readPath (.inl false) (Cslib.Complexity.Karp.reduceHam x)))
  rw [Cslib.Complexity.Karp.satDec_eq_hamPathDec_reduceHam, h, read_encodeP, out_eq,
    qapDec_qapOf, Bool.eq_iff_iff, Cslib.Complexity.Karp.hamPathDec_encodeP]
  simp only [decide_eq_true_eq]
  exact (split_qap_iff hs ht).symm

end MetaMathlibExt.Complexity.NPComplete.QuadraticAssignment
