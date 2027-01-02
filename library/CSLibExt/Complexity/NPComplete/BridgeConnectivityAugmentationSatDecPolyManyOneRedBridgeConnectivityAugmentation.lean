/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.BridgeConnectivityAugmentationDefs

import CSLibExt.Complexity.NPComplete.HamiltonianCycleUndirectedDefs
import CSLibExt.Computability.Complexity.Karp.HamPathCorrect
import CSLibExt.Computability.Complexity.Karp.HamPathComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryNat
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import MathlibExt.Combinatorics.SimpleGraph.HamiltonianCycle
import MathlibExt.Computability.TuringMachine.Iteration
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
import Mathlib.GroupTheory.Perm.Cycle.Concrete

/-!
# SAT reduces to BRIDGE-CONNECTIVITY AUGMENTATION

This module proves `satDec_polyManyOneRed_bridgeConnectivityAugmentation`: SAT has a
polynomial-time many-one reduction to BRIDGE-CONNECTIVITY AUGMENTATION.

The reduction starts from the SAT-to-directed-path map `Cslib.Complexity.Karp.reduceHam` and splits
every vertex. Each vertex `v` of the directed graph on `0, …, n - 1` becomes the path
`3 v, 3 v + 1, 3 v + 2`, each arc `(u, v)` becomes the edge `(3 u + 2, 3 v)`, and an extra triple
for the vertex `n` joins the target `t` back to the source `s`. Every Hamiltonian circuit of the
split graph runs through each triple in order, so the split graph has a Hamiltonian circuit exactly
when the directed graph has a Hamiltonian path from `s` to `t`.

The split graph on `N = 3 (n + 1)` vertices becomes the augmentation instance with no edges, weight
`1` on the edges of the split graph, weight `2` between other distinct vertices and budget `N`.
A bridge-connected graph on `N ≥ 2` vertices has minimum degree two, hence at least `N` edges. So
pairs of total weight at most `N` make the empty graph bridge connected exactly when there are `N`
of them, all of weight `1`, and the resulting graph is connected with every degree two: a
Hamiltonian circuit of the split graph. Conversely a Hamiltonian circuit stays connected after
deleting any one edge.

The weight matrix is written by nested loops over the vertex triples, with the vertices held as
unary frames; each entry is a test on these frames and on the list of arcs.

Source: M. R. Garey and D. S. Johnson, *Computers and Intractability* (1979), [ND18]
BICONNECTIVITY AUGMENTATION (comment) and [GT37] HAMILTONIAN CIRCUIT; K. P. Eswaran and
R. E. Tarjan, "Augmentation problems" (1976); R. M. Karp, "Reducibility among combinatorial
problems" (1972).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.BridgeConnectivityAugmentation

section Helpers

open Cslib.Complexity.Karp BitstringEncoding SimpleGraph

open BiconnectivityAugmentation (BiconnectivityAugmentationInstance weight)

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

/-! ### Hamiltonian circuits as cyclic permutations -/

/-- The successor map along a Hamiltonian circuit through at least three vertices is a single
cycle with an edge at every vertex. -/
private theorem exists_perm_of_isHamiltonian {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} (h3 : 3 ≤ Fintype.card α) (hG : G.IsHamiltonian) :
    ∃ σ : Equiv.Perm α, (∀ v, G.Adj v (σ v)) ∧ σ.IsCycle := by
  obtain ⟨a, p, hp⟩ := hG (by omega)
  have hplen : p.length = Fintype.card α := hp.length_eq
  have hlen : p.support.tail.length = Fintype.card α := by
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
  refine ⟨p.support.tail.formPerm, fun v => ?_, List.isCycle_formPerm hnd (by omega)⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (hmem v)
  rw [List.formPerm_apply_getElem _ hnd, hget, hget]
  rcases Nat.lt_or_ge (i + 1) p.support.tail.length with h | h
  · rw [Nat.mod_eq_of_lt h]
    exact p.adj_getVert_succ (by omega)
  · rw [show i + 1 = p.support.tail.length by omega, Nat.mod_self,
      show p.support.tail.length = p.length by omega, SimpleGraph.Walk.getVert_length]
    simpa using p.adj_getVert_succ (i := 0) (by omega)

/-! ### A cycle survives deleting one vertex or one edge -/

/-- Following a permutation from `b` for `k` steps stays connected inside any set that contains
every vertex on the way. -/
private theorem reachable_pow {α : Type*} (σ : Equiv.Perm α) (hfix : ∀ v, σ v ≠ v)
    (s : Set α) (b : α) (hb : b ∈ s) :
    ∀ k (h : ∀ j ≤ k, (σ ^ j) b ∈ s),
      ((SimpleGraph.fromRel fun v w => w = σ v).induce s).Reachable ⟨b, hb⟩
        ⟨(σ ^ k) b, h k le_rfl⟩
  | 0, h => by
    have e : (⟨(σ ^ 0) b, h 0 le_rfl⟩ : s) = ⟨b, hb⟩ := Subtype.ext (by simp)
    rw [e]
  | k + 1, h => by
    have ih := reachable_pow σ hfix s b hb k (fun j hj => h j (by omega))
    refine ih.trans (SimpleGraph.Adj.reachable ?_)
    rw [SimpleGraph.induce_adj, SimpleGraph.fromRel_adj]
    have e : (σ ^ (k + 1)) b = σ ((σ ^ k) b) := by
      rw [pow_succ', Equiv.Perm.mul_apply]
    refine ⟨fun h' => hfix ((σ ^ k) b) (e.symm.trans h'.symm), Or.inl e⟩

/-- The cycle traced by a cyclic permutation without fixed points stays connected after deleting
at most one vertex. -/
private theorem cycle_connected {n : ℕ} (σ : Equiv.Perm (Fin n)) (hfix : ∀ v, σ v ≠ v)
    (hcyc : σ.IsCycle) : ∀ S : Finset (Fin n), S.card < 2 →
      ((SimpleGraph.fromRel fun v w => w = σ v).induce (S : Set (Fin n))ᶜ).Connected := by
  classical
  have hsupp : σ.support = Finset.univ :=
    Finset.eq_univ_of_forall fun v => Equiv.Perm.mem_support.mpr (hfix v)
  have hord : orderOf σ = n := by
    rw [hcyc.orderOf, hsupp, Finset.card_univ, Fintype.card_fin]
  intro S hS
  rcases Nat.lt_or_ge S.card 1 with h0 | h1
  · obtain rfl : S = ∅ := Finset.card_eq_zero.mp (by omega)
    have hn : 0 < n := by
      obtain ⟨x0, -⟩ := id hcyc
      exact Nat.lt_of_le_of_lt (Nat.zero_le _) x0.isLt
    let a : Fin n := ⟨0, hn⟩
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨⟨a, by simp⟩, ?_⟩
    rintro ⟨x, hx⟩
    obtain ⟨k, hk⟩ := hcyc.exists_pow_eq (hfix a) (hfix x)
    have e : (⟨x, hx⟩ : ↥(((∅ : Finset (Fin n)) : Set (Fin n))ᶜ)) =
        ⟨(σ ^ k) a, by simp⟩ := Subtype.ext hk.symm
    rw [e]
    exact reachable_pow σ hfix _ a (by simp) k (fun j _ => by simp)
  · obtain ⟨u, rfl⟩ := (Finset.card_eq_one (s := S)).mp (by omega)
    have hu : σ u ∈ ((({u} : Finset (Fin n)) : Set (Fin n))ᶜ) := by
      simpa using hfix u
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨⟨σ u, hu⟩, ?_⟩
    rintro ⟨x, hx⟩
    have hxu : x ≠ u := by simpa using hx
    obtain ⟨k, hk⟩ := hcyc.exists_pow_eq (hfix (σ u)) (hfix x)
    rw [← pow_mod_orderOf, hord] at hk
    have hpos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) u.isLt
    have hlt : k % n < n := Nat.mod_lt _ hpos
    have hin : ∀ j ≤ k % n, (σ ^ j) (σ u) ∈ ((({u} : Finset (Fin n)) : Set (Fin n))ᶜ) := by
      intro j hj
      simp only [Finset.coe_singleton, Set.mem_compl_iff, Set.mem_singleton_iff]
      intro hju
      have hj1 : (σ ^ (j + 1)) u = u := by
        rw [pow_succ, Equiv.Perm.mul_apply, hju]
      have h1 : σ ^ (j + 1) = 1 := hcyc.pow_eq_one_iff.mpr ⟨u, hfix u, hj1⟩
      have hdvd := orderOf_dvd_of_pow_eq_one h1
      rw [hord] at hdvd
      have hle := Nat.le_of_dvd (by omega) hdvd
      obtain rfl : j = k % n := by omega
      exact hxu (hk.symm.trans hju)
    have e : (⟨x, hx⟩ : ↥((({u} : Finset (Fin n)) : Set (Fin n))ᶜ)) =
        ⟨(σ ^ (k % n)) (σ u), hin _ le_rfl⟩ := Subtype.ext hk.symm
    rw [e]
    exact reachable_pow σ hfix _ (σ u) hu (k % n) hin

/-! ### A bridge-connected graph has at least `|V|` edges -/

/-- A bridge-connected graph on at least two vertices has every degree exactly two once it has at
most `|V|` edges, and at least `|V|` edges in any case. -/
private theorem degree_facts {n : ℕ} {H : SimpleGraph (Fin n)} [DecidableRel H.Adj]
    (hH : H.IsEdgeConnected 2) (hn : 2 ≤ n) :
    n ≤ H.edgeSet.ncard ∧ (H.edgeSet.ncard ≤ n → ∀ v, H.degree v = 2) := by
  classical
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  have hdeg : ∀ v, 2 ≤ H.degree v := fun v => by exact_mod_cast hH.le_degree (u := v)
  have hsum := H.sum_degrees_eq_twice_card_edges
  have hE : H.edgeSet.ncard = H.edgeFinset.card := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  have hge : ∑ _v : Fin n, 2 ≤ ∑ v, H.degree v :=
    Finset.sum_le_sum fun v _ => hdeg v
  have h2 : ∑ _v : Fin n, 2 = 2 * n := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
  refine ⟨by omega, fun hle v => ?_⟩
  have heq := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ) (f := fun _ => 2)
    (g := fun v => H.degree v) (fun v _ => hdeg v)).mp (by omega) v
    (Finset.mem_univ v)
  exact heq.symm

/-- A walk from inside a set to outside it crosses the boundary along some edge. -/
private theorem exists_adj_boundary {α : Type*} {G : SimpleGraph α} (T : Set α) :
    ∀ {u z : α} (_ : G.Walk u z), u ∈ T → z ∉ T → ∃ x ∈ T, ∃ y ∉ T, G.Adj x y
  | _, _, .nil, hu, hz => absurd hu hz
  | _, _, .cons (v := w) h p, hu, hz => by
    by_cases hw : w ∈ T
    · exact exists_adj_boundary T p hw hz
    · exact ⟨_, hu, w, hw, h⟩

/-- A connected graph with every degree two is a Hamiltonian circuit. -/
private theorem isHamiltonian_of_two_regular {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hdeg2 : ∀ v, G.degree v = 2) : G.IsHamiltonian := by
  classical
  have hex : ∃ (u : V) (c : G.Walk u u), c.IsCycle := by
    by_cases hAc : G.IsAcyclic
    · have htree : G.IsTree := SimpleGraph.IsTree.mk hconn hAc
      have hcard := SimpleGraph.IsTree.card_edgeFinset htree
      have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges G
      have hsum2 : (∑ v : V, G.degree v) = 2 * Fintype.card V := by
        simp only [hdeg2]
        simp [Finset.sum_const, Finset.card_univ, mul_comm]
      omega
    · simp only [SimpleGraph.IsAcyclic, not_forall, not_not] at hAc
      obtain ⟨v, c, hc⟩ := hAc
      exact ⟨v, c, hc⟩
  obtain ⟨u, c, hc⟩ := hex
  have hclosure : ∀ x ∈ c.support, ∀ y : V, G.Adj x y → y ∈ c.support := by
    intro x hx y hadj
    have h1 : (c.toSubgraph.neighborSet x).ncard = 2 :=
      SimpleGraph.Walk.IsCycle.ncard_neighborSet_toSubgraph_eq_two hc hx
    have h2 : (G.neighborSet x).ncard = 2 := by
      rw [← SimpleGraph.coe_neighborFinset, Set.ncard_coe_finset,
        SimpleGraph.card_neighborFinset_eq_degree]
      exact hdeg2 x
    have hsub : c.toSubgraph.neighborSet x ⊆ G.neighborSet x :=
      SimpleGraph.Subgraph.neighborSet_subset _ _
    have heq : c.toSubgraph.neighborSet x = G.neighborSet x :=
      Set.eq_of_subset_of_ncard_le hsub (by rw [h1, h2])
    have hy : y ∈ c.toSubgraph.neighborSet x := by
      rw [heq]
      exact (SimpleGraph.mem_neighborSet G x y).mpr hadj
    exact SimpleGraph.Walk.mem_support_of_adj_toSubgraph
      ((SimpleGraph.Subgraph.mem_neighborSet _ _ _).mp hy).symm
  have hall : ∀ w : V, w ∈ c.support := by
    intro w
    by_contra hw
    obtain ⟨p⟩ := hconn.preconnected u w
    obtain ⟨x, hx, y, hy, hxy⟩ :=
      exists_adj_boundary {v | v ∈ c.support} p c.start_mem_support hw
    exact hy (hclosure x hx y hxy)
  have hnil := SimpleGraph.Walk.IsCycle.not_nil hc
  have hpath : c.tail.IsPath := SimpleGraph.Walk.IsCycle.isPath_tail hc
  have hall_tail : ∀ w : V, w ∈ c.tail.support := by
    intro w
    have hw := hall w
    rw [← SimpleGraph.Walk.cons_support_tail hnil, List.mem_cons] at hw
    rcases hw with rfl | h
    · exact c.tail.end_mem_support
    · exact h
  have hham : c.tail.IsHamiltonian :=
    (SimpleGraph.Walk.IsPath.isHamiltonian_iff hpath).mpr hall_tail
  intro _
  exact ⟨u, c, SimpleGraph.Walk.isHamiltonianCycle_isCycle_and_isHamiltonian_tail.mpr ⟨hc, hham⟩⟩

/-- A bridge-connected graph on at least two vertices with at most `|V|` edges is a Hamiltonian
circuit. -/
private theorem isHamiltonian_of_isEdgeConnected {n : ℕ} {H : SimpleGraph (Fin n)}
    (hH : H.IsEdgeConnected 2) (hn : 2 ≤ n) (hle : H.edgeSet.ncard ≤ n) : H.IsHamiltonian := by
  classical
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  exact isHamiltonian_of_two_regular H (hH.connected two_ne_zero) ((degree_facts hH hn).2 hle)

/-- The cycle traced by a cyclic permutation without fixed points on at least three vertices stays
connected after deleting any one edge. -/
private theorem cycle_edgeConnected {n : ℕ} (σ : Equiv.Perm (Fin n)) (hfix : ∀ v, σ v ≠ v)
    (hcyc : σ.IsCycle) (h3 : 3 ≤ n) :
    (SimpleGraph.fromRel fun v w => w = σ v).IsEdgeConnected 2 := by
  classical
  have hsupp : σ.support = Finset.univ :=
    Finset.eq_univ_of_forall fun v => Equiv.Perm.mem_support.mpr (hfix v)
  have hord : orderOf σ = n := by
    rw [hcyc.orderOf, hsupp, Finset.card_univ, Fintype.card_fin]
  have hinv : ∀ a, σ.symm a ≠ σ a := by
    intro a h
    have h2 : (σ ^ 2) a = a := by
      rw [pow_two, Equiv.Perm.mul_apply, ← h, Equiv.apply_symm_apply]
    have h1 : σ ^ 2 = 1 := hcyc.pow_eq_one_iff.mpr ⟨a, hfix a, h2⟩
    have hdvd := orderOf_dvd_of_pow_eq_one h1
    rw [hord] at hdvd
    have := Nat.le_of_dvd (by norm_num) hdvd
    omega
  have hsymm : ∀ a, σ.symm a ≠ a := by
    intro a h
    have := σ.apply_symm_apply a
    rw [h] at this
    exact hfix a this
  rw [SimpleGraph.isEdgeConnected_two_iff_forall_preconnected]
  refine Sym2.ind fun a b => ?_
  have hy : ∃ y, y ≠ a ∧
      ((SimpleGraph.fromRel fun v w => w = σ v).deleteEdges {s(a, b)}).Adj a y := by
    by_cases hb : b = σ a
    · refine ⟨σ.symm a, hsymm a, ?_⟩
      rw [SimpleGraph.deleteEdges_adj, SimpleGraph.fromRel_adj, Set.mem_singleton_iff, Sym2.eq_iff]
      refine ⟨⟨(hsymm a).symm, Or.inr (σ.apply_symm_apply a).symm⟩, ?_⟩
      rintro (⟨-, h⟩ | ⟨h, -⟩)
      · exact hinv a (h.trans hb)
      · exact hfix a (hb ▸ h).symm
    · refine ⟨σ a, hfix a, ?_⟩
      rw [SimpleGraph.deleteEdges_adj, SimpleGraph.fromRel_adj, Set.mem_singleton_iff, Sym2.eq_iff]
      refine ⟨⟨(hfix a).symm, Or.inl rfl⟩, ?_⟩
      rintro (⟨-, h⟩ | ⟨-, h⟩)
      · exact hb h.symm
      · exact hfix a h
  have hmap : ∀ x y : ↥((({a} : Finset (Fin n)) : Set (Fin n))ᶜ),
      ((SimpleGraph.fromRel fun v w => w = σ v).deleteEdges {s(a, b)}).Reachable x.1 y.1 := by
    intro x y
    have hc := cycle_connected σ hfix hcyc {a} (by simp)
    let f : ((SimpleGraph.fromRel fun v w => w = σ v).induce
        ((({a} : Finset (Fin n)) : Set (Fin n))ᶜ)) →g
        (SimpleGraph.fromRel fun v w => w = σ v).deleteEdges {s(a, b)} :=
      { toFun := Subtype.val
        map_rel' := fun {u v} huv => by
          rw [SimpleGraph.deleteEdges_adj]
          refine ⟨huv, fun hmem => ?_⟩
          rw [Set.mem_singleton_iff, Sym2.eq_iff] at hmem
          have hu := u.2
          have hv := v.2
          simp only [Finset.coe_singleton, Set.mem_compl_iff, Set.mem_singleton_iff] at hu hv
          rcases hmem with ⟨h, -⟩ | ⟨-, h⟩
          · exact hu h
          · exact hv h }
    exact (hc.preconnected x y).map f
  obtain ⟨y, hya, hy⟩ := hy
  have hall : ∀ x,
      ((SimpleGraph.fromRel fun v w => w = σ v).deleteEdges {s(a, b)}).Reachable y x := by
    intro x
    by_cases hx : x = a
    · rw [hx]
      exact hy.reachable.symm
    · exact hmap ⟨y, by simpa using hya⟩ ⟨x, by simpa using hx⟩
  intro u v
  exact (hall u).symm.trans (hall v)

/-- The edge list bounds the number of edges of its graph. -/
private theorem ncard_edgeSet_le (n : ℕ) (es : List (ℕ × ℕ)) :
    (Cslib.Complexity.Karp.edgeGraph n es).edgeSet.ncard ≤ es.length := by
  classical
  have hinj : Function.Injective (Sym2.map (Fin.val : Fin n → ℕ)) :=
    Sym2.map.injective Fin.val_injective
  rw [← Set.ncard_image_of_injective _ hinj]
  have hsub : Sym2.map (Fin.val : Fin n → ℕ) '' (Cslib.Complexity.Karp.edgeGraph n es).edgeSet ⊆
      ((es.map fun e => s(e.1, e.2)).toFinset : Set (Sym2 ℕ)) := by
    rintro _ ⟨e, he, rfl⟩
    induction e using Sym2.ind with
    | h a b =>
      rw [SimpleGraph.mem_edgeSet, Cslib.Complexity.Karp.edgeGraph,
        SimpleGraph.fromRel_adj] at he
      rw [Sym2.map_mk, Finset.mem_coe, List.mem_toFinset, List.mem_map]
      rcases he.2 with h | h
      · exact ⟨_, h, rfl⟩
      · exact ⟨_, h, Sym2.eq_swap⟩
  calc _ ≤ (((es.map fun e => s(e.1, e.2)).toFinset : Set (Sym2 ℕ))).ncard :=
        Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = (es.map fun e => s(e.1, e.2)).toFinset.card := Set.ncard_coe_finset _
    _ ≤ (es.map fun e => s(e.1, e.2)).length := List.toFinset_card_le _
    _ = es.length := List.length_map _

/-! ### Weights one and two -/

/-- Weight `0` on the diagonal, `1` on an edge of `E` and `2` between other vertices. -/
private def wt (E : List (ℕ × ℕ)) (a b : ℕ) : ℕ :=
  if a = b then 0 else if (a, b) ∈ E ∨ (b, a) ∈ E then 1 else 2

/-- The `N × N` weight matrix of `wt E`. -/
private def mat (N : ℕ) (E : List (ℕ × ℕ)) : List (List ℕ) :=
  (List.range N).map fun a => (List.range N).map fun b => wt E a b

/-- The augmentation instance of a graph: no edges yet, weights one and two, and budget the number
of vertices. -/
private def baOf (i : HamiltonianCycleUndirectedInstance) : BiconnectivityAugmentationInstance :=
  (i.1, [], mat i.1 i.2, i.1)

private theorem weight_mat {N : ℕ} {E : List (ℕ × ℕ)} {a b : ℕ} (ha : a < N) (hb : b < N) :
    weight (mat N E) a b = wt E a b := by
  simp [weight, mat, ha, hb]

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

private theorem baOf_wellFormed (i : HamiltonianCycleUndirectedInstance) (h3 : 3 ≤ i.1) :
    WellFormed (baOf i) := by
  refine ⟨(by omega : 0 < i.1), List.nodup_nil, by simp [baOf], by simp [baOf, mat], ?_, ?_, ?_, ?_⟩
  · intro row hrow
    simp only [baOf, mat, List.mem_map, List.mem_range] at hrow
    obtain ⟨a, -, rfl⟩ := hrow
    simp [baOf]
  · intro a ha b hb
    change weight (mat i.1 i.2) a b = weight (mat i.1 i.2) b a
    rw [weight_mat (N := i.1) ha hb, weight_mat (N := i.1) hb ha]
    unfold wt
    by_cases h : a = b
    · simp [h]
    · simp [h, Ne.symm h, or_comm]
  · intro a ha b hb hab
    change 0 < weight (mat i.1 i.2) a b
    rw [weight_mat (N := i.1) ha hb]
    have := one_le_wt (E := i.2) hab
    omega
  · change 0 < i.1
    omega

private theorem graph_adj {N : ℕ} {E : List (ℕ × ℕ)} {a b : Fin N} :
    (HamiltonianCycleUndirected.Graph (N, E)).Adj a b ↔
      a ≠ b ∧ ((a.val, b.val) ∈ E ∨ (b.val, a.val) ∈ E) := by
  simp [HamiltonianCycleUndirected.Graph, edgeGraph, SimpleGraph.fromRel_adj]

/-! ### Budget `|V|` with weights at least one -/

private theorem length_le_sum : ∀ l : List ℕ, (∀ x ∈ l, 1 ≤ x) → l.length ≤ l.sum
  | [], _ => le_rfl
  | x :: l, h => by
    have h1 := h x List.mem_cons_self
    have h2 := length_le_sum l fun y hy => h y (List.mem_cons_of_mem _ hy)
    simp only [List.length_cons, List.sum_cons]
    omega

private theorem eq_one_of_sum_le_length :
    ∀ l : List ℕ, (∀ x ∈ l, 1 ≤ x) → l.sum ≤ l.length → ∀ x ∈ l, x = 1
  | [], _, _, x, hx => by simp at hx
  | y :: l, h, hs, x, hx => by
    have h1 := h y List.mem_cons_self
    have h2 := length_le_sum l fun z hz => h z (List.mem_cons_of_mem _ hz)
    simp only [List.length_cons, List.sum_cons] at hs
    rcases List.mem_cons.mp hx with rfl | hx
    · omega
    · exact eq_one_of_sum_le_length l (fun z hz => h z (List.mem_cons_of_mem _ hz)) (by omega) x hx

/-- For `N ≥ 3`, give the empty graph the `baOf` costs (one on input edges and two on other
distinct pairs). A bridge-connected augmentation of cost at most `N` exists iff the input graph has
a Hamiltonian circuit. -/
private theorem ba_iff (i : HamiltonianCycleUndirectedInstance) (h3 : 3 ≤ i.1) :
    BridgeConnectivityAugmentationFeasible (baOf i) ↔ HamiltonianCycleUndirectedFeasible i := by
  classical
  obtain ⟨N, E⟩ := i
  change 3 ≤ N at h3
  constructor
  · rintro ⟨E', hE', hsum, hconn⟩
    change ∀ e ∈ E', e.1 < N ∧ e.2 < N ∧ e.1 ≠ e.2 at hE'
    change (E'.map fun e => weight (mat N E) e.1 e.2).sum ≤ N at hsum
    change (edgeGraph N ([] ++ E')).IsEdgeConnected 2 at hconn
    rw [List.nil_append] at hconn
    have hw : ∀ x y, (x, y) ∈ E' → weight (mat N E) x y = wt E x y :=
      fun x y h => weight_mat (hE' _ h).1 (hE' _ h).2.1
    have hpos : ∀ z ∈ E'.map (fun e => weight (mat N E) e.1 e.2), 1 ≤ z := by
      intro z hz
      obtain ⟨⟨x, y⟩, he, rfl⟩ := List.mem_map.mp hz
      change 1 ≤ weight (mat N E) x y
      rw [hw x y he]
      exact one_le_wt (hE' _ he).2.2
    have hlen := length_le_sum _ hpos
    rw [List.length_map] at hlen
    have hlow := (degree_facts hconn (by omega)).1
    have hcard := ncard_edgeSet_le N E'
    have hone := eq_one_of_sum_le_length _ hpos (by rw [List.length_map]; omega)
    have key : ∀ x y, (x, y) ∈ E' → (x, y) ∈ E ∨ (y, x) ∈ E := by
      intro x y hxy
      have h1 := hone _ (List.mem_map.mpr ⟨(x, y), hxy, rfl⟩)
      change weight (mat N E) x y = 1 at h1
      rw [hw x y hxy] at h1
      by_contra hc
      rw [wt_two (hE' _ hxy).2.2 hc] at h1
      omega
    have hsub : edgeGraph N E' ≤ HamiltonianCycleUndirected.Graph (N, E) := by
      intro a b hab
      rw [graph_adj]
      rw [edgeGraph, SimpleGraph.fromRel_adj] at hab
      refine ⟨hab.1, ?_⟩
      rcases hab.2 with h | h
      · exact key _ _ h
      · exact (key _ _ h).symm
    exact ⟨h3, (isHamiltonian_of_isEdgeConnected hconn (by omega) (by omega)).mono hsub⟩
  · rintro ⟨-, hG⟩
    obtain ⟨σ, hσ, hcyc⟩ := exists_perm_of_isHamiltonian
      (G := HamiltonianCycleUndirected.Graph (N, E)) (by simpa using h3) hG
    have hfix : ∀ v, σ v ≠ v := fun v => (SimpleGraph.Adj.ne (hσ v)).symm
    refine ⟨(List.finRange N).map fun v => (v.val, (σ v).val), ?_, ?_, ?_⟩
    · intro e he
      obtain ⟨v, -, rfl⟩ := List.mem_map.mp he
      exact ⟨v.isLt, (σ v).isLt, fun h => hfix v (Fin.ext h.symm)⟩
    · change (((List.finRange N).map fun v => (v.val, (σ v).val)).map
        fun e => weight (mat N E) e.1 e.2).sum ≤ N
      rw [List.map_map]
      have hone : ∀ v ∈ List.finRange N, ((fun e : ℕ × ℕ => weight (mat N E) e.1 e.2) ∘
          fun v : Fin N => (v.val, (σ v).val)) v = 1 := by
        intro v _
        change weight (mat N E) v.val (σ v).val = 1
        rw [weight_mat v.isLt (σ v).isLt]
        have h := hσ v
        rw [graph_adj] at h
        exact wt_one (fun h' => h.1 (Fin.ext h')) h.2
      rw [List.map_congr_left hone]
      simp
    · change (edgeGraph N ([] ++ _)).IsEdgeConnected 2
      rw [List.nil_append]
      have hgraph : edgeGraph N ((List.finRange N).map fun v => (v.val, (σ v).val)) =
          SimpleGraph.fromRel fun v w => w = σ v := by
        ext a b
        simp only [edgeGraph, SimpleGraph.fromRel_adj, List.mem_map, List.mem_finRange, true_and,
          Prod.mk.injEq, Fin.val_inj, exists_eq_left]
        constructor <;> rintro ⟨hne, h | h⟩ <;>
          first
          | exact ⟨hne, Or.inl h.symm⟩
          | exact ⟨hne, Or.inr h.symm⟩
      rw [hgraph]
      exact cycle_edgeConnected σ hfix hcyc h3

open Classical in
private theorem baDec_baOf (i : HamiltonianCycleUndirectedInstance) :
    bridgeConnectivityAugmentationDec (bitEncode (baOf i)) =
      decide (WellFormed (baOf i) ∧ BridgeConnectivityAugmentationFeasible (baOf i)) := by
  simp only [bridgeConnectivityAugmentationDec, bitDecode_bitEncode]

private theorem split_ba_iff {n s t : ℕ} {es : List (ℕ × ℕ)} (hs : s < n) (ht : t < n) :
    (WellFormed (baOf (splitInstance n s t es)) ∧
        BridgeConnectivityAugmentationFeasible (baOf (splitInstance n s t es))) ↔
      ∃ p, IsHamPath n es s t p := by
  have h3 : 3 ≤ (splitInstance n s t es).1 := by
    simp only [splitInstance]
    omega
  rw [ba_iff _ h3]
  exact ⟨fun h => isHamPath_of_splitInstance_feasible hs ht h.2,
    fun ⟨_, hp⟩ => ⟨baOf_wellFormed _ h3, splitInstance_feasible_of_isHamPath hp⟩⟩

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

private def out (x : Bits) : Bits :=
  delimit (bitEncode (nbits x).length) ++
    (delimit (bitEncode ([] : List (ℕ × ℕ))) ++ (delimit (rows x) ++ bitEncode (nbits x).length))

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
  have hn : IsPolyTime (fun x => bitEncode (nbits x).length) :=
    (polyLoop polyCntU (polyConst _)).comp polyNumber
  exact polyPack hn (polyPack (polyConst _) (polyPack hr hn))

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

private theorem out_eq (s t n : ℕ) (es : List (ℕ × ℕ)) :
    out (ctx s t n es) = bitEncode (baOf (splitInstance n s t es)) := by
  have hn : (nbits (ctx s t n es)).length = 3 * (n + 1) := by
    simp [nbits, loop_range, length_unary]
    ring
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
  have e : bitEncode (baOf (splitInstance n s t es)) =
      delimit (bitEncode (3 * (n + 1))) ++
        (delimit (bitEncode ([] : List (ℕ × ℕ))) ++
          (delimit (bitEncode (mat (3 * (n + 1)) (splitInstance n s t es).2)) ++
            bitEncode (3 * (n + 1)))) := rfl
  rw [out, hn, hr, e, bitEncode_rows, mat, List.flatMap_map, range_three]
  simp only [List.flatMap_map]

private theorem polyRed :
    IsPolyTime (fun x => out (readPath (.inl false) (Cslib.Complexity.Karp.reduceHam x))) := by
  have h : IsPolyTime (readPath (.inl false)) := polyScan _ _ _
  exact Cslib.Complexity.Karp.isPolyTime_reduceHam.comp (h.comp polyOut)


end Helpers

/-- **SAT reduces to BRIDGE-CONNECTIVITY AUGMENTATION.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [ND18], comment; Eswaran and
Tarjan (1976). -/
public theorem satDec_polyManyOneRed_bridgeConnectivityAugmentation :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec bridgeConnectivityAugmentationDec
    := by
  refine ⟨fun x => out (readPath (.inl false) (Cslib.Complexity.Karp.reduceHam x)), polyRed,
    fun x => ?_⟩
  obtain ⟨s, t, n, es, h, hs, ht⟩ := reduceHam_good x
  change _ = bridgeConnectivityAugmentationDec
    (out (readPath (.inl false) (Cslib.Complexity.Karp.reduceHam x)))
  rw [Cslib.Complexity.Karp.satDec_eq_hamPathDec_reduceHam, h, read_encodeP, out_eq,
    baDec_baOf, Bool.eq_iff_iff, Cslib.Complexity.Karp.hamPathDec_encodeP]
  simp only [decide_eq_true_eq]
  exact (split_ba_iff hs ht).symm

end MetaMathlibExt.Complexity.NPComplete.BridgeConnectivityAugmentation
