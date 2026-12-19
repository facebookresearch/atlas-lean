/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# MINIMUM K-CONNECTED SUBGRAPH belongs to NP

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT31] MINIMUM K-CONNECTED
SUBGRAPH (not read; unverified).
-/
module

public import CSLibExt.Complexity.NPComplete.MinimumKConnectedSubgraphDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import MathlibExt.Combinatorics.SimpleGraph.Menger.Global

/-!
# MINIMUM K-CONNECTED SUBGRAPH belongs to NP

An instance `(n, es, K, B)` is well-formed and feasible iff `es` encodes a simple graph on
`Fin n` with `0 < K ≤ n` and `0 < B ≤ es.length`, and some spanning subgraph `H ≤ Graph (n, es)`
has at most `B` edges and stays connected after removing any fewer than `K` vertices.

Every well-formed instance has `2 ≤ n` (from `0 < B ≤ es.length` and looplessness). On any
yes-instance, taking the empty cut `S = ∅` shows that `H` is connected, so
`n - 1 ≤ H.edgeSet.ncard ≤ B ≤ es.length` and hence `n ≤ |x| + 1` on any encoding `x`.

* When `K = n`, surviving all cuts of size `< n` holds iff `H` is complete (`∀ u ≠ v, H.Adj u v`).
* When `K < n`, surviving all cuts of size `< K` is `H.IsVertexConnected K`, which by the global
  vertex form of Menger's theorem (`SimpleGraph.isVertexConnected_iff_independent_paths` in
  `MathlibExt.Combinatorics.SimpleGraph.Menger.Global`) holds iff every pair of distinct vertices
  `s ≠ t` is joined by `K` distinct internally vertex-disjoint paths in `H`.

A certificate `(m, I, V, E', P)` supplies `m = es.length`, the index list `I = [0, …, m - 1]`
(used to verify `es.Nodup`), the vertex list `V = [0, …, n - 1]`, the subgraph edge list
`E' ⊆ es` of length at most `B`, and (when `K < n`) for every pair `(s, t)` with `s ≠ t` a list
of `K` lists of interior vertices giving `K` distinct internally vertex-disjoint `s`-`t` walks in
`H`. The verifier `verify` checks decoding and runs the polynomial-time frame loops of
`Cslib.Complexity.PolynomialEncoding.FrameLoop` on raw bit strings (`polyVerify`).

Problem definition: M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT31] MINIMUM K-CONNECTED SUBGRAPH
(not read; unverified). Membership in NP is proved here.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MinimumKConnectedSubgraph

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MathlibExt.Combinatorics.SimpleGraph.MengerVertexWanted (IsInternallyVertexDisjointSTPaths)

/-! ### The check on decoded instances -/

/-- The certificate `(m, I, V, E', P)`: the edge count `m = es.length`, the index list
`I = [0, …, m - 1]`, the vertex list `V = [0, …, n - 1]`, the subgraph edge list `E'`, and the
per-pair families of interior-vertex lists for `K` independent paths. -/
private abbrev Certificate :=
  ℕ × List ℕ × List ℕ × List (ℕ × ℕ) × List (ℕ × ℕ × List (List ℕ))

/-- Equality of two pairs of natural numbers. -/
private def pairEq (a b : ℕ × ℕ) : Bool :=
  decide (a.1 = b.1) && decide (a.2 = b.2)

/-- Whether `(u, v)` or `(v, u)` occurs in the edge list `E'`. -/
private def adjIn (E' : List (ℕ × ℕ)) (u v : ℕ) : Bool :=
  E'.any fun e =>
    (decide (e.1 = u) && decide (e.2 = v)) || (decide (e.1 = v) && decide (e.2 = u))

/-- Whether `L` is nonempty of length `b` and strictly increasing below `b` (hence
`List.range b`). -/
private def isRange (b : ℕ) (L : List ℕ) : Bool :=
  decide (L.length = b) && !L.isEmpty &&
    (L.zip (L.tail ++ [b])).all fun p => decide (p.1 < p.2)

/-- Whether `mid` is a list of interior vertices in `[0, n) \ {s, t}` forming an `s`-`t` walk in
`E'`. -/
private def pathOk (n : ℕ) (E' : List (ℕ × ℕ)) (s t : ℕ) (mid : List ℕ) : Bool :=
  mid.all (fun u => decide (u < n) && !decide (u = s) && !decide (u = t)) &&
    ((s :: mid).zip (mid ++ [t])).all fun p => adjIn E' p.1 p.2

/-- Whether two interior-vertex lists share no vertex and are not both empty (so they cannot both
be the single-edge path `[s, t]`). -/
private def pathsDisjoint (p q : List ℕ) : Bool :=
  !(p.isEmpty && q.isEmpty) && p.all fun u => q.all fun v => !decide (u = v)

/-- Given `V = List.range n`, `K ≤ n` and well-formed vertices and edges, whether `qs`
lists `K` distinct, pairwise internally disjoint valid `s`-`t` walks in `E'`. -/
private def pathsOk (n K : ℕ) (V : List ℕ) (E' : List (ℕ × ℕ)) (s t : ℕ)
    (qs : List (List ℕ)) : Bool :=
  decide (qs.length = K) &&
    qs.all (pathOk n E' s t) &&
    V.all fun i => !decide (i < K) || !decide (i < qs.length) ||
      V.all fun j => !decide (j < K) || !decide (j < qs.length) ||
        decide (i = j) || pathsDisjoint (qs.getD i []) (qs.getD j [])

/-- Decoded well-formedness check using `m = es.length` and `I = List.range m`. -/
private def wellFormedOk (i : MinimumKConnectedSubgraphInstance) (m : ℕ) (I : List ℕ) : Bool :=
  decide (0 < i.2.2.1) && !decide (i.1 < i.2.2.1) &&
    decide (0 < i.2.2.2) && !decide (m < i.2.2.2) &&
    decide (i.2.1.length = m) && isRange m I &&
    I.all (fun a => !decide (a < i.2.1.length) ||
      I.all fun b => !decide (b < i.2.1.length) ||
        decide (a = b) || !pairEq (i.2.1.getD a (0, 0)) (i.2.1.getD b (0, 0))) &&
    i.2.1.all fun e => decide (e.1 < i.1) && decide (e.2 < i.1) &&
      !decide (e.1 = e.2) && !i.2.1.any fun f => decide (f.1 = e.2) && decide (f.2 = e.1)

/-- Given `V = List.range n`, `K ≤ n` and well-formed vertices and edges, check for a
complete graph when `K = n` and Menger path families when `K < n`. -/
private def connectivityOk (n K : ℕ) (V : List ℕ) (E' : List (ℕ × ℕ))
    (P : List (ℕ × ℕ × List (List ℕ))) : Bool :=
  if decide (K = n) then
    V.all fun u => V.all fun v => decide (u = v) || adjIn E' u v
  else
    V.all fun s => V.all fun t => decide (s = t) ||
      P.any fun entry =>
        decide (entry.1 = s) && decide (entry.2.1 = t) &&
          pathsOk n K V E' s t entry.2.2

/-- The check of a decoded certificate against a decoded instance. -/
private def check (i : MinimumKConnectedSubgraphInstance) (c : Certificate) : Bool :=
  wellFormedOk i c.1 c.2.1 &&
    isRange i.1 c.2.2.1 &&
    !decide (i.2.2.2 < c.2.2.2.1.length) &&
    c.2.2.2.1.all (fun e => i.2.1.any (pairEq e)) &&
    connectivityOk i.1 i.2.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2

/-! ### Range and walk lemmas -/

private theorem eq_range_of_isRange {b : ℕ} {L : List ℕ} (h : isRange b L = true) :
    L = List.range b := by
  simp only [isRange, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨hlen, hne⟩, hzip⟩ := h
  have htl : (L.tail ++ [b]).length = L.length := by
    cases L with
    | nil => contradiction
    | cons a l => simp
  have hzipLen : (L.zip (L.tail ++ [b])).length = L.length := by
    simp [htl]
  have hstep : ∀ k (hk : k + 1 < L.length), L[k] < L[k + 1] := by
    intro k hk
    have hmem : (L.zip (L.tail ++ [b]))[k]'(by omega) ∈ L.zip (L.tail ++ [b]) :=
      List.getElem_mem _
    have hlt := hzip _ hmem
    rw [List.getElem_zip] at hlt
    have ht : (L.tail ++ [b])[k]'(by omega) = L[k + 1] := by
      rw [List.getElem_append_left (by rw [List.length_tail]; omega), List.getElem_tail]
    rwa [ht] at hlt
  have hpos : 0 < L.length := by
    cases L with
    | nil => exact absurd rfl hne
    | cons _ _ => simp
  have hlast : L[L.length - 1]'(by omega) < b := by
    have hmem : (L.zip (L.tail ++ [b]))[L.length - 1]'(by omega) ∈ L.zip (L.tail ++ [b]) :=
      List.getElem_mem _
    have hlt := hzip _ hmem
    rw [List.getElem_zip] at hlt
    have ht : (L.tail ++ [b])[L.length - 1]'(by omega) = b := by
      rw [List.getElem_append_right (by simp)]
      simp
    rwa [ht] at hlt
  have hge : ∀ k (hk : k < L.length), k ≤ L[k] := by
    intro k
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
      intro hk
      have := ih (by omega)
      have := hstep k hk
      omega
  have hle : ∀ d k (hk : k < L.length), L.length - 1 - k = d → L[k] ≤ k := by
    intro d
    induction d with
    | zero =>
      intro k hk hd
      have hk' : k = L.length - 1 := by omega
      subst hk'
      omega
    | succ d ih =>
      intro k hk hd
      have hk1 : k + 1 < L.length := by omega
      have h1 := ih (k + 1) hk1 (by omega)
      have h2 := hstep k hk1
      omega
  refine List.ext_getElem (by simp [hlen]) fun k hk _ => ?_
  have h1 := hge k hk
  have h2 := hle (L.length - 1 - k) k hk rfl
  simp [List.getElem_range]
  omega

private theorem isRange_range {b : ℕ} (hb : 0 < b) : isRange b (List.range b) = true := by
  simp only [isRange, List.length_range, decide_true, Bool.true_and, Bool.and_eq_true,
    Bool.not_eq_true', List.isEmpty_eq_false_iff, List.all_eq_true, decide_eq_true_eq]
  refine ⟨by cases b with | zero => omega | succ m => simp [List.range_succ], fun p hp => ?_⟩
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hp
  have hkb : k < b := by
    simp only [List.length_zip, List.length_range, List.length_append, List.length_tail,
      List.length_singleton, lt_min_iff] at hk
    exact hk.1
  rw [List.getElem_zip, List.getElem_range]
  by_cases hlt : k + 1 < b
  · rw [List.getElem_append_left (by simp; omega), List.getElem_tail, List.getElem_range]
    omega
  · rw [List.getElem_append_right (by simp; omega)]
    simp [hkb]

private theorem adj_of_adjIn {n : ℕ} {E' : List (ℕ × ℕ)}
    (hloop : ∀ e ∈ E', e.1 ≠ e.2) {u v : Fin n} (h : adjIn E' u.val v.val = true) :
    (Cslib.Complexity.Karp.edgeGraph n E').Adj u v := by
  simp only [adjIn, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨e, he, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := h
  · have hne : u ≠ v := fun huv => hloop e he (by rw [h1, h2, huv])
    have hm : (u.val, v.val) ∈ E' := by rwa [← h1, ← h2]
    exact ⟨hne, Or.inl hm⟩
  · have hne : u ≠ v := fun huv => hloop e he (by rw [h1, h2, huv])
    have hm : (v.val, u.val) ∈ E' := by rwa [← h1, ← h2]
    exact ⟨hne, Or.inr hm⟩

private theorem adjIn_of_adj {n : ℕ} {E' : List (ℕ × ℕ)} {u v : Fin n}
    (h : (Cslib.Complexity.Karp.edgeGraph n E').Adj u v) :
    adjIn E' u.val v.val = true := by
  change u ≠ v ∧ ((u.val, v.val) ∈ E' ∨ (v.val, u.val) ∈ E') at h
  simp only [adjIn, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  rcases h.2 with hm | hm
  · exact ⟨(u.val, v.val), hm, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨(v.val, u.val), hm, Or.inr ⟨rfl, rfl⟩⟩

private theorem edgeSet_ncard_le_length (n : ℕ) (E' : List (ℕ × ℕ)) :
    (Cslib.Complexity.Karp.edgeGraph n E').edgeSet.ncard ≤ E'.length := by
  classical
  let f : ℕ × ℕ → Option (Sym2 (Fin n)) := fun e =>
    if h : e.1 < n ∧ e.2 < n then some s(⟨e.1, h.1⟩, ⟨e.2, h.2⟩) else none
  have hsub : (Cslib.Complexity.Karp.edgeGraph n E').edgeSet ⊆
      ↑((E'.filterMap f).toFinset) := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      have hadj : (Cslib.Complexity.Karp.edgeGraph n E').Adj u v := he
      change u ≠ v ∧ ((u.val, v.val) ∈ E' ∨ (v.val, u.val) ∈ E') at hadj
      rw [Finset.mem_coe, List.mem_toFinset, List.mem_filterMap]
      rcases hadj.2 with hm | hm
      · refine ⟨(u.val, v.val), hm, ?_⟩
        simp [f, u.isLt, v.isLt]
      · refine ⟨(v.val, u.val), hm, ?_⟩
        simp [f, u.isLt, v.isLt, Sym2.eq_swap]
  calc
    (Cslib.Complexity.Karp.edgeGraph n E').edgeSet.ncard
      ≤ ((↑((E'.filterMap f).toFinset) : Set (Sym2 (Fin n)))).ncard := Set.ncard_le_ncard hsub
    _ = (E'.filterMap f).toFinset.card := Set.ncard_coe_finset _
    _ ≤ (E'.filterMap f).length := List.toFinset_card_le _
    _ ≤ E'.length := List.length_filterMap_le f E'

private def walkOfMid {n : ℕ} {E' : List (ℕ × ℕ)} (hloop : ∀ e ∈ E', e.1 ≠ e.2) (t : Fin n) :
    ∀ (a : Fin n) (l : List ℕ),
      (∀ u ∈ l, u < n) →
      ((a.val :: l).zip (l ++ [t.val])).all (fun p => adjIn E' p.1 p.2) = true →
      (Cslib.Complexity.Karp.edgeGraph n E').Walk a t
  | a, [], _, hzip =>
    SimpleGraph.Walk.cons
      (adj_of_adjIn hloop (by simpa using hzip))
      SimpleGraph.Walk.nil
  | a, u :: l, hlt, hzip =>
    have hu : u < n := hlt u (by simp)
    have hcons : adjIn E' a.val u = true ∧
        ((u :: l).zip (l ++ [t.val])).all (fun p => adjIn E' p.1 p.2) = true := by
      simpa using hzip
    SimpleGraph.Walk.cons
      (adj_of_adjIn hloop hcons.1)
      (walkOfMid hloop t ⟨u, hu⟩ l (fun x hx => hlt x (by simp [hx])) hcons.2)

private theorem mem_support_walkOfMid {n : ℕ} {E' : List (ℕ × ℕ)} (hloop : ∀ e ∈ E', e.1 ≠ e.2)
    (t : Fin n) : ∀ (a : Fin n) (l : List ℕ) (hlt : ∀ u ∈ l, u < n)
      (hzip : ((a.val :: l).zip (l ++ [t.val])).all (fun p => adjIn E' p.1 p.2) = true)
      (z : Fin n),
      z ∈ (walkOfMid hloop t a l hlt hzip).support → z = a ∨ z = t ∨ z.val ∈ l
  | a, [], _, _, z, hz => by
    simp only [walkOfMid, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
      List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  | a, u :: l, hlt, hzip, z, hz => by
    simp only [walkOfMid, SimpleGraph.Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact Or.inl rfl
    · rcases mem_support_walkOfMid hloop t ⟨u, hlt u (by simp)⟩ l _ _ z hz with rfl | rfl | hm
      · exact Or.inr (Or.inr (by simp))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (by simp [hm]))

private theorem not_mem_edges_walkOfMid {n : ℕ} {E' : List (ℕ × ℕ)} (hloop : ∀ e ∈ E', e.1 ≠ e.2)
    {s t : Fin n} (hst : s ≠ t) :
    ∀ (a : Fin n) (l : List ℕ) (hlt : ∀ u ∈ l, u < n)
      (hzip : ((a.val :: l).zip (l ++ [t.val])).all (fun p => adjIn E' p.1 p.2) = true),
      (∀ u ∈ l, u ≠ s.val ∧ u ≠ t.val) → (a = s → l ≠ []) →
      s(s, t) ∉ (walkOfMid hloop t a l hlt hzip).edges
  | a, [], _, _, _, hne => by
    have has : a ≠ s := fun h => hne h rfl
    simp only [walkOfMid, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil,
      List.mem_singleton, Sym2.eq_iff]
    rintro (⟨h1, -⟩ | ⟨h1, -⟩)
    · exact has h1.symm
    · exact hst h1
  | a, u :: l, hlt, hzip, havoid, _ => by
    have hu := havoid u (by simp)
    have hus : (⟨u, hlt u (by simp)⟩ : Fin n) ≠ s := fun h => hu.1 (congrArg Fin.val h)
    have hut : (⟨u, hlt u (by simp)⟩ : Fin n) ≠ t := fun h => hu.2 (congrArg Fin.val h)
    simp only [walkOfMid, SimpleGraph.Walk.edges_cons, List.mem_cons, not_or]
    refine ⟨?_, not_mem_edges_walkOfMid hloop hst ⟨u, hlt u (by simp)⟩ l _ _
      (fun x hx => havoid x (by simp [hx])) (fun h => (hus h).elim)⟩
    intro heq
    rcases Sym2.eq_iff.mp heq with ⟨-, h2⟩ | ⟨h1, -⟩
    · exact hut h2.symm
    · exact hus h1.symm

private theorem walk_support_eq_cons_append {n : ℕ} {H : SimpleGraph (Fin n)} {a b : Fin n}
    (w : H.Walk a b) (hne : a ≠ b) :
    w.support = a :: w.support.tail.dropLast ++ [b] := by
  have htail : w.support.tail ≠ [] := by
    cases w with
    | nil => exact absurd rfl hne
    | cons _ w' => simp [SimpleGraph.Walk.support_ne_nil]
  have h1 : w.support = a :: w.support.tail := by
    simp
  have h2 : w.support.tail = w.support.tail.dropLast ++ [b] := by
    simpa [List.getLast_tail htail, SimpleGraph.Walk.getLast_support] using
      (List.dropLast_append_getLast htail).symm
  calc
    w.support = a :: w.support.tail := h1
    _ = a :: (w.support.tail.dropLast ++ [b]) := congrArg (a :: ·) h2
    _ = a :: w.support.tail.dropLast ++ [b] := rfl

private theorem zip_adjIn_of_walk {n : ℕ} {H : SimpleGraph (Fin n)} {E' : List (ℕ × ℕ)}
    (hadj : ∀ u v : Fin n, H.Adj u v → adjIn E' u.val v.val = true)
    {a b : Fin n} (w : H.Walk a b) (hne : a ≠ b) :
    ((a.val :: w.support.tail.dropLast.map Fin.val).zip
      (w.support.tail.dropLast.map Fin.val ++ [b.val])).all
        (fun p => adjIn E' p.1 p.2) = true := by
  have heq : w.support = a :: w.support.tail.dropLast ++ [b] :=
    walk_support_eq_cons_append w hne
  have hchain : List.IsChain H.Adj w.support := w.isChain_adj_support
  rw [heq] at hchain
  have hzip : ∀ (x : Fin n) (ys : List (Fin n)) (z : Fin n),
      List.IsChain H.Adj (x :: ys ++ [z]) →
      ((x.val :: ys.map Fin.val).zip (ys.map Fin.val ++ [z.val])).all
        (fun p => adjIn E' p.1 p.2) = true := by
    intro x ys
    induction ys generalizing x with
    | nil =>
      intro z hc
      have h1 : H.Adj x z := by simpa using hc
      simpa using hadj x z h1
    | cons y ys ih =>
      intro z hc
      simp only [List.cons_append] at hc
      rw [List.isChain_cons_cons] at hc
      simp only [List.map_cons, List.cons_append, List.zip_cons_cons, List.all_cons,
        Bool.and_eq_true]
      exact ⟨hadj x y hc.1, ih y z hc.2⟩
  exact hzip a w.support.tail.dropLast b hchain

/-! ### Soundness and completeness of `check` -/

private theorem check_sound {i : MinimumKConnectedSubgraphInstance} {c : Certificate}
    (h : check i c = true) : WellFormed i ∧ MinimumKConnectedSubgraphFeasible i := by
  classical
  obtain ⟨n, es, K, B⟩ := i
  obtain ⟨m, I, V, E', P⟩ := c
  simp only [check, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    List.all_eq_true, List.any_eq_true] at h
  obtain ⟨⟨⟨⟨hwf, hVrange⟩, hE'len⟩, hE'sub⟩, hconn⟩ := h
  simp only [wellFormedOk, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not, List.all_eq_true, Bool.or_eq_true] at hwf
  obtain ⟨⟨⟨⟨⟨⟨⟨hKpos, hKn⟩, hBpos⟩, hBm⟩, hm⟩, hIrange⟩, hnodup⟩, hedges⟩ := hwf
  have hIeq : I = List.range m := eq_range_of_isRange hIrange
  have hVeq : V = List.range n := eq_range_of_isRange hVrange
  have hEsNodup : es.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨a, ha⟩ ⟨b, hb⟩ hab
    ext
    have haI : a ∈ I := by rw [hIeq, List.mem_range]; omega
    have hbI : b ∈ I := by rw [hIeq, List.mem_range]; omega
    rcases hnodup a haI with hna | hstep
    · exact absurd ha hna
    · rcases hstep b hbI with (hnb | heq) | hne
      · exact absurd hb hnb
      · exact heq
      · exfalso
        change es[a] = es[b] at hab
        rw [List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hb, hab] at hne
        simp [pairEq] at hne
  have hEsProps : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ es := by
    intro e he
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hedges e he
    refine ⟨h1, h2, h3, fun hrev => ?_⟩
    have := (List.any_eq_false.mp h4) (e.2, e.1) hrev
    simp at this
  have hWF : WellFormed (n, es, K, B) :=
    ⟨⟨hEsNodup, hEsProps⟩, hKpos, Nat.le_of_not_lt hKn, hBpos, hm ▸ Nat.le_of_not_lt hBm⟩
  have hE'mem : ∀ e ∈ E', e ∈ es := by
    intro e he
    obtain ⟨f, hf, heq⟩ := hE'sub e he
    simp only [pairEq, Bool.and_eq_true, decide_eq_true_eq] at heq
    have : e = f := Prod.ext heq.1 heq.2
    exact this ▸ hf
  have hloop : ∀ e ∈ E', e.1 ≠ e.2 := fun e he => (hEsProps e (hE'mem e he)).2.2.1
  let H : SimpleGraph (Fin n) := Cslib.Complexity.Karp.edgeGraph n E'
  have hHle : H ≤ Graph (n, es, K, B) := by
    intro u v huv
    change u ≠ v ∧ ((u.val, v.val) ∈ E' ∨ (v.val, u.val) ∈ E') at huv
    exact ⟨huv.1, huv.2.imp (hE'mem _) (hE'mem _)⟩
  have hHcard : H.edgeSet.ncard ≤ B :=
    (edgeSet_ncard_le_length n E').trans (Nat.le_of_not_lt hE'len)
  have h2n : 2 ≤ n := by
    have hpos : 0 < es.length := by omega
    obtain ⟨e, he⟩ := List.exists_mem_of_length_pos hpos
    obtain ⟨h1, h2, h3, -⟩ := hEsProps e he
    omega
  have : Nontrivial (Fin n) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_fin]; omega)
  refine ⟨hWF, H, hHle, hHcard, ?_⟩
  by_cases hKeq : K = n
  · simp only [connectivityOk, hKeq, decide_true, ite_true, List.all_eq_true, Bool.or_eq_true,
      decide_eq_true_eq] at hconn
    intro S hS
    dsimp only at hS
    have hne : ((S : Set (Fin n))ᶜ).Nonempty := by
      have hc : (Sᶜ : Finset (Fin n)).Nonempty :=
        Finset.card_pos.mp (by rw [Finset.card_compl, Fintype.card_fin]; omega)
      obtain ⟨x, hx⟩ := hc
      exact ⟨x, Finset.mem_compl.mp hx⟩
    have : Nonempty ((S : Set (Fin n))ᶜ : Set (Fin n)) := ⟨⟨hne.choose, hne.choose_spec⟩⟩
    refine ⟨fun u v => ?_⟩
    by_cases huv : u = v
    · exact huv ▸ SimpleGraph.Reachable.rfl
    · have hval : u.val.val ≠ v.val.val := fun h => huv (Subtype.ext (Fin.ext h))
      have huV : u.val.val ∈ V := by rw [hVeq, List.mem_range]; exact u.val.isLt
      have hvV : v.val.val ∈ V := by rw [hVeq, List.mem_range]; exact v.val.isLt
      have hadj : adjIn E' u.val.val v.val.val = true := (hconn _ huV _ hvV).resolve_left hval
      exact SimpleGraph.Adj.reachable (adj_of_adjIn hloop hadj)
  · have hKlt : K < n := lt_of_le_of_ne (Nat.le_of_not_lt hKn) hKeq
    simp only [connectivityOk, hKeq, decide_false, Bool.false_eq_true, ite_false,
      List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true,
      Bool.and_eq_true] at hconn
    have hvc : H.IsVertexConnected K := by
      rw [SimpleGraph.isVertexConnected_iff_independent_paths]
      intro s t hst
      have hsV : s.val ∈ V := by rw [hVeq, List.mem_range]; exact s.isLt
      have htV : t.val ∈ V := by rw [hVeq, List.mem_range]; exact t.isLt
      obtain ⟨⟨s', t', qs⟩, -, ⟨rfl, rfl⟩, hpok⟩ :=
        (hconn s.val hsV t.val htV).resolve_left (fun h => hst (Fin.ext h))
      simp only [pathsOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
        Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hpok
      obtain ⟨⟨hqslen, hqpaths⟩, hqdisj⟩ := hpok
      have hmid : ∀ r : Fin K, pathOk n E' s.val t.val (qs[r.val]'(by omega)) = true :=
        fun r => hqpaths _ (List.getElem_mem _)
      have hwalk_lt : ∀ r : Fin K, ∀ u ∈ qs[r.val]'(by omega), u < n := fun r u hu => by
        have hp := hmid r
        simp only [pathOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hp
        exact (hp.1 u hu).1.1
      have hwalk_zip : ∀ r : Fin K,
          ((s.val :: qs[r.val]'(by omega)).zip (qs[r.val]'(by omega) ++ [t.val])).all
            (fun p => adjIn E' p.1 p.2) = true := fun r => by
        have hp := hmid r
        simp only [pathOk, Bool.and_eq_true] at hp
        exact hp.2
      let hwalk : Fin K → H.Walk s t := fun r =>
        walkOfMid hloop t s (qs[r.val]'(by omega)) (hwalk_lt r) (hwalk_zip r)
      let Pfun : Fin K → H.Path s t := fun r => (hwalk r).toPath
      have hdisj : ∀ r₁ r₂ : Fin K, r₁ ≠ r₂ →
          pathsDisjoint (qs[r₁.val]'(by omega)) (qs[r₂.val]'(by omega)) = true := by
        intro r₁ r₂ hne
        have hr₁V : r₁.val ∈ V := by rw [hVeq, List.mem_range]; omega
        have hr₂V : r₂.val ∈ V := by rw [hVeq, List.mem_range]; omega
        rcases hqdisj r₁.val hr₁V with (h | h) | h1
        · exact absurd r₁.isLt h
        · exact absurd (by omega : r₁.val < qs.length) h
        · rcases h1 r₂.val hr₂V with ((h | h) | h) | h2
          · exact absurd r₂.isLt h
          · exact absurd (by omega : r₂.val < qs.length) h
          · exact absurd (Fin.ext h) hne
          · rwa [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at h2
      have hindep : IsInternallyVertexDisjointSTPaths Pfun := by
        intro r₁ r₂ hne z hz₁ hz₂
        by_contra hzt
        push Not at hzt
        have hsub₁ := SimpleGraph.Walk.support_toPath_subset_support (hwalk r₁) hz₁
        have hsub₂ := SimpleGraph.Walk.support_toPath_subset_support (hwalk r₂) hz₂
        have hm₁ : z.val ∈ qs[r₁.val]'(by omega) :=
          ((mem_support_walkOfMid hloop t s _ _ _ z hsub₁).resolve_left hzt.1).resolve_left hzt.2
        have hm₂ : z.val ∈ qs[r₂.val]'(by omega) :=
          ((mem_support_walkOfMid hloop t s _ _ _ z hsub₂).resolve_left hzt.1).resolve_left hzt.2
        have hd := hdisj r₁ r₂ hne
        simp only [pathsDisjoint, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
          decide_eq_false_iff_not] at hd
        exact hd.2 z.val hm₁ z.val hm₂ rfl
      have hinj : Function.Injective Pfun := by
        intro r₁ r₂ heq
        by_contra hne
        let p := Pfun r₁
        have hp_len : p.val.length ≠ 0 := by
          intro h0
          exact hst (SimpleGraph.Walk.eq_of_length_eq_zero h0)
        by_cases h1 : p.val.length = 1
        · have hedge : s(s, t) ∈ p.val.edges := by
            cases hw : p.val with
            | nil => simp [hw] at hp_len
            | cons hadj w' =>
              cases w' with
              | nil => simp
              | cons _ _ => simp [hw] at h1
          have he₁ : s(s, t) ∈ (hwalk r₁).edges :=
            SimpleGraph.Walk.edges_toPath_subset_edges (hwalk r₁) hedge
          have hedge₂ : s(s, t) ∈ (Pfun r₂).val.edges := heq ▸ hedge
          have he₂ : s(s, t) ∈ (hwalk r₂).edges :=
            SimpleGraph.Walk.edges_toPath_subset_edges (hwalk r₂) hedge₂
          have hnil₁ : qs[r₁.val]'(by omega) = [] := by
            by_contra hnn
            have hp₁ := hmid r₁
            simp only [pathOk, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
              decide_eq_true_eq, decide_eq_false_iff_not] at hp₁
            exact not_mem_edges_walkOfMid hloop hst s (qs[r₁.val]'(by omega)) _ _
              (fun u hu => ⟨(hp₁.1 u hu).1.2, (hp₁.1 u hu).2⟩) (fun _ => hnn) he₁
          have hnil₂ : qs[r₂.val]'(by omega) = [] := by
            by_contra hnn
            have hp₂ := hmid r₂
            simp only [pathOk, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
              decide_eq_true_eq, decide_eq_false_iff_not] at hp₂
            exact not_mem_edges_walkOfMid hloop hst s (qs[r₂.val]'(by omega)) _ _
              (fun u hu => ⟨(hp₂.1 u hu).1.2, (hp₂.1 u hu).2⟩) (fun _ => hnn) he₂
          have hd := hdisj r₁ r₂ hne
          simp [pathsDisjoint, hnil₁, hnil₂] at hd
        · have hsnd_mem : p.val.snd ∈ p.val.support := p.val.getVert_mem_support 1
          have hsnd_ne_s : p.val.snd ≠ s :=
            (p.val.adj_snd (SimpleGraph.Walk.not_nil_of_ne hst)).ne.symm
          have hsnd_ne_t : p.val.snd ≠ t := by
            intro ht
            obtain ⟨w, hsw, q, hpw⟩ := p.val.exists_eq_cons_of_ne hst
            rw [hpw, SimpleGraph.Walk.snd_cons] at ht
            subst ht
            have hp' := p.property
            rw [hpw, SimpleGraph.Walk.cons_isPath_iff] at hp'
            have hnil := (SimpleGraph.Walk.isPath_iff_nil.mp hp'.1).eq_nil
            rw [hpw, hnil] at h1
            exact h1 rfl
          rcases hindep r₁ r₂ hne p.val.snd hsnd_mem (heq ▸ hsnd_mem) with hs | ht
          · exact hsnd_ne_s hs
          · exact hsnd_ne_t ht
      exact ⟨⟨Pfun, hinj⟩, hindep⟩
    exact fun S hS => hvc.connected_induce_compl S hS

private theorem check_complete {i : MinimumKConnectedSubgraphInstance} (hw : WellFormed i)
    (hf : MinimumKConnectedSubgraphFeasible i) :
    ∃ c : Certificate, check i c = true ∧
      c.1 = i.2.1.length ∧
      c.2.1 = List.range i.2.1.length ∧
      c.2.2.1 = List.range i.1 ∧
      c.2.2.2.1.length ≤ i.2.1.length ∧
      (∀ e ∈ c.2.2.2.1, e.1 < i.1 ∧ e.2 < i.1) ∧
      c.2.2.2.2.length ≤ i.1 * i.1 ∧
      (∀ entry ∈ c.2.2.2.2, entry.1 < i.1 ∧ entry.2.1 < i.1 ∧
        entry.2.2.length ≤ i.1 ∧
        ∀ mid ∈ entry.2.2, mid.length ≤ i.1 ∧ ∀ u ∈ mid, u < i.1) := by
  classical
  obtain ⟨n, es, K, B⟩ := i
  obtain ⟨⟨hEsNodup, hEsProps⟩, hKpos, hKn, hBpos, hBes⟩ := hw
  obtain ⟨H, hHle, hHcard, hHconn⟩ := hf
  dsimp only at hEsNodup hEsProps hKpos hKn hBpos hBes hHcard hHconn
  have hmpos : 0 < es.length := by omega
  have h2n : 2 ≤ n := by
    obtain ⟨e, he⟩ := List.exists_mem_of_length_pos hmpos
    obtain ⟨h1, h2, h3, -⟩ := hEsProps e he
    omega
  have : Nontrivial (Fin n) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_fin]; omega)
  let E' : List (ℕ × ℕ) := es.filter fun e =>
    decide (∃ hu : e.1 < n, ∃ hv : e.2 < n, H.Adj ⟨e.1, hu⟩ ⟨e.2, hv⟩)
  have hE'sub : ∀ e ∈ E', e ∈ es := fun e he => (List.mem_filter.mp he).1
  have hE'len_es : E'.length ≤ es.length := List.length_filter_le _ _
  have hH_eq : Cslib.Complexity.Karp.edgeGraph n E' = H := by
    ext u v
    constructor
    · intro hadj
      change u ≠ v ∧ ((u.val, v.val) ∈ E' ∨ (v.val, u.val) ∈ E') at hadj
      rcases hadj.2 with hm | hm
      · simp only [E', List.mem_filter, decide_eq_true_eq] at hm
        obtain ⟨-, _, _, h'⟩ := hm
        exact h'
      · simp only [E', List.mem_filter, decide_eq_true_eq] at hm
        obtain ⟨-, _, _, h'⟩ := hm
        exact h'.symm
    · intro hadj
      have hG : (Graph (n, es, K, B)).Adj u v := hHle hadj
      change u ≠ v ∧ ((u.val, v.val) ∈ es ∨ (v.val, u.val) ∈ es) at hG
      refine ⟨hG.1, ?_⟩
      rcases hG.2 with hm | hm
      · exact Or.inl (List.mem_filter.mpr ⟨hm, decide_eq_true ⟨u.isLt, v.isLt, hadj⟩⟩)
      · exact Or.inr (List.mem_filter.mpr ⟨hm, decide_eq_true ⟨v.isLt, u.isLt, hadj.symm⟩⟩)
  have hE'len_B : E'.length ≤ B := by
    let g : ℕ × ℕ → Sym2 (Fin n) := fun e =>
      if h : e.1 < n ∧ e.2 < n then s(⟨e.1, h.1⟩, ⟨e.2, h.2⟩)
      else s(⟨0, by omega⟩, ⟨0, by omega⟩)
    have hE'nodup : E'.Nodup := hEsNodup.filter _
    have hginj : Set.InjOn g {e | e ∈ E'} := by
      intro e₁ he₁ e₂ he₂ hge
      have h1 := hEsProps e₁ (hE'sub e₁ he₁)
      have h2 := hEsProps e₂ (hE'sub e₂ he₂)
      simp only [g, h1.1, h1.2.1, h2.1, h2.2.1, and_self, ↓reduceDIte, Sym2.eq_iff,
        Fin.mk.injEq] at hge
      rcases hge with ⟨h11, h12⟩ | ⟨h11, h12⟩
      · exact Prod.ext h11 h12
      · have he2 : e₂ = (e₁.2, e₁.1) := Prod.ext h12.symm h11.symm
        exact absurd (he2 ▸ hE'sub e₂ he₂) h1.2.2.2
    have hmapNodup : (E'.map g).Nodup := List.Nodup.map_on hginj hE'nodup
    have hsub : (↑(E'.map g).toFinset : Set (Sym2 (Fin n))) ⊆ H.edgeSet := by
      intro x hx
      rw [Finset.mem_coe, List.mem_toFinset, List.mem_map] at hx
      obtain ⟨e, he, rfl⟩ := hx
      obtain ⟨hes, hp⟩ := List.mem_filter.mp he
      simp only [decide_eq_true_eq] at hp
      obtain ⟨hu, hv, hadj⟩ := hp
      simpa [g, hu, hv] using hadj
    calc
      E'.length = (E'.map g).length := (List.length_map _).symm
      _ = (E'.map g).toFinset.card := (List.toFinset_card_of_nodup hmapNodup).symm
      _ = (↑(E'.map g).toFinset : Set (Sym2 (Fin n))).ncard := (Set.ncard_coe_finset _).symm
      _ ≤ H.edgeSet.ncard := Set.ncard_le_ncard hsub
      _ ≤ B := hHcard
  have hwfOk : wellFormedOk (n, es, K, B) es.length (List.range es.length) = true := by
    simp only [wellFormedOk, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      decide_eq_false_iff_not, List.all_eq_true, Bool.or_eq_true, List.mem_range]
    refine ⟨⟨⟨⟨⟨⟨⟨hKpos, not_lt.mpr hKn⟩, hBpos⟩, not_lt.mpr hBes⟩, True.intro⟩,
      isRange_range hmpos⟩, ?_⟩, ?_⟩
    · intro a ha
      refine Or.inr fun b hb => ?_
      by_cases hab : a = b
      · exact Or.inl (Or.inr hab)
      · refine Or.inr ?_
        rw [List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hb]
        refine Bool.eq_false_iff.mpr fun hpe => ?_
        simp only [pairEq, Bool.and_eq_true, decide_eq_true_eq] at hpe
        exact hab (congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hEsNodup)
          (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) (Prod.ext hpe.1 hpe.2)))
    · intro e he
      obtain ⟨h1, h2, h3, h4⟩ := hEsProps e he
      refine ⟨⟨⟨h1, h2⟩, h3⟩, List.any_eq_false.mpr fun f hf h' => ?_⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h'
      have : f = (e.2, e.1) := Prod.ext h'.1 h'.2
      exact h4 (this ▸ hf)
  have hcheckBase : ∀ P,
      connectivityOk n K (List.range n) E' P = true →
      check (n, es, K, B) (es.length, List.range es.length, List.range n, E', P) = true := by
    intro P hP
    simp only [check, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      List.all_eq_true, List.any_eq_true]
    refine ⟨⟨⟨⟨hwfOk, isRange_range (by omega)⟩, not_lt.mpr hE'len_B⟩, fun e he => ?_⟩, hP⟩
    exact ⟨e, hE'sub e he, by simp [pairEq]⟩
  by_cases hKeq : K = n
  · refine ⟨(es.length, List.range es.length, List.range n, E', []),
      hcheckBase [] ?_, rfl, rfl, rfl, hE'len_es,
      fun e he => ⟨(hEsProps e (hE'sub e he)).1, (hEsProps e (hE'sub e he)).2.1⟩,
      by simp, by simp⟩
    simp only [connectivityOk, hKeq, decide_true, ite_true, List.all_eq_true, Bool.or_eq_true,
      decide_eq_true_eq, List.mem_range]
    intro u hu v hv
    by_cases huv : u = v
    · exact Or.inl huv
    · refine Or.inr ?_
      have hne : (⟨u, hu⟩ : Fin n) ≠ ⟨v, hv⟩ := fun h => huv (Fin.mk.inj h)
      let S : Finset (Fin n) := (Finset.univ.erase ⟨u, hu⟩).erase ⟨v, hv⟩
      have hScard : S.card < K := by
        have h1 : (Finset.univ.erase (⟨u, hu⟩ : Fin n)).card = n - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        have h2 : (⟨v, hv⟩ : Fin n) ∈ Finset.univ.erase ⟨u, hu⟩ :=
          Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
        rw [show S.card = _ from Finset.card_erase_of_mem h2, h1]
        omega
      have hc := hHconn S hScard
      let U : Set (Fin n) := (S : Set (Fin n))ᶜ
      have huS : (⟨u, hu⟩ : Fin n) ∈ U := by simp [U, S]
      have hvS : (⟨v, hv⟩ : Fin n) ∈ U := by simp [U, S]
      obtain ⟨w⟩ := hc.preconnected ⟨⟨u, hu⟩, huS⟩ ⟨⟨v, hv⟩, hvS⟩
      have hwne : (⟨⟨u, hu⟩, huS⟩ : U) ≠ ⟨⟨v, hv⟩, hvS⟩ :=
        fun h => hne (congrArg Subtype.val h)
      have hadj : H.Adj ⟨u, hu⟩ w.snd.val :=
        SimpleGraph.induce_adj.mp (w.adj_snd (SimpleGraph.Walk.not_nil_of_ne hwne))
      have hws : w.snd.val = ⟨u, hu⟩ ∨ w.snd.val = ⟨v, hv⟩ := by
        have hm := w.snd.property
        simp only [S, Set.mem_compl_iff, Finset.mem_coe, Finset.mem_erase, Finset.mem_univ,
          and_true, not_and, not_not] at hm
        by_cases h1 : w.snd.val = ⟨v, hv⟩
        · exact Or.inr h1
        · exact Or.inl (hm h1)
      have hwt : w.snd.val = ⟨v, hv⟩ := hws.resolve_left (hadj.ne.symm)
      rw [hwt] at hadj
      rw [← hH_eq] at hadj
      exact adjIn_of_adj hadj
  · have hKlt : K < n := lt_of_le_of_ne hKn hKeq
    have hvc : H.IsVertexConnected K := ⟨by simpa using hKlt, hHconn⟩
    have hmenger := SimpleGraph.isVertexConnected_iff_independent_paths.mp hvc
    let entryOf (s t : ℕ) : Option (ℕ × ℕ × List (List ℕ)) :=
      if h : s < n ∧ t < n ∧ s ≠ t then
        let s' : Fin n := ⟨s, h.1⟩
        let t' : Fin n := ⟨t, h.2.1⟩
        let hst : s' ≠ t' := fun heq => h.2.2 (congrArg Fin.val heq)
        let Q := Classical.choose (hmenger s' t' hst)
        some (s, t, (List.finRange K).map fun r => (Q r).val.support.tail.dropLast.map Fin.val)
      else none
    let P : List (ℕ × ℕ × List (List ℕ)) :=
      (List.range n).flatMap fun s => (List.range n).filterMap (entryOf s)
    refine ⟨(es.length, List.range es.length, List.range n, E', P),
      hcheckBase P ?_, rfl, rfl, rfl, hE'len_es,
      fun e he => ⟨(hEsProps e (hE'sub e he)).1, (hEsProps e (hE'sub e he)).2.1⟩, ?_, ?_⟩
    · simp only [connectivityOk, hKeq, decide_false, Bool.false_eq_true, ite_false,
        List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true,
        Bool.and_eq_true, List.mem_range]
      intro s hs t ht
      by_cases hst_nat : s = t
      · exact Or.inl hst_nat
      · refine Or.inr ?_
        let s' : Fin n := ⟨s, hs⟩
        let t' : Fin n := ⟨t, ht⟩
        have hst : s' ≠ t' := fun h => hst_nat (congrArg Fin.val h)
        let Q := Classical.choose (hmenger s' t' hst)
        have hQ : IsInternallyVertexDisjointSTPaths Q :=
          Classical.choose_spec (hmenger s' t' hst)
        let qs : List (List ℕ) :=
          (List.finRange K).map fun r => (Q r).val.support.tail.dropLast.map Fin.val
        have hmemP : (s, t, qs) ∈ P := by
          simp only [P, List.mem_flatMap, List.mem_range, List.mem_filterMap]
          refine ⟨s, hs, t, ht, ?_⟩
          simp [entryOf, hs, ht, hst_nat, qs, Q, s', t']
        refine ⟨(s, t, qs), hmemP, ⟨rfl, rfl⟩, ?_⟩
        simp only [pathsOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
          Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, List.mem_range]
        refine ⟨⟨by simp [qs], ?_⟩, ?_⟩
        · intro mid hmid
          simp only [qs, List.mem_map, List.mem_finRange, true_and] at hmid
          obtain ⟨r, rfl⟩ := hmid
          have hsup_eq : (Q r).val.support =
              s' :: (Q r).val.support.tail.dropLast ++ [t'] :=
            walk_support_eq_cons_append (Q r).val hst
          have hnodup : (Q r).val.support.Nodup := (Q r).property.support_nodup
          rw [hsup_eq, List.cons_append] at hnodup
          simp only [pathOk, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
            decide_eq_true_eq, decide_eq_false_iff_not]
          refine ⟨fun u hu => ?_, ?_⟩
          · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
            have hvs : v ≠ s' := by
              intro h
              subst h
              rw [List.nodup_cons] at hnodup
              exact hnodup.1 (by simp [hv])
            have hvt : v ≠ t' := by
              intro h
              subst h
              rw [List.nodup_cons, List.nodup_append] at hnodup
              exact hnodup.2.2.2 t' hv t' (by simp) rfl
            exact ⟨⟨v.isLt, fun h => hvs (Fin.ext h)⟩, fun h => hvt (Fin.ext h)⟩
          · exact List.all_eq_true.mp (zip_adjIn_of_walk (fun u v huv =>
              adjIn_of_adj (hH_eq.symm ▸ huv)) (Q r).val hst)
        · intro a ha
          by_cases haK : a < K
          · refine Or.inr fun b hb => ?_
            by_cases hbK : b < K
            · by_cases hab : a = b
              · exact Or.inl (Or.inr hab)
              · refine Or.inr ?_
                have haq : a < qs.length := by simp [qs, haK]
                have hbq : b < qs.length := by simp [qs, hbK]
                rw [List.getD_eq_getElem _ _ haq, List.getD_eq_getElem _ _ hbq]
                simp only [qs, List.getElem_map, List.getElem_finRange, Fin.cast_mk]
                let ra : Fin K := ⟨a, haK⟩
                let rb : Fin K := ⟨b, hbK⟩
                have hrab : ra ≠ rb := fun h => hab (Fin.mk.inj h)
                have hsup_eq : ∀ r : Fin K,
                    (Q r).val.support = s' :: (Q r).val.support.tail.dropLast ++ [t'] :=
                  fun r => walk_support_eq_cons_append (Q r).val hst
                simp only [pathsDisjoint, Bool.and_eq_true, Bool.not_eq_true',
                  Bool.and_eq_false_iff, List.isEmpty_eq_false_iff, List.all_eq_true,
                  decide_eq_false_iff_not, List.mem_map]
                refine ⟨?_, ?_⟩
                · by_contra hboth
                  push Not at hboth
                  simp only [List.map_eq_nil_iff] at hboth
                  have hse : (Q ra).val.support = (Q rb).val.support := by
                    rw [hsup_eq ra, hsup_eq rb, hboth.1, hboth.2]
                  exact hrab (Q.injective (Subtype.ext (SimpleGraph.Walk.support_injective hse)))
                · rintro u ⟨x, hx, rfl⟩ v ⟨y, hy, rfl⟩ hxy
                  have hxy' : x = y := Fin.ext hxy
                  subst hxy'
                  have hmem_a : x ∈ (Q ra).val.support := by rw [hsup_eq ra]; simp [ra, hx]
                  have hmem_b : x ∈ (Q rb).val.support := by rw [hsup_eq rb]; simp [rb, hy]
                  have hnd := (Q ra).property.support_nodup
                  rw [hsup_eq ra, List.cons_append, List.nodup_cons, List.nodup_append] at hnd
                  rcases hQ ra rb hrab x hmem_a hmem_b with rfl | rfl
                  · exact hnd.1 (by simp [ra, hx])
                  · exact hnd.2.2.2 t' (by simpa [ra] using hx) t' (by simp) rfl
            · exact Or.inl (Or.inl (Or.inl hbK))
          · exact Or.inl (Or.inl haK)
    · have hflat : P.length ≤ (List.range n).length * n := by
        have hsub : ∀ s ∈ List.range n, ((List.range n).filterMap (entryOf s)).length ≤ n :=
          fun s _ => (List.length_filterMap_le _ _).trans (by simp)
        calc
          P.length = ((List.range n).map fun s =>
              ((List.range n).filterMap (entryOf s)).length).sum := List.length_flatMap
          _ ≤ ((List.range n).map fun _ => n).sum :=
            List.sum_le_sum fun s hs => hsub s hs
          _ = (List.range n).length * n := by simp
      simpa using hflat
    · intro entry hentry
      simp only [P, List.mem_flatMap, List.mem_range, List.mem_filterMap] at hentry
      obtain ⟨s, hs, t, ht, he⟩ := hentry
      by_cases hst_nat : s = t
      · simp [entryOf, ht, hst_nat] at he
      · simp only [entryOf, hs, ht, hst_nat, ne_eq, not_false_eq_true, and_self, ↓reduceDIte,
          Option.some.injEq] at he
        subst he
        refine ⟨hs, ht, by simp [hKlt.le], ?_⟩
        intro mid hmid
        simp only [List.mem_map, List.mem_finRange, true_and] at hmid
        obtain ⟨r, rfl⟩ := hmid
        have hnd := (Classical.choose (hmenger ⟨s, hs⟩ ⟨t, ht⟩
          (fun h => hst_nat (congrArg Fin.val h))) r).property.support_nodup
        have hcard_le : (Classical.choose (hmenger ⟨s, hs⟩ ⟨t, ht⟩
            (fun h => hst_nat (congrArg Fin.val h))) r).val.support.length ≤ n := by
          have := hnd.length_le_card
          simpa using this
        refine ⟨?_, fun u hu => by obtain ⟨v, -, rfl⟩ := List.mem_map.mp hu; exact v.isLt⟩
        calc
          ((Classical.choose (hmenger ⟨s, hs⟩ ⟨t, ht⟩
              (fun h => hst_nat (congrArg Fin.val h))) r).val.support.tail.dropLast.map
              Fin.val).length
            ≤ (Classical.choose (hmenger ⟨s, hs⟩ ⟨t, ht⟩
              (fun h => hst_nat (congrArg Fin.val h))) r).val.support.length := by
                simp; omega
          _ ≤ n := hcard_le

/-! ### The check on raw bit strings -/

private def pairEqRaw (a b : List Bool) : Bool :=
  decide (decodeNat (firstFrame a) = decodeNat (firstFrame b)) &&
    decide (decodeNat (afterFrame a) = decodeNat (afterFrame b))

private def edgeMatchesRaw (uv e : List Bool) : Bool :=
  (decide (decodeNat (firstFrame e) = decodeNat (firstFrame uv)) &&
    decide (decodeNat (afterFrame e) = decodeNat (afterFrame uv))) ||
  (decide (decodeNat (firstFrame e) = decodeNat (afterFrame uv)) &&
    decide (decodeNat (afterFrame e) = decodeNat (firstFrame uv)))

private def adjInRaw (E' u v : List Bool) : Bool :=
  anyF edgeMatchesRaw (delimit u ++ v) E'

private def isRangeRaw (b L : List Bool) : Bool :=
  frameCountEq b L && !L.isEmpty &&
    all2 (fun _ x y => decide (decodeNat x < decodeNat y)) [] L (afterFrame L ++ delimit b)

private def pathOkRaw (c mid : List Bool) : Bool :=
  let N := firstFrame c
  let E' := firstFrame (afterFrame c)
  let s := firstFrame (afterFrame (afterFrame c))
  let t := afterFrame (afterFrame (afterFrame c))
  allF (fun c' u => decide (decodeNat u < decodeNat (firstFrame c')) &&
      !decide (decodeNat u = decodeNat (firstFrame (afterFrame c'))) &&
      !decide (decodeNat u = decodeNat (afterFrame (afterFrame c'))))
    (delimit N ++ (delimit s ++ t)) mid &&
  all2 adjInRaw E' (delimit s ++ mid) (mid ++ delimit t)

private def pathsDisjointRaw (p q : List Bool) : Bool :=
  !(p.isEmpty && q.isEmpty) &&
    allF (fun q u => allF (fun u v => !decide (decodeNat u = decodeNat v)) u q) q p

private def pathsOkRaw (c qs : List Bool) : Bool :=
  let N := firstFrame c
  let r1 := afterFrame c
  let K := firstFrame r1
  let r2 := afterFrame r1
  let V := firstFrame r2
  let r3 := afterFrame r2
  let E' := firstFrame r3
  let r4 := afterFrame r3
  let s := firstFrame r4
  let t := afterFrame r4
  frameCountEq K qs &&
    allF pathOkRaw (delimit N ++ (delimit E' ++ (delimit s ++ t))) qs &&
    allF (fun c₁ i =>
      !decide (decodeNat i < decodeNat (firstFrame c₁)) ||
      !frameLt i (afterFrame (afterFrame c₁)) ||
      allF (fun c₂ j =>
        !decide (decodeNat j < decodeNat (firstFrame c₂)) ||
        !frameLt j (firstFrame (afterFrame c₂)) ||
        decide (decodeNat (afterFrame (afterFrame c₂)) = decodeNat j) ||
        pathsDisjointRaw (frameAt (afterFrame (afterFrame c₂)) (firstFrame (afterFrame c₂)))
          (frameAt j (firstFrame (afterFrame c₂))))
        (delimit (firstFrame c₁) ++ (delimit (afterFrame (afterFrame c₁)) ++ i))
        (firstFrame (afterFrame c₁)))
      (delimit K ++ (delimit V ++ qs)) V

private def wellFormedOkRaw (x m I : List Bool) : Bool :=
  let N := firstFrame x
  let Es := firstFrame (afterFrame x)
  let K := firstFrame (afterFrame (afterFrame x))
  let B := afterFrame (afterFrame (afterFrame x))
  !K.isEmpty && !decide (decodeNat N < decodeNat K) &&
    !B.isEmpty && !decide (decodeNat m < decodeNat B) &&
    frameCountEq m Es && isRangeRaw m I &&
    allF (fun c₁ a =>
      !frameLt a (firstFrame c₁) ||
      allF (fun c₂ b =>
        !frameLt b (firstFrame c₂) ||
        decide (decodeNat (afterFrame c₂) = decodeNat b) ||
        !pairEqRaw (frameAt (afterFrame c₂) (firstFrame c₂)) (frameAt b (firstFrame c₂)))
        (delimit (firstFrame c₁) ++ a) (afterFrame c₁))
      (delimit Es ++ I) I &&
    allF (fun c e =>
      decide (decodeNat (firstFrame e) < decodeNat (firstFrame c)) &&
      decide (decodeNat (afterFrame e) < decodeNat (firstFrame c)) &&
      !decide (decodeNat (firstFrame e) = decodeNat (afterFrame e)) &&
      !anyF (fun e f =>
        decide (decodeNat (firstFrame f) = decodeNat (afterFrame e)) &&
        decide (decodeNat (afterFrame f) = decodeNat (firstFrame e))) e (afterFrame c))
      (delimit N ++ Es) Es

private def entryOkRaw (c entry : List Bool) : Bool :=
  let r4 := afterFrame (afterFrame (afterFrame (afterFrame c)))
  let s := firstFrame r4
  let t := afterFrame r4
  decide (decodeNat (firstFrame entry) = decodeNat s) &&
    decide (decodeNat (firstFrame (afterFrame entry)) = decodeNat t) &&
    pathsOkRaw c (afterFrame (afterFrame entry))

private def connectivityOkRaw (N K V E' P : List Bool) : Bool :=
  if decide (decodeNat K = decodeNat N) then
    allF (fun c₁ u =>
      allF (fun c₂ v =>
        decide (decodeNat (afterFrame c₂) = decodeNat v) ||
        adjInRaw (firstFrame c₂) (afterFrame c₂) v)
        (delimit (firstFrame c₁) ++ u) (afterFrame c₁))
      (delimit E' ++ V) V
  else
    allF (fun c₁ s =>
      let N₁ := firstFrame c₁
      let r1 := afterFrame c₁
      let K₁ := firstFrame r1
      let r2 := afterFrame r1
      let V₁ := firstFrame r2
      let r3 := afterFrame r2
      let E₁ := firstFrame r3
      let P₁ := afterFrame r3
      allF (fun c₂ t =>
        let N₂ := firstFrame c₂
        let r1' := afterFrame c₂
        let K₂ := firstFrame r1'
        let r2' := afterFrame r1'
        let V₂ := firstFrame r2'
        let r3' := afterFrame r2'
        let E₂ := firstFrame r3'
        let r4' := afterFrame r3'
        let P₂ := firstFrame r4'
        let s₂ := afterFrame r4'
        decide (decodeNat s₂ = decodeNat t) ||
          anyF entryOkRaw (delimit N₂ ++ (delimit K₂ ++ (delimit V₂ ++ (delimit E₂ ++
            (delimit s₂ ++ t))))) P₂)
        (delimit N₁ ++ (delimit K₁ ++ (delimit V₁ ++ (delimit E₁ ++ (delimit P₁ ++ s))))) V₁)
      (delimit N ++ (delimit K ++ (delimit V ++ (delimit E' ++ P)))) V

private def checkRaw (x w : List Bool) : Bool :=
  let N := firstFrame x
  let Es := firstFrame (afterFrame x)
  let K := firstFrame (afterFrame (afterFrame x))
  let B := afterFrame (afterFrame (afterFrame x))
  let m := firstFrame w
  let I := firstFrame (afterFrame w)
  let V := firstFrame (afterFrame (afterFrame w))
  let E' := firstFrame (afterFrame (afterFrame (afterFrame w)))
  let P := afterFrame (afterFrame (afterFrame (afterFrame w)))
  wellFormedOkRaw x m I &&
    isRangeRaw N V &&
    !frameLt B E' &&
    allF (fun Es e => anyF pairEqRaw e Es) Es E' &&
    connectivityOkRaw N K V E' P

/-- **The verifier.** The instance and the certificate decode, and the raw check passes. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := MinimumKConnectedSubgraphInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && checkRaw q.1 q.2

/-! ### The raw check reads the decoded instance and certificate -/

private theorem decode_blocks {α : Type} [BitstringEncoding α] {x : List Bool} {as : List α}
    (h : bitDecode (α := List α) x = some as) :
    ∃ bs, undelimitBlocks x = some bs ∧ x = (bs.map delimit).flatten ∧
      bs.mapM (bitDecode (α := α)) = some as := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some as at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨bs, hb, Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb, hm⟩

private theorem list_isEmpty_of_decode {α : Type} [BitstringEncoding α] {x : List Bool}
    {as : List α} (h : bitDecode (α := List α) x = some as) :
    x.isEmpty = as.isEmpty := by
  obtain ⟨bs, -, rfl, hm⟩ := decode_blocks h
  cases bs with
  | nil =>
    have : as = [] := by simpa using hm.symm
    subst this; rfl
  | cons b bs =>
    have hlen := Cslib.Complexity.PolynomialEncoding.length_eq_of_mapM_eq_some bitDecode hm
    cases as with
    | nil => simp at hlen
    | cons a as => cases b <;> simp [delimit]

private theorem decode_cons_frame {α : Type} [BitstringEncoding α] {p xs : List Bool} {a : α}
    {as : List α} (hp : bitDecode (α := α) p = some a)
    (hxs : bitDecode (α := List α) xs = some as) :
    bitDecode (α := List α) (delimit p ++ xs) = some (a :: as) := by
  obtain ⟨bs, -, rfl, hm⟩ := decode_blocks hxs
  change (undelimitBlocks (((p :: bs).map delimit).flatten)).bind (List.mapM bitDecode) =
    some (a :: as)
  rw [undelimitBlocks_flatten_delimit]
  simp [hp, hm]

private theorem decode_append_frame {α : Type} [BitstringEncoding α] {xs p : List Bool}
    {as : List α} {a : α} (hxs : bitDecode (α := List α) xs = some as)
    (hp : bitDecode (α := α) p = some a) :
    bitDecode (α := List α) (xs ++ delimit p) = some (as ++ [a]) := by
  obtain ⟨bs, -, rfl, hm⟩ := decode_blocks hxs
  have heq : (bs.map delimit).flatten ++ delimit p = ((bs ++ [p]).map delimit).flatten := by
    simp
  change (undelimitBlocks ((bs.map delimit).flatten ++ delimit p)).bind (List.mapM bitDecode) =
    some (as ++ [a])
  rw [heq, undelimitBlocks_flatten_delimit]
  simp [hm, hp]

private theorem decode_afterFrame_append {α : Type} [BitstringEncoding α] {xs p : List Bool}
    {a : α} {as : List α} {b : α}
    (hxs : bitDecode (α := List α) xs = some (a :: as))
    (hp : bitDecode (α := α) p = some b) :
    bitDecode (α := List α) (afterFrame xs ++ delimit p) = some (as ++ [b]) := by
  obtain ⟨bs, -, rfl, hm⟩ := decode_blocks hxs
  cases bs with
  | nil => simp at hm
  | cons q qs =>
    simp only [List.map_cons, List.flatten_cons, afterFrame_delimit]
    simp only [List.mapM_cons, bind, Option.bind] at hm
    cases hq : bitDecode (α := α) q with
    | none => simp [hq] at hm
    | some a' =>
      cases hqs : qs.mapM (bitDecode (α := α)) with
      | none => simp [hq, hqs] at hm
      | some as' =>
        simp only [hq, hqs] at hm
        have heq : a' :: as' = a :: as := Option.some.inj hm
        obtain ⟨-, rfl⟩ := List.cons.inj heq
        have htail : bitDecode (α := List α) (qs.map delimit).flatten = some as' := by
          change (undelimitBlocks (qs.map delimit).flatten).bind (List.mapM bitDecode) = some as'
          rw [undelimitBlocks_flatten_delimit]
          exact hqs
        exact decode_append_frame htail hp

private theorem pairEqRaw_eq {a b : List Bool} {p q : ℕ × ℕ}
    (ha : bitDecode a = some p) (hb : bitDecode b = some q) :
    pairEqRaw a b = pairEq p q := by
  obtain ⟨ha₁, ha₂⟩ := decode_pair_fields ha
  obtain ⟨hb₁, hb₂⟩ := decode_pair_fields hb
  simp only [pairEqRaw, pairEq, Option.some.inj ha₁, Option.some.inj ha₂,
    Option.some.inj hb₁, Option.some.inj hb₂]

private theorem adjInRaw_eq {E'w u v : List Bool} {E' : List (ℕ × ℕ)} {a b : ℕ}
    (hE' : bitDecode E'w = some E') (hu : bitDecode (α := ℕ) u = some a)
    (hv : bitDecode (α := ℕ) v = some b) :
    adjInRaw E'w u v = adjIn E' a b := by
  simp only [adjInRaw, adjIn]
  rw [anyF_decode hE']
  intro ep e he
  obtain ⟨he₁, he₂⟩ := decode_pair_fields he
  simp only [edgeMatchesRaw, firstFrame_delimit, afterFrame_delimit,
    Option.some.inj he₁, Option.some.inj he₂, Option.some.inj hu, Option.some.inj hv]

private theorem isRangeRaw_eq {bw Lw : List Bool} {b : ℕ} {L : List ℕ}
    (hb : bitDecode (α := ℕ) bw = some b) (hL : bitDecode (α := List ℕ) Lw = some L) :
    isRangeRaw bw Lw = isRange b L := by
  simp only [isRangeRaw, isRange, frameCountEq_decode hL, Option.some.inj hb,
    list_isEmpty_of_decode hL]
  cases L with
  | nil => simp
  | cons a rest =>
    have htail := decode_afterFrame_append hL hb
    rw [all2_decode (Q := fun u v => decide (u < v)) hL htail (fun x y u v hx hy => by
      simp only [Option.some.inj hx, Option.some.inj hy])]
    simp

private theorem pathOkRaw_eq {Nw E'w sw tw midw : List Bool} {n s t : ℕ}
    {E' : List (ℕ × ℕ)} {mid : List ℕ}
    (hN : bitDecode (α := ℕ) Nw = some n) (hE' : bitDecode E'w = some E')
    (hs : bitDecode (α := ℕ) sw = some s) (ht : bitDecode (α := ℕ) tw = some t)
    (hmid : bitDecode midw = some mid) :
    pathOkRaw (delimit Nw ++ (delimit E'w ++ (delimit sw ++ tw))) midw = pathOk n E' s t mid := by
  simp only [pathOkRaw, firstFrame_delimit, afterFrame_delimit, pathOk]
  rw [allF_decode (Q := fun u => decide (u < n) && !decide (u = s) && !decide (u = t)) hmid
    (fun u v hu => by
      simp only [firstFrame_delimit, afterFrame_delimit, Option.some.inj hu, Option.some.inj hN,
        Option.some.inj hs, Option.some.inj ht])]
  have h1 := decode_cons_frame hs hmid
  have h2 := decode_append_frame hmid ht
  rw [all2_decode (Q := adjIn E') h1 h2 (fun x y u v hx hy => adjInRaw_eq hE' hx hy)]
  simp

private theorem pathsDisjointRaw_eq {pw qw : List Bool} {p q : List ℕ}
    (hp : bitDecode pw = some p) (hq : bitDecode qw = some q) :
    pathsDisjointRaw pw qw = pathsDisjoint p q := by
  simp only [pathsDisjointRaw, pathsDisjoint, list_isEmpty_of_decode hp, list_isEmpty_of_decode hq]
  rw [allF_decode hp]
  intro uw u hu
  rw [allF_decode hq]
  intro vw v hv
  simp only [Option.some.inj hu, Option.some.inj hv]

private theorem pathsOkRaw_eq {Nw Kw Vw E'w sw tw qsw : List Bool} {n K s t : ℕ}
    {V : List ℕ} {E' : List (ℕ × ℕ)} {qs : List (List ℕ)}
    (hN : bitDecode (α := ℕ) Nw = some n) (hK : bitDecode (α := ℕ) Kw = some K)
    (hV : bitDecode Vw = some V) (hE' : bitDecode E'w = some E')
    (hs : bitDecode (α := ℕ) sw = some s) (ht : bitDecode (α := ℕ) tw = some t)
    (hqs : bitDecode qsw = some qs) :
    pathsOkRaw (delimit Nw ++ (delimit Kw ++ (delimit Vw ++ (delimit E'w ++
      (delimit sw ++ tw))))) qsw = pathsOk n K V E' s t qs := by
  simp only [pathsOkRaw, firstFrame_delimit, afterFrame_delimit, pathsOk,
    frameCountEq_decode hqs, Option.some.inj hK]
  rw [allF_decode hqs (fun midw mid hmid => pathOkRaw_eq hN hE' hs ht hmid)]
  rw [allF_decode hV]
  intro iw i hi
  have ei : decodeNat iw = i := Option.some.inj hi
  subst ei
  simp only [firstFrame_delimit, afterFrame_delimit, Option.some.inj hK, frameLt_decode hqs]
  by_cases hiq : decodeNat iw < qs.length
  · simp only [hiq, decide_true, Bool.not_true]
    have hqi := frameAt_decode hqs hiq
    rw [allF_decode hV]
    intro jw j hj
    have ej : decodeNat jw = j := Option.some.inj hj
    subst ej
    simp only [firstFrame_delimit, afterFrame_delimit, Option.some.inj hK, frameLt_decode hqs]
    by_cases hjq : decodeNat jw < qs.length
    · simp only [hjq, decide_true, Bool.not_true]
      have hqj := frameAt_decode hqs hjq
      rw [pathsDisjointRaw_eq hqi hqj, List.getD_eq_getElem _ _ hiq, List.getD_eq_getElem _ _ hjq]
    · simp [hjq]
  · simp [hiq]

private theorem wellFormedOkRaw_eq {x mw Iw : List Bool} {i : MinimumKConnectedSubgraphInstance}
    {m : ℕ} {I : List ℕ}
    (hx : bitDecode x = some i) (hm : bitDecode (α := ℕ) mw = some m)
    (hI : bitDecode Iw = some I) :
    wellFormedOkRaw x mw Iw = wellFormedOk i m I := by
  obtain ⟨n, es, K, B⟩ := i
  obtain ⟨hN, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hEs, hx₂⟩ := decode_pair_fields hx₁
  obtain ⟨hK, hB⟩ := decode_pair_fields hx₂
  have eK : decodeNat (firstFrame (afterFrame (afterFrame x))) = K := Option.some.inj hK
  have eB : decodeNat (afterFrame (afterFrame (afterFrame x))) = B := Option.some.inj hB
  have hKpos : (!(firstFrame (afterFrame (afterFrame x))).isEmpty) = decide (0 < K) := by
    rw [← eK, Bool.eq_iff_iff]
    simp only [Bool.not_eq_true', List.isEmpty_eq_false_iff, decide_eq_true_eq,
      Nat.pos_iff_ne_zero, ne_eq, decodeNat_eq_zero_iff]
  have hBpos : (!(afterFrame (afterFrame (afterFrame x))).isEmpty) = decide (0 < B) := by
    rw [← eB, Bool.eq_iff_iff]
    simp only [Bool.not_eq_true', List.isEmpty_eq_false_iff, decide_eq_true_eq,
      Nat.pos_iff_ne_zero, ne_eq, decodeNat_eq_zero_iff]
  simp only [wellFormedOkRaw, wellFormedOk, hKpos, hBpos, Option.some.inj hN, eK, eB,
    Option.some.inj hm, frameCountEq_decode hEs, isRangeRaw_eq hm hI]
  rw [allF_decode (Q := fun a => !decide (a < es.length) ||
      I.all fun b => !decide (b < es.length) || decide (a = b) ||
        !pairEq (es.getD a (0, 0)) (es.getD b (0, 0))) hI]
  · rw [allF_decode (Q := fun e => decide (e.1 < n) && decide (e.2 < n) &&
        !decide (e.1 = e.2) && !es.any fun f => decide (f.1 = e.2) && decide (f.2 = e.1)) hEs]
    intro ew e he
    obtain ⟨he₁, he₂⟩ := decode_pair_fields he
    simp only [firstFrame_delimit, afterFrame_delimit, Option.some.inj he₁, Option.some.inj he₂,
      Option.some.inj hN]
    rw [anyF_decode hEs]
    intro fw f hf
    obtain ⟨hf₁, hf₂⟩ := decode_pair_fields hf
    simp only [Option.some.inj hf₁, Option.some.inj hf₂, Option.some.inj he₁, Option.some.inj he₂]
  · intro aw a ha
    have ea : decodeNat aw = a := Option.some.inj ha
    subst ea
    simp only [firstFrame_delimit, afterFrame_delimit, frameLt_decode hEs]
    by_cases hae : decodeNat aw < es.length
    · simp only [hae, decide_true, Bool.not_true]
      have hea := frameAt_decode hEs hae
      rw [allF_decode hI]
      intro bw b hb
      have eb : decodeNat bw = b := Option.some.inj hb
      subst eb
      simp only [firstFrame_delimit, afterFrame_delimit, frameLt_decode hEs]
      by_cases hbe : decodeNat bw < es.length
      · simp only [hbe, decide_true, Bool.not_true]
        have heb := frameAt_decode hEs hbe
        rw [pairEqRaw_eq hea heb, List.getD_eq_getElem _ _ hae, List.getD_eq_getElem _ _ hbe]
      · simp [hbe]
    · simp [hae]

private theorem connectivityOkRaw_eq {Nw Kw Vw E'w Pw : List Bool} {n K : ℕ} {V : List ℕ}
    {E' : List (ℕ × ℕ)} {P : List (ℕ × ℕ × List (List ℕ))}
    (hN : bitDecode (α := ℕ) Nw = some n) (hK : bitDecode (α := ℕ) Kw = some K)
    (hV : bitDecode Vw = some V) (hE' : bitDecode E'w = some E') (hP : bitDecode Pw = some P) :
    connectivityOkRaw Nw Kw Vw E'w Pw = connectivityOk n K V E' P := by
  simp only [connectivityOkRaw, connectivityOk, Option.some.inj hK, Option.some.inj hN]
  by_cases hKeq : K = n
  · simp only [hKeq, decide_true, ite_true]
    rw [allF_decode hV]
    intro uw u hu
    simp only [firstFrame_delimit, afterFrame_delimit]
    rw [allF_decode hV]
    intro vw v hv
    simp only [firstFrame_delimit, afterFrame_delimit, Option.some.inj hu, Option.some.inj hv]
    rw [adjInRaw_eq hE' hu hv]
  · simp only [hKeq, decide_false, Bool.false_eq_true, ite_false]
    rw [allF_decode hV]
    intro sw s hs
    simp only [firstFrame_delimit, afterFrame_delimit]
    rw [allF_decode hV]
    intro tw t ht
    simp only [firstFrame_delimit, afterFrame_delimit, Option.some.inj hs, Option.some.inj ht]
    rw [anyF_decode hP]
    intro entryw entry hentry
    obtain ⟨es, et, eqs⟩ := entry
    obtain ⟨hes, hr⟩ := decode_pair_fields hentry
    obtain ⟨het, heqs⟩ := decode_pair_fields hr
    simp only [entryOkRaw, firstFrame_delimit, afterFrame_delimit,
      Option.some.inj hes, Option.some.inj het, Option.some.inj hs, Option.some.inj ht]
    rw [pathsOkRaw_eq hN hK hV hE' hs ht heqs]

private theorem checkRaw_eq {x w : List Bool} {i : MinimumKConnectedSubgraphInstance}
    {c : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    checkRaw x w = check i c := by
  obtain ⟨n, es, K, B⟩ := i
  obtain ⟨m, I, V, E', P⟩ := c
  obtain ⟨hN, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hEs, hx₂⟩ := decode_pair_fields hx₁
  obtain ⟨hK, hB⟩ := decode_pair_fields hx₂
  obtain ⟨hm, hw₁⟩ := decode_pair_fields hw
  obtain ⟨hI, hw₂⟩ := decode_pair_fields hw₁
  obtain ⟨hV, hw₃⟩ := decode_pair_fields hw₂
  obtain ⟨hE', hP⟩ := decode_pair_fields hw₃
  simp only [checkRaw, check, wellFormedOkRaw_eq hx hm hI, isRangeRaw_eq hN hV,
    frameLt_decode hE', Option.some.inj hB, connectivityOkRaw_eq hN hK hV hE' hP]
  congr 2
  rw [allF_decode hE']
  intro ew e he
  rw [anyF_decode hEs]
  intro fw f hf
  exact pairEqRaw_eq he hf

private theorem verify_of_decode {x w : List Bool} {i : MinimumKConnectedSubgraphInstance}
    {c : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    verify (x, w) = check i c := by
  simp [verify, hx, hw, checkRaw_eq hx hw]

/-! ### The verifier is polynomial-time -/

private theorem polyPairEq : IsPolyTime fun s => pairEqRaw (firstFrame s) (afterFrame s) :=
  combine Bool.and
    (polyNatEq (polyFirstFrame.comp polyFirstFrame) (polyAfterFrame.comp polyFirstFrame))
    (polyNatEq (polyFirstFrame.comp polyAfterFrame) (polyAfterFrame.comp polyAfterFrame))

private theorem polyAdjIn {E' u v : List Bool → List Bool} (hE' : IsPolyTime E')
    (hu : IsPolyTime u) (hv : IsPolyTime v) :
    IsPolyTime fun s => adjInRaw (E' s) (u s) (v s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hMatch : IsPolyTime fun s => edgeMatchesRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or
      (combine Bool.and (polyNatEq (hA.comp hF) (hF.comp hF)) (polyNatEq (hA.comp hA) (hF.comp hA)))
      (combine Bool.and (polyNatEq (hA.comp hF) (hF.comp hA)) (polyNatEq (hA.comp hA) (hF.comp hF)))
  exact polyAnyF hMatch (polyPack hu hv) hE'

private theorem polyIsRange {b L : List Bool → List Bool} (hb : IsPolyTime b) (hL : IsPolyTime L) :
    IsPolyTime fun s => isRangeRaw (b s) (L s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hlt : IsPolyTime fun s =>
      decide (decodeNat (firstFrame (afterFrame s)) < decodeNat (afterFrame (afterFrame s))) :=
    polyNatLt (hA.comp hF) (hA.comp hA)
  exact combine Bool.and
    (combine Bool.and (polyFrameCountEq hb hL) (polyNotB (hL.comp polyIsEmpty)))
    (polyAll2 (P := fun _ x y => decide (decodeNat x < decodeNat y)) hlt
      (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst []) hL
      (Cslib.Complexity.PolynomialEncoding.StreamScan.polyAppend
        (hL.comp hA) (hb.comp Cslib.Complexity.PolynomialEncoding.StreamScan.polyDelimit)))

private theorem polyPathsDisjoint :
    IsPolyTime fun s => pathsDisjointRaw (firstFrame s) (afterFrame s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hInner : IsPolyTime fun s =>
      allF (fun u v => !decide (decodeNat u = decodeNat v)) (afterFrame s) (firstFrame s) :=
    polyAllF (polyNotB (polyNatEq hF hA)) hA hF
  exact combine Bool.and
    (polyNotB (combine Bool.and (hF.comp polyIsEmpty) (hA.comp polyIsEmpty)))
    (polyAllF hInner hA hF)

private theorem polyPathOk :
    IsPolyTime fun s => pathOkRaw (firstFrame s) (afterFrame s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hN := hF.comp hF
  have hE' := (hF.comp hA).comp hF
  have hs := ((hF.comp hA).comp hA).comp hF
  have ht := ((hF.comp hA).comp hA).comp hA
  have hVert : IsPolyTime fun s =>
      decide (decodeNat (afterFrame s) < decodeNat (firstFrame (firstFrame s))) &&
        !decide (decodeNat (afterFrame s) = decodeNat (firstFrame (afterFrame (firstFrame s)))) &&
        !decide (decodeNat (afterFrame s) = decodeNat (afterFrame (afterFrame (firstFrame s)))) :=
    combine Bool.and
      (combine Bool.and (polyNatLt hA (hF.comp hF))
        (polyNotB (polyNatEq hA ((hF.comp hA).comp hF))))
      (polyNotB (polyNatEq hA ((hF.comp hA).comp hA)))
  have hEdge : IsPolyTime fun s =>
      adjInRaw (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    polyAdjIn hF (hA.comp hF) (hA.comp hA)
  exact combine Bool.and
    (polyAllF hVert (polyPack hN (polyPack hs ht)) hA)
    (polyAll2 hEdge hE' (polyPack hs hA)
      (Cslib.Complexity.PolynomialEncoding.StreamScan.polyAppend
        hA (ht.comp Cslib.Complexity.PolynomialEncoding.StreamScan.polyDelimit)))

private theorem polyPathsOk :
    IsPolyTime fun s => pathsOkRaw (firstFrame s) (afterFrame s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hN := hF.comp hF
  have hr1 := hF.comp hA
  have hK := hr1.comp hF
  have hr2 := hr1.comp hA
  have hV := hr2.comp hF
  have hr3 := hr2.comp hA
  have hE' := hr3.comp hF
  have hr4 := hr3.comp hA
  have hs := hr4.comp hF
  have ht := hr4.comp hA
  have hDisj : IsPolyTime fun s =>
      !decide (decodeNat (afterFrame s) < decodeNat (firstFrame (firstFrame s))) ||
      !frameLt (afterFrame s) (firstFrame (afterFrame (firstFrame s))) ||
      decide (decodeNat (afterFrame (afterFrame (firstFrame s))) = decodeNat (afterFrame s)) ||
      pathsDisjointRaw
        (frameAt (afterFrame (afterFrame (firstFrame s))) (firstFrame (afterFrame (firstFrame s))))
        (frameAt (afterFrame s) (firstFrame (afterFrame (firstFrame s)))) := by
    have hKc := hF.comp hF
    have hqsc := (hF.comp hA).comp hF
    have hic := (hF.comp hA).comp hA
    have hpd : IsPolyTime fun s =>
        pathsDisjointRaw (frameAt (afterFrame (afterFrame (firstFrame s)))
          (firstFrame (afterFrame (firstFrame s))))
          (frameAt (afterFrame s) (firstFrame (afterFrame (firstFrame s)))) := by
      have := (polyPack (polyFrameAt hic hqsc) (polyFrameAt hA hqsc)).comp polyPathsDisjoint
      simpa only [Function.comp_def, firstFrame_delimit, afterFrame_delimit] using this
    exact combine Bool.or
      (combine Bool.or
        (combine Bool.or (polyNotB (polyNatLt hA hKc)) (polyNotB (polyFrameLt hA hqsc)))
        (polyNatEq hic hA))
      hpd
  have hOuter : IsPolyTime fun s =>
      !decide (decodeNat (afterFrame s) < decodeNat (firstFrame (firstFrame s))) ||
      !frameLt (afterFrame s) (afterFrame (afterFrame (firstFrame s))) ||
      allF (fun c₂ j =>
        !decide (decodeNat j < decodeNat (firstFrame c₂)) ||
        !frameLt j (firstFrame (afterFrame c₂)) ||
        decide (decodeNat (afterFrame (afterFrame c₂)) = decodeNat j) ||
        pathsDisjointRaw (frameAt (afterFrame (afterFrame c₂)) (firstFrame (afterFrame c₂)))
          (frameAt j (firstFrame (afterFrame c₂))))
        (delimit (firstFrame (firstFrame s)) ++
          (delimit (afterFrame (afterFrame (firstFrame s))) ++ afterFrame s))
        (firstFrame (afterFrame (firstFrame s))) :=
    combine Bool.or
      (combine Bool.or
        (polyNotB (polyNatLt hA (hF.comp hF)))
        (polyNotB (polyFrameLt hA ((hF.comp hA).comp hA))))
      (polyAllF hDisj
        (polyPack (hF.comp hF) (polyPack ((hF.comp hA).comp hA) hA))
        ((hF.comp hA).comp hF))
  exact combine Bool.and
    (combine Bool.and (polyFrameCountEq hK hA)
      (polyAllF polyPathOk (polyPack hN (polyPack hE' (polyPack hs ht))) hA))
    (polyAllF hOuter (polyPack hK (polyPack hV hA)) hV)

private theorem polyWellFormedOk {X M I : List Bool → List Bool}
    (hX : IsPolyTime X) (hM : IsPolyTime M) (hI : IsPolyTime I) :
    IsPolyTime fun s => wellFormedOkRaw (X s) (M s) (I s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hN := hX.comp hF
  have hEs := (hX.comp hA).comp hF
  have hK := ((hX.comp hA).comp hA).comp hF
  have hB := ((hX.comp hA).comp hA).comp hA
  have hNodupInner : IsPolyTime fun s =>
      !frameLt (afterFrame s) (firstFrame (firstFrame s)) ||
      decide (decodeNat (afterFrame (firstFrame s)) = decodeNat (afterFrame s)) ||
      !pairEqRaw (frameAt (afterFrame (firstFrame s)) (firstFrame (firstFrame s)))
        (frameAt (afterFrame s) (firstFrame (firstFrame s))) := by
    have hpe : IsPolyTime fun s =>
        pairEqRaw (frameAt (afterFrame (firstFrame s)) (firstFrame (firstFrame s)))
          (frameAt (afterFrame s) (firstFrame (firstFrame s))) := by
      have := (polyPack (polyFrameAt (hF.comp hA) (hF.comp hF))
        (polyFrameAt hA (hF.comp hF))).comp polyPairEq
      simpa only [Function.comp_def, firstFrame_delimit, afterFrame_delimit] using this
    exact combine Bool.or
      (combine Bool.or (polyNotB (polyFrameLt hA (hF.comp hF))) (polyNatEq (hF.comp hA) hA))
      (polyNotB hpe)
  have hNodupOuter : IsPolyTime fun s =>
      !frameLt (afterFrame s) (firstFrame (firstFrame s)) ||
      allF (fun c₂ b =>
        !frameLt b (firstFrame c₂) ||
        decide (decodeNat (afterFrame c₂) = decodeNat b) ||
        !pairEqRaw (frameAt (afterFrame c₂) (firstFrame c₂)) (frameAt b (firstFrame c₂)))
        (delimit (firstFrame (firstFrame s)) ++ afterFrame s) (afterFrame (firstFrame s)) :=
    combine Bool.or (polyNotB (polyFrameLt hA (hF.comp hF)))
      (polyAllF hNodupInner (polyPack (hF.comp hF) hA) (hF.comp hA))
  have hRev : IsPolyTime fun s =>
      decide (decodeNat (firstFrame (afterFrame s)) = decodeNat (afterFrame (firstFrame s))) &&
      decide (decodeNat (afterFrame (afterFrame s)) = decodeNat (firstFrame (firstFrame s))) :=
    combine Bool.and (polyNatEq (hA.comp hF) (hF.comp hA)) (polyNatEq (hA.comp hA) (hF.comp hF))
  have hEdge : IsPolyTime fun s =>
      decide (decodeNat (firstFrame (afterFrame s)) < decodeNat (firstFrame (firstFrame s))) &&
      decide (decodeNat (afterFrame (afterFrame s)) < decodeNat (firstFrame (firstFrame s))) &&
      !decide (decodeNat (firstFrame (afterFrame s)) = decodeNat (afterFrame (afterFrame s))) &&
      !anyF (fun e f =>
        decide (decodeNat (firstFrame f) = decodeNat (afterFrame e)) &&
        decide (decodeNat (afterFrame f) = decodeNat (firstFrame e)))
        (afterFrame s) (afterFrame (firstFrame s)) :=
    combine Bool.and
      (combine Bool.and
        (combine Bool.and (polyNatLt (hA.comp hF) (hF.comp hF))
          (polyNatLt (hA.comp hA) (hF.comp hF)))
        (polyNotB (polyNatEq (hA.comp hF) (hA.comp hA))))
      (polyNotB (polyAnyF hRev hA (hF.comp hA)))
  exact combine Bool.and
    (combine Bool.and
      (combine Bool.and
        (combine Bool.and
          (combine Bool.and
            (combine Bool.and
              (combine Bool.and (polyNotB (hK.comp polyIsEmpty)) (polyNotB (polyNatLt hN hK)))
              (polyNotB (hB.comp polyIsEmpty)))
            (polyNotB (polyNatLt hM hB)))
          (polyFrameCountEq hM hEs))
        (polyIsRange hM hI))
      (polyAllF hNodupOuter (polyPack hEs hI) hI))
    (polyAllF hEdge (polyPack hN hEs) hEs)

private theorem polyConnectivityOk {N K V E' P : List Bool → List Bool}
    (hN : IsPolyTime N) (hK : IsPolyTime K) (hV : IsPolyTime V)
    (hE' : IsPolyTime E') (hP : IsPolyTime P) :
    IsPolyTime fun s => connectivityOkRaw (N s) (K s) (V s) (E' s) (P s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hCompInner : IsPolyTime fun s =>
      decide (decodeNat (afterFrame (firstFrame s)) = decodeNat (afterFrame s)) ||
      adjInRaw (firstFrame (firstFrame s)) (afterFrame (firstFrame s)) (afterFrame s) :=
    combine Bool.or (polyNatEq (hF.comp hA) hA) (polyAdjIn (hF.comp hF) (hF.comp hA) hA)
  have hCompOuter : IsPolyTime fun s =>
      allF (fun c₂ v =>
        decide (decodeNat (afterFrame c₂) = decodeNat v) ||
        adjInRaw (firstFrame c₂) (afterFrame c₂) v)
        (delimit (firstFrame (firstFrame s)) ++ afterFrame s) (afterFrame (firstFrame s)) :=
    polyAllF hCompInner (polyPack (hF.comp hF) hA) (hF.comp hA)
  have hComplete : IsPolyTime fun s =>
      allF (fun c₁ u =>
        allF (fun c₂ v =>
          decide (decodeNat (afterFrame c₂) = decodeNat v) ||
          adjInRaw (firstFrame c₂) (afterFrame c₂) v)
          (delimit (firstFrame c₁) ++ u) (afterFrame c₁))
        (delimit (E' s) ++ V s) (V s) :=
    polyAllF hCompOuter (polyPack hE' hV) hV
  have hEntry : IsPolyTime fun s => entryOkRaw (firstFrame s) (afterFrame s) := by
    have hr4 := (((hF.comp hA).comp hA).comp hA).comp hA
    have hpok :
        IsPolyTime fun s => pathsOkRaw (firstFrame s) (afterFrame (afterFrame (afterFrame s))) := by
      have := (polyPack hF ((hA.comp hA).comp hA)).comp polyPathsOk
      simpa only [Function.comp_def, firstFrame_delimit, afterFrame_delimit] using this
    exact combine Bool.and
      (combine Bool.and (polyNatEq (hA.comp hF) (hr4.comp hF))
        (polyNatEq ((hA.comp hA).comp hF) (hr4.comp hA)))
      hpok
  have hPairInner : IsPolyTime fun s =>
      let c₂ := firstFrame s
      let N₂ := firstFrame c₂
      let r1' := afterFrame c₂
      let K₂ := firstFrame r1'
      let r2' := afterFrame r1'
      let V₂ := firstFrame r2'
      let r3' := afterFrame r2'
      let E₂ := firstFrame r3'
      let r4' := afterFrame r3'
      let P₂ := firstFrame r4'
      let s₂ := afterFrame r4'
      decide (decodeNat s₂ = decodeNat (afterFrame s)) ||
        anyF entryOkRaw (delimit N₂ ++ (delimit K₂ ++ (delimit V₂ ++ (delimit E₂ ++
          (delimit s₂ ++ afterFrame s))))) P₂ := by
    have hN₂ := hF.comp hF
    have hr1' := hF.comp hA
    have hK₂ := hr1'.comp hF
    have hr2' := hr1'.comp hA
    have hV₂ := hr2'.comp hF
    have hr3' := hr2'.comp hA
    have hE₂ := hr3'.comp hF
    have hr4' := hr3'.comp hA
    have hP₂ := hr4'.comp hF
    have hs₂ := hr4'.comp hA
    exact combine Bool.or (polyNatEq hs₂ hA)
      (polyAnyF hEntry (polyPack hN₂ (polyPack hK₂ (polyPack hV₂ (polyPack hE₂ (polyPack hs₂ hA)))))
        hP₂)
  have hPairOuter : IsPolyTime fun s =>
      let c₁ := firstFrame s
      let N₁ := firstFrame c₁
      let r1 := afterFrame c₁
      let K₁ := firstFrame r1
      let r2 := afterFrame r1
      let V₁ := firstFrame r2
      let r3 := afterFrame r2
      let E₁ := firstFrame r3
      let P₁ := afterFrame r3
      allF (fun c₂ t =>
        let N₂ := firstFrame c₂
        let r1' := afterFrame c₂
        let K₂ := firstFrame r1'
        let r2' := afterFrame r1'
        let V₂ := firstFrame r2'
        let r3' := afterFrame r2'
        let E₂ := firstFrame r3'
        let r4' := afterFrame r3'
        let P₂ := firstFrame r4'
        let s₂ := afterFrame r4'
        decide (decodeNat s₂ = decodeNat t) ||
          anyF entryOkRaw (delimit N₂ ++ (delimit K₂ ++ (delimit V₂ ++ (delimit E₂ ++
            (delimit s₂ ++ t))))) P₂)
        (delimit N₁ ++ (delimit K₁ ++ (delimit V₁ ++ (delimit E₁ ++ (delimit P₁ ++ afterFrame s)))))
        V₁ := by
    have hN₁ := hF.comp hF
    have hr1 := hF.comp hA
    have hK₁ := hr1.comp hF
    have hr2 := hr1.comp hA
    have hV₁ := hr2.comp hF
    have hr3 := hr2.comp hA
    have hE₁ := hr3.comp hF
    have hP₁ := hr3.comp hA
    exact polyAllF hPairInner
      (polyPack hN₁ (polyPack hK₁ (polyPack hV₁ (polyPack hE₁ (polyPack hP₁ hA))))) hV₁
  have hMenger : IsPolyTime fun s =>
      allF (fun c₁ s' =>
        let N₁ := firstFrame c₁
        let r1 := afterFrame c₁
        let K₁ := firstFrame r1
        let r2 := afterFrame r1
        let V₁ := firstFrame r2
        let r3 := afterFrame r2
        let E₁ := firstFrame r3
        let P₁ := afterFrame r3
        allF (fun c₂ t =>
          let N₂ := firstFrame c₂
          let r1' := afterFrame c₂
          let K₂ := firstFrame r1'
          let r2' := afterFrame r1'
          let V₂ := firstFrame r2'
          let r3' := afterFrame r2'
          let E₂ := firstFrame r3'
          let r4' := afterFrame r3'
          let P₂ := firstFrame r4'
          let s₂ := afterFrame r4'
          decide (decodeNat s₂ = decodeNat t) ||
            anyF entryOkRaw (delimit N₂ ++ (delimit K₂ ++ (delimit V₂ ++ (delimit E₂ ++
              (delimit s₂ ++ t))))) P₂)
          (delimit N₁ ++ (delimit K₁ ++ (delimit V₁ ++ (delimit E₁ ++ (delimit P₁ ++ s'))))) V₁)
        (delimit (N s) ++ (delimit (K s) ++ (delimit (V s) ++ (delimit (E' s) ++ P s)))) (V s) :=
    polyAllF hPairOuter (polyPack hN (polyPack hK (polyPack hV (polyPack hE' hP)))) hV
  exact polyIteB (polyNatEq hK hN) hComplete hMenger

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hN := hX.comp hF
  have hEs := (hX.comp hA).comp hF
  have hK := ((hX.comp hA).comp hA).comp hF
  have hB := ((hX.comp hA).comp hA).comp hA
  have hM := hW.comp hF
  have hI := (hW.comp hA).comp hF
  have hV := ((hW.comp hA).comp hA).comp hF
  have hE' := (((hW.comp hA).comp hA).comp hA).comp hF
  have hP := (((hW.comp hA).comp hA).comp hA).comp hA
  have hSub : IsPolyTime fun s => anyF pairEqRaw (afterFrame s) (firstFrame s) :=
    polyAnyF polyPairEq hA hF
  exact combine Bool.and
    (combine Bool.and
      (combine Bool.and
        (combine Bool.and (polyWellFormedOk hX hM hI) (polyIsRange hN hV))
        (polyNotB (polyFrameLt hB hE')))
      (polyAllF hSub hEs hE'))
    (polyConnectivityOk hN hK hV hE' hP)

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hinst : PolyDecodable MinimumKConnectedSubgraphInstance :=
    polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod
        (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
        (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
  have hcert : PolyDecodable Certificate :=
    polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod (polyDecodable_list polyDecodable_nat)
        (polyDecodable_prod (polyDecodable_list polyDecodable_nat)
          (polyDecodable_prod
            (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
            (polyDecodable_list (polyDecodable_prod polyDecodable_nat
              (polyDecodable_prod polyDecodable_nat
                (polyDecodable_list (polyDecodable_list polyDecodable_nat))))))))
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) (polyCheckRaw hX hW)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode, verify]

/-! ### The certificate is short -/

private theorem length_bitEncode_list_le {α : Type} [BitstringEncoding α]
    (l : List α) (M : ℕ) (h : ∀ a ∈ l, (bitEncode a).length ≤ M) :
    (bitEncode l).length ≤ l.length * (2 * M + 1) := by
  induction l with
  | nil => change (0 : ℕ) ≤ _; exact Nat.zero_le _
  | cons a l ih =>
    have ha := h a (by simp)
    have hl := ih fun b hb => h b (by simp [hb])
    change (delimit (bitEncode a) ++ bitEncode l).length ≤ _
    simp only [List.length_append, length_delimit, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

private theorem vert_le_edgeList_add_one {i : MinimumKConnectedSubgraphInstance}
    (hw : WellFormed i) (hf : MinimumKConnectedSubgraphFeasible i) :
    i.1 ≤ i.2.1.length + 1 := by
  obtain ⟨n, es, K, B⟩ := i
  obtain ⟨-, hKpos, -, -, hBes⟩ := hw
  obtain ⟨H, -, hHcard, hHconn⟩ := hf
  have h0 : (H.induce (↑(∅ : Finset (Fin n)) : Set (Fin n))ᶜ).Connected :=
    hHconn ∅ (by simpa using hKpos)
  have huniv : (↑(∅ : Finset (Fin n)) : Set (Fin n))ᶜ = Set.univ := by simp
  rw [huniv] at h0
  have hconn : H.Connected := H.induceUnivIso.connected_iff.mp h0
  have hcard := hconn.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, Fintype.card_fin, Nat.card_coe_set_eq] at hcard
  dsimp only at hHcard hBes ⊢
  omega

private theorem length_certificate_le {x : List Bool} {i : MinimumKConnectedSubgraphInstance}
    {c : Certificate} (hx : bitDecode x = some i)
    (hn : i.1 ≤ i.2.1.length + 1)
    (hm : c.1 = i.2.1.length)
    (hI : c.2.1 = List.range i.2.1.length)
    (hV : c.2.2.1 = List.range i.1)
    (hE'len : c.2.2.2.1.length ≤ i.2.1.length)
    (hE'lt : ∀ e ∈ c.2.2.2.1, e.1 < i.1 ∧ e.2 < i.1)
    (hPlen : c.2.2.2.2.length ≤ i.1 * i.1)
    (hPelt : ∀ entry ∈ c.2.2.2.2, entry.1 < i.1 ∧ entry.2.1 < i.1 ∧
      entry.2.2.length ≤ i.1 ∧
      ∀ mid ∈ entry.2.2, mid.length ≤ i.1 ∧ ∀ u ∈ mid, u < i.1) :
    (bitEncode c).length ≤ 64 * (x.length + 1) ^ 5 := by
  obtain ⟨n, es, K, B⟩ := i
  obtain ⟨m, I, V, E', P⟩ := c
  dsimp only at hn hm hI hV hE'len hE'lt hPlen hPelt
  set X : ℕ := x.length + 1
  have hXpos : 0 < X := by omega
  have hes_le : es.length ≤ x.length :=
    Cslib.Complexity.PolynomialEncoding.decoded_middle_list_length_le hx
  have hmX : m ≤ X := by omega
  have hnX : n ≤ X := by omega
  have hnat : ∀ a : ℕ, a ≤ X → (bitEncode a).length ≤ X := fun a ha => by
    rw [BinaryNatEncoding.length_bitEncode]
    exact (Nat.size_le_size ha).trans (Nat.size_le.mpr Nat.lt_two_pow_self)
  have hlen_m : (bitEncode m).length ≤ X := hnat m hmX
  have hlen_I : (bitEncode I).length ≤ 3 * X ^ 2 := by
    have h1 := Cslib.Complexity.PolynomialEncoding.bounded_nat_list_encode_length_le I X
      (by rw [hI, List.length_range]; omega) (fun a ha => by rw [hI, List.mem_range] at ha; omega)
    nlinarith
  have hlen_V : (bitEncode V).length ≤ 3 * X ^ 2 := by
    have h1 := Cslib.Complexity.PolynomialEncoding.bounded_nat_list_encode_length_le V X
      (by rw [hV, List.length_range]; omega) (fun a ha => by rw [hV, List.mem_range] at ha; omega)
    nlinarith
  have hlen_E' : (bitEncode E').length ≤ 9 * X ^ 2 := by
    have hpair : ∀ e ∈ E', (bitEncode e).length ≤ 4 * X := fun e he => by
      have ⟨h1, h2⟩ := hE'lt e he
      have s1 := hnat e.1 (by omega)
      have s2 := hnat e.2 (by omega)
      rw [BinaryNatEncoding.bitEncode_pair_nat_length]
      rw [BinaryNatEncoding.length_bitEncode] at s1 s2
      omega
    have h1 := length_bitEncode_list_le E' (4 * X) hpair
    have h2 : E'.length * (2 * (4 * X) + 1) ≤ X * (8 * X + 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    nlinarith
  have hlen_P : (bitEncode P).length ≤ 27 * X ^ 5 := by
    have hentry : ∀ entry ∈ P, (bitEncode entry).length ≤ 13 * X ^ 3 := by
      intro ⟨s, t, qs⟩ hent
      obtain ⟨hs, ht, hqlen, hqmid⟩ := hPelt _ hent
      dsimp only at hs ht hqlen hqmid
      have hmid_le : ∀ mid ∈ qs, (bitEncode mid).length ≤ 3 * X ^ 2 := fun mid hmid => by
        obtain ⟨hml, hmu⟩ := hqmid mid hmid
        have h1 := Cslib.Complexity.PolynomialEncoding.bounded_nat_list_encode_length_le mid X
          (by omega) (fun u hu => lt_of_lt_of_le (hmu u hu) hnX)
        nlinarith
      have hqs_le : (bitEncode qs).length ≤ 7 * X ^ 3 := by
        have h1 := length_bitEncode_list_le qs (3 * X ^ 2) hmid_le
        have h2 : qs.length * (2 * (3 * X ^ 2) + 1) ≤ X * (6 * X ^ 2 + 1) :=
          Nat.mul_le_mul (by omega) (by omega)
        have h3 : X * (6 * X ^ 2 + 1) = 6 * X ^ 3 + X := by ring
        have h4 : X ≤ X ^ 3 := by
          simpa using Nat.pow_le_pow_right hXpos (show 1 ≤ 3 by omega)
        omega
      have hs_le := hnat s (by omega)
      have ht_le := hnat t (by omega)
      have hX13 : X ≤ X ^ 3 := by
        simpa using Nat.pow_le_pow_right hXpos (show 1 ≤ 3 by omega)
      have h13 : 1 ≤ X ^ 3 := Nat.one_le_pow 3 X hXpos
      change (delimit (bitEncode s) ++ (delimit (bitEncode t) ++ bitEncode qs)).length ≤ _
      simp only [List.length_append, length_delimit]
      omega
    have h1 := length_bitEncode_list_le P (13 * X ^ 3) hentry
    have hPlen' : P.length ≤ X ^ 2 := by
      have : n * n ≤ X * X := Nat.mul_le_mul hnX hnX
      simpa [sq] using hPlen.trans this
    have h2 : P.length * (2 * (13 * X ^ 3) + 1) ≤ X ^ 2 * (26 * X ^ 3 + 1) :=
      Nat.mul_le_mul hPlen' (by omega)
    have h3 : X ^ 2 * (26 * X ^ 3 + 1) = 26 * X ^ 5 + X ^ 2 := by ring
    have hX25 : X ^ 2 ≤ X ^ 5 := Nat.pow_le_pow_right hXpos (by omega)
    omega
  change (delimit (bitEncode m) ++ (delimit (bitEncode I) ++ (delimit (bitEncode V) ++
    (delimit (bitEncode E') ++ bitEncode P)))).length ≤ _
  simp only [List.length_append, length_delimit]
  have h15 : 1 ≤ X ^ 5 := Nat.one_le_pow 5 X hXpos
  have hX15 : X ≤ X ^ 5 := by
    simpa using Nat.pow_le_pow_right hXpos (show 1 ≤ 5 by omega)
  have hX25 : X ^ 2 ≤ X ^ 5 := Nat.pow_le_pow_right hXpos (by omega)
  omega

/-- **MINIMUM K-CONNECTED SUBGRAPH belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem minimumKConnectedSubgraph_mem_NP :
    minimumKConnectedSubgraphDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 64 * (Polynomial.X + 1) ^ 5, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := MinimumKConnectedSubgraphInstance) x with
  | none =>
    simp [minimumKConnectedSubgraphDec, hx, verify]
  | some i =>
    simp only [minimumKConnectedSubgraphDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, hchk, hm, hI, hV, hE'len, hE'lt, hPlen, hPelt⟩ := check_complete hw hf
      refine ⟨bitEncode c, ?_, ?_⟩
      · simpa using length_certificate_le hx (vert_le_edgeList_add_one hw hf)
          hm hI hV hE'len hE'lt hPlen hPelt
      · rw [verify_of_decode hx (bitDecode_bitEncode _)]
        exact hchk
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify, hw] at hv
      | some c =>
        rw [verify_of_decode hx hw] at hv
        exact check_sound hv

/-! ### Direct tests of the concrete verifier -/

-- Concrete encoded yes-instance with `K < n` (`0 - 1`, `K = 1, B = 1`).
example :
    verify
      (bitEncode ((2, [(0, 1)], 1, 1) : MinimumKConnectedSubgraphInstance),
       bitEncode ((1, [0], [0, 1], [(0, 1)], [(0, 1, [[]]), (1, 0, [[]])]) : Certificate)) =
    true := by
  decide

-- Concrete encoded yes-instance at the boundary `K = n` (`0 - 1`, `K = 2, B = 1`).
example :
    verify
      (bitEncode ((2, [(0, 1)], 2, 1) : MinimumKConnectedSubgraphInstance),
       bitEncode ((1, [0], [0, 1], [(0, 1)], []) : Certificate)) =
    true := by
  decide

-- Concrete encoded yes-instance with `K = 2 < n = 3` (triangle `K_3`, `K = 2, B = 3`).
set_option maxRecDepth 2048 in
example :
    verify
      (bitEncode ((3, [(0, 1), (1, 2), (0, 2)], 2, 3) : MinimumKConnectedSubgraphInstance),
       bitEncode ((3, [0, 1, 2], [0, 1, 2], [(0, 1), (1, 2), (0, 2)],
         [(0, 1, [[], [2]]), (0, 2, [[], [1]]), (1, 0, [[], [2]]),
          (1, 2, [[], [0]]), (2, 0, [[], [1]]), (2, 1, [[], [0]])]) : Certificate)) =
    true := by
  decide

-- Repeating the one direct path (`[[], []]`) for `(0, 1)` on the same triangle is rejected even
-- though every other part of the certificate is valid.
set_option maxRecDepth 2048 in
example :
    verify
      (bitEncode ((3, [(0, 1), (1, 2), (0, 2)], 2, 3) : MinimumKConnectedSubgraphInstance),
       bitEncode ((3, [0, 1, 2], [0, 1, 2], [(0, 1), (1, 2), (0, 2)],
         [(0, 1, [[], []]), (0, 2, [[], [1]]), (1, 0, [[], [2]]),
          (1, 2, [[], [0]]), (2, 0, [[], [1]]), (2, 1, [[], [0]])]) : Certificate)) =
    false := by
  decide

-- Direct evaluation of `pathsOkRaw` on `[[], [2]]` vs the repeated direct path `[[], []]`.
example :
    let ctx : List Bool :=
      delimit (bitEncode (3 : ℕ)) ++ (delimit (bitEncode (2 : ℕ)) ++
        (delimit (bitEncode ([0, 1, 2] : List ℕ)) ++
          (delimit (bitEncode ([(0, 1), (1, 2), (0, 2)] : List (ℕ × ℕ))) ++
            (delimit (bitEncode (0 : ℕ)) ++ bitEncode (1 : ℕ)))))
    pathsOkRaw ctx (bitEncode ([[], [2]] : List (List ℕ))) = true ∧
      pathsOkRaw ctx (bitEncode ([[], []] : List (List ℕ))) = false := by
  dsimp only
  decide

-- Noncanonical natural encoding (`[false]` decodes to `2`, whereas `bitEncode 2 = [false, true]`):
-- accepted on `K < n` and on `K = n` (where `N` is noncanonical `[false]` and `K` is canonical).
example :
    let inst : MinimumKConnectedSubgraphInstance := (2, [(0, 1)], 1, 1)
    let xNoncanon : List Bool := delimit [false] ++ bitEncode (([(0, 1)], 1, 1) :
      List (ℕ × ℕ) × ℕ × ℕ)
    let c : Certificate := (1, [0], [0, 1], [(0, 1)], [(0, 1, [[]]), (1, 0, [[]])])
    xNoncanon ≠ bitEncode inst ∧
      bitDecode (α := MinimumKConnectedSubgraphInstance) xNoncanon = some inst ∧
      verify (xNoncanon, bitEncode c) = true := by
  decide

example :
    let inst : MinimumKConnectedSubgraphInstance := (2, [(0, 1)], 2, 1)
    let xNoncanon : List Bool := delimit [false] ++ bitEncode (([(0, 1)], 2, 1) :
      List (ℕ × ℕ) × ℕ × ℕ)
    let c : Certificate := (1, [0], [0, 1], [(0, 1)], [])
    xNoncanon ≠ bitEncode inst ∧
      bitDecode (α := MinimumKConnectedSubgraphInstance) xNoncanon = some inst ∧
      verify (xNoncanon, bitEncode c) = true := by
  decide

-- Noncanonical natural encoding inside the certificate (`m = 2` encoded as `[false]` on `P_3`
-- with `K = 1, B = 2`).
set_option maxRecDepth 2048 in
example :
    let inst : MinimumKConnectedSubgraphInstance := (3, [(0, 1), (1, 2)], 1, 2)
    let c : Certificate := (2, [0, 1], [0, 1, 2], [(0, 1), (1, 2)],
      [(0, 1, [[]]), (0, 2, [[1]]), (1, 0, [[]]), (1, 2, [[]]), (2, 0, [[1]]), (2, 1, [[]])])
    let wNoncanon : List Bool := delimit [false] ++ bitEncode c.2
    wNoncanon ≠ bitEncode c ∧
      bitDecode (α := Certificate) wNoncanon = some c ∧
      verify (bitEncode inst, wNoncanon) = true :=
  ⟨by decide, rfl, by decide⟩

-- Out-of-range edge endpoints (second endpoint, then first endpoint) are rejected by `verify`
-- even when the remaining edges form a valid 1-connected spanning subgraph with valid paths.
example :
    verify
      (bitEncode ((2, [(0, 1), (0, 2)], 1, 1) : MinimumKConnectedSubgraphInstance),
       bitEncode ((2, [0, 1], [0, 1], [(0, 1)], [(0, 1, [[]]), (1, 0, [[]])]) : Certificate)) =
    false := by
  decide

example :
    verify
      (bitEncode ((2, [(0, 1), (2, 0)], 1, 1) : MinimumKConnectedSubgraphInstance),
       bitEncode ((2, [0, 1], [0, 1], [(0, 1)], [(0, 1, [[]]), (1, 0, [[]])]) : Certificate)) =
    false := by
  decide

-- Budget exceeded and undecodable instance / certificate bit strings are rejected by `verify`.
set_option maxRecDepth 2048 in
example :
    verify
      (bitEncode ((3, [(0, 1), (1, 2), (0, 2)], 2, 2) : MinimumKConnectedSubgraphInstance),
       bitEncode ((3, [0, 1, 2], [0, 1, 2], [(0, 1), (1, 2), (0, 2)],
         [(0, 1, [[], [2]]), (0, 2, [[], [1]]), (1, 0, [[], [2]]),
          (1, 2, [[], [0]]), (2, 0, [[], [1]]), (2, 1, [[], [0]])]) : Certificate)) =
    false := by
  decide

example :
    verify ([], bitEncode ((1, [0], [0, 1], [(0, 1)], []) : Certificate)) = false := by
  decide

example :
    verify (bitEncode ((2, [(0, 1)], 2, 1) : MinimumKConnectedSubgraphInstance), [true]) =
    false := by
  decide

end MetaMathlibExt.Complexity.NPComplete.MinimumKConnectedSubgraph
