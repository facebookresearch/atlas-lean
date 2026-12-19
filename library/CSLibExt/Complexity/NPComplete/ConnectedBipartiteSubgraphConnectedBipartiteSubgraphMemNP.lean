/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# CONNECTED BIPARTITE SUBGRAPH belongs to NP

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT25] BIPARTITE SUBGRAPH, comment:
"Remains NP-complete … if we require that the subgraph be connected";
M. Yannakakis, "Node- and edge-deletion NP-complete problems", Proceedings of
the 10th Annual ACM Symposium on Theory of Computing (STOC 1978), 253-264,
doi:10.1145/800133.804355 (Theorem 13 and the closing remark of Section 4).
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.Complexity.Karp.Color
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Tactic.Linarith

/-!
# CONNECTED BIPARTITE SUBGRAPH belongs to NP

This module proves `connectedBipartiteSubgraph_mem_NP`.

A certificate for an instance `(n, E, K)` is a tuple `(r, s, t, V, T, U, A, R, S)`:

* `S` lists the chosen edges, each an entry of `E`, and `s` is its length, at least `K`; the
  tags `U` (strictly increasing, below `t`) show that `S` has no repeated entries. The spanning
  subgraph is the one whose edges are the entries of `E` that occur in `S`.
* `R` lists records `(v, d)` with `d` the distance of `v` from the root `r` in that subgraph;
  every vertex other than `r` has a neighbour (along an edge of `S`) with a smaller tag, so the
  subgraph is connected.
* `V` lists every vertex, strictly increasing, below `n`, with `n` entries, and every entry of
  `V` has a record.
* `A` lists the vertices of one colour of a proper `2`-coloring of the subgraph.
* `T` tags the edges of `E` with a strictly increasing sequence bounded by `t`; equal edges carry
  equal tags, so the edge list has no repeated entries.

The check is read on the raw bit strings with the polynomial-time loops over frames of
`Cslib.Complexity.PolynomialEncoding.FrameLoop`. A connected spanning subgraph forces every
vertex to be an endpoint of an edge or the only vertex, so `n ≤ 2 |E| + 1` and the certificate
has quadratic length.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ConnectedBipartiteSubgraph

/-!
# CONNECTED BIPARTITE SUBGRAPH

INSTANCE: a graph `G = (V, E)` and a positive integer `K ≤ |E|`. QUESTION: is there a subset
`E' ⊆ E` with `|E'| ≥ K` such that `G' = (V, E')` is connected and bipartite?

This is BIPARTITE SUBGRAPH (Garey and Johnson [GT25], on `main` as the equivalent
`MaxCutDefs`) with the connectivity requirement of the [GT25] comment, credited to
[Yannakakis, 1978b]. Yannakakis (1978) proves the edge-deletion "bipartite" (simple max cut)
problem NP-complete (Theorem 13) and closes Section 4 with "for all the above properties the
edge deletion problem remains NP-complete if we include a connectivity requirement"; the
remaining graph of an edge-deletion problem is `(V, E')`, so the connectivity requirement is on
the spanning subgraph. It is in NP: `E'` is a certificate (a connected `(V, E')` needs
`|V| ≤ |E| + 1`, so instances with more vertices are rejected at once although `|V|` is binary).

`E'` is a sublist of the edge list; under `WellFormed` the edge list has no duplicate edges in
either orientation, so the sublist's length is `|E'|` and the edge list's length is `|E|`.
`G' = (V, E')` is `edgeGraph n E'` on all `n` vertices; "connected" is Mathlib's
`SimpleGraph.Connected` and "bipartite" Mathlib's `SimpleGraph.IsBipartite` (2-colorable).

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.
-/

/-- An instance: vertex count `n` (vertices `Fin n`), edge list, bound `K`. -/
abbrev ConnectedBipartiteSubgraphInstance := ℕ × List (ℕ × ℕ) × ℕ

/-- Well-formedness of an instance: the edge list describes a simple graph on `Fin n` (no
duplicate edges in either orientation, no self-loops, endpoints in range), and
`0 < K ≤ |E|`, the length of the edge list. -/
def WellFormed (i : ConnectedBipartiteSubgraphInstance) : Prop :=
  (i.2.1.Nodup ∧ ∀ e ∈ i.2.1, e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ i.2.1) ∧
    0 < i.2.2 ∧ i.2.2 ≤ i.2.1.length

/-- Some sublist `E'` of the edge list with at least `K` entries spans a connected bipartite
subgraph `(V, E')`. -/
def ConnectedBipartiteSubgraphFeasible (i : ConnectedBipartiteSubgraphInstance) : Prop :=
  ∃ es : List (ℕ × ℕ), es.Sublist i.2.1 ∧ i.2.2 ≤ es.length ∧
    (Cslib.Complexity.Karp.edgeGraph i.1 es).Connected ∧
      (Cslib.Complexity.Karp.edgeGraph i.1 es).IsBipartite

open Classical in
/-- CONNECTED BIPARTITE SUBGRAPH as a decision problem over bitstrings. -/
noncomputable def connectedBipartiteSubgraphDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := ConnectedBipartiteSubgraphInstance) x with
  | some i => decide (WellFormed i ∧ ConnectedBipartiteSubgraphFeasible i)
  | none => false

section Helpers

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.Karp (edgeGraph)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open Cslib.Complexity.PolynomialEncoding.StreamScan (polyAppend polyDelimit)

/-! ### The check on decoded data -/

/-- The certificate `(r, s, t, V, T, U, A, R, S)`. -/
private abbrev Certificate :=
  ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)

/-- An edge has distinct endpoints below `n`. -/
private def edgeOk (n : ℕ) (e : ℕ × ℕ) : Bool :=
  decide (e.1 < n) && decide (e.2 < n) && !decide (e.1 = e.2)

/-- Two tagged edges: equal edges carry equal tags, and the second is not the reverse of the
first. -/
private def pairOk (a : ℕ × ℕ) (b : ℕ) (a' : ℕ × ℕ) (b' : ℕ) : Bool :=
  (!(decide (a.1 = a'.1) && decide (a.2 = a'.2)) || decide (b = b')) &&
    !(decide (a'.1 = a.2) && decide (a'.2 = a.1))

/-- One tagged edge against all tagged edges. -/
private def rowOk (E : List (ℕ × ℕ)) (T : List ℕ) (a : ℕ × ℕ) (b : ℕ) : Bool :=
  decide (E.length = T.length) && (E.zip T).all fun q => pairOk a b q.1 q.2

/-- All pairs of tagged edges. -/
private def pairsOk (E : List (ℕ × ℕ)) (T : List ℕ) : Bool :=
  decide (E.length = T.length) && (E.zip T).all fun p => rowOk E T p.1 p.2

/-- Strict comparison. -/
private def lt2 (a b : ℕ) : Bool := decide (a < b)

/-- Two lists of the same length, compared entrywise. -/
private def chainOk (xs ys : List ℕ) : Bool :=
  decide (xs.length = ys.length) && (xs.zip ys).all fun p => lt2 p.1 p.2

/-- Equality of the pairs `e` and `s`. -/
private def eqP (s e : ℕ × ℕ) : Bool := decide (e.1 = s.1) && decide (e.2 = s.2)

/-- The pair `s` is an entry of `E`. -/
private def memE (E : List (ℕ × ℕ)) (s : ℕ × ℕ) : Bool := E.any (eqP s)

/-- Equality with `c`. -/
private def isA (c a : ℕ) : Bool := decide (a = c)

/-- An edge has exactly one endpoint in `A`. -/
private def bipOk (A : List ℕ) (e : ℕ × ℕ) : Bool :=
  A.any (isA e.1) != A.any (isA e.2)

/-- A record of the vertex `r`. -/
private def recIs (r : ℕ) (p : ℕ × ℕ) : Bool := decide (p.1 = r)

/-- A record of a vertex below `n`. -/
private def recLt (n : ℕ) (p : ℕ × ℕ) : Bool := decide (p.1 < n)

/-- The edge `e` joins `a` and `b`. -/
private def joins (e : ℕ × ℕ) (a b : ℕ) : Bool :=
  (decide (e.1 = a) && decide (e.2 = b)) || (decide (e.1 = b) && decide (e.2 = a))

/-- `joins` with the edge last. -/
private def joinsPred (a b : ℕ) (e : ℕ × ℕ) : Bool := joins e a b

/-- The record `q` has a smaller tag than `p` and is joined to it by an edge. -/
private def pred (E : List (ℕ × ℕ)) (p q : ℕ × ℕ) : Bool :=
  decide (q.2 < p.2) && E.any (joinsPred q.1 p.1)

/-- The record `p` is the root or has a predecessor. -/
private def recOk (r : ℕ) (E : List (ℕ × ℕ)) (R : List (ℕ × ℕ)) (p : ℕ × ℕ) : Bool :=
  decide (p.1 = r) || R.any (pred E p)

/-- The vertex `v` has a record. -/
private def covOk (R : List (ℕ × ℕ)) (v : ℕ) : Bool := R.any (recIs v)

/-- The check of a certificate `(r, sc, tb, V, T, U, A, R, S)` against an instance
`(n, E, K)`. -/
private def checkWith (n K : ℕ) (E : List (ℕ × ℕ)) (r sc tb : ℕ) (V T U A : List ℕ)
    (R S : List (ℕ × ℕ)) : Bool :=
  E.all (edgeOk n) && pairsOk E T && chainOk (0 :: T) (T ++ [tb]) &&
    chainOk V (V.tail ++ [n]) && decide (V.length = n) && S.all (memE E) && pairsOk S U &&
    chainOk (0 :: U) (U ++ [tb]) && S.all (bipOk A) && decide (0 < K) &&
    decide (S.length = sc) && !decide (sc < K) && decide (r < n) && R.all (recLt n) &&
    R.all (recOk r S R) && V.all (covOk R)

/-! ### Soundness -/

private theorem exists_mem_zip {X Y : Type} :
    ∀ (xs : List X) (ys : List Y), xs.length ≤ ys.length → ∀ x ∈ xs, ∃ y, (x, y) ∈ xs.zip ys
  | [], _, _, x, hx => by simp at hx
  | _ :: _, [], h, _, _ => by simp at h
  | a :: xs, b :: ys, h, x, hx => by
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨b, by simp⟩
    · obtain ⟨y, hy⟩ := exists_mem_zip xs ys (by simpa using h) x hx
      exact ⟨y, by simp [hy]⟩

private theorem nodup_of_tags :
    ∀ (E : List (ℕ × ℕ)) (T : List ℕ), E.length = T.length → T.Nodup →
      (∀ p ∈ E.zip T, ∀ q ∈ E.zip T, p.1 = q.1 → p.2 = q.2) → E.Nodup
  | [], _, _, _, _ => List.nodup_nil
  | _ :: _, [], h, _, _ => by simp at h
  | e :: E, t :: T, hl, hT, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    rw [List.nodup_cons] at hT ⊢
    refine ⟨fun he => ?_, nodup_of_tags E T hl hT.2 fun p hp q hq =>
      h p (by simp [hp]) q (by simp [hq])⟩
    obtain ⟨t', ht'⟩ := exists_mem_zip E T hl.le e he
    have htt : t = t' := h (e, t) (by simp) (e, t') (by simp [ht']) rfl
    exact hT.1 (by rw [htt]; exact (List.of_mem_zip ht').2)

private theorem chain_sound :
    ∀ (ts : List ℕ) (a b : ℕ), (∀ p ∈ (a :: ts).zip (ts ++ [b]), p.1 < p.2) →
      a < b ∧ (∀ t ∈ ts, a < t ∧ t < b) ∧ ts.Pairwise (· < ·)
  | [], a, b, h => by
    have := h (a, b) (by simp)
    exact ⟨this, by simp, by simp⟩
  | t :: ts, a, b, h => by
    simp only [List.cons_append, List.zip_cons_cons, List.mem_cons, forall_eq_or_imp] at h
    obtain ⟨hat, h'⟩ := h
    have h'' : ∀ p ∈ (t :: ts).zip (ts ++ [b]), p.1 < p.2 := by
      cases ts with
      | nil => simpa using h'
      | cons u us => simpa [List.zip_cons_cons] using h'
    obtain ⟨htb, hts, hpw⟩ := chain_sound ts t b h''
    refine ⟨by omega, fun x hx => ?_, List.pairwise_cons.2 ⟨fun x hx => (hts x hx).1, hpw⟩⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨hat, htb⟩
    · have := hts x hx
      omega

private theorem chainOk_iff (xs ys : List ℕ) :
    chainOk xs ys = true ↔ xs.length = ys.length ∧ ∀ p ∈ xs.zip ys, p.1 < p.2 := by
  simp [chainOk, lt2, List.all_eq_true]

private theorem cover_of_chain {V : List ℕ} {n : ℕ} (hc : chainOk V (V.tail ++ [n]) = true)
    (hlen : V.length = n) : ∀ v < n, v ∈ V := by
  rw [chainOk_iff] at hc
  cases V with
  | nil => simp at hc
  | cons v0 vs =>
    obtain ⟨h0, hvs, hpw⟩ := chain_sound vs v0 n hc.2
    have hnd : (v0 :: vs).Nodup :=
      (List.pairwise_cons.2 ⟨fun x hx => (hvs x hx).1, hpw⟩).imp (fun h => ne_of_lt h)
    have hlt : ∀ v ∈ v0 :: vs, v < n := by
      intro v hv
      rcases List.mem_cons.1 hv with rfl | hv
      · exact h0
      · exact (hvs v hv).2
    have hsub : (v0 :: vs).toFinset ⊆ Finset.range n := fun v hv =>
      Finset.mem_range.2 (hlt v (List.mem_toFinset.1 hv))
    have hcard : (Finset.range n).card ≤ (v0 :: vs).toFinset.card := by
      rw [List.toFinset_card_of_nodup hnd, hlen, Finset.card_range]
    have heq := Finset.eq_of_subset_of_card_le hsub hcard
    intro v hv
    rw [← List.mem_toFinset, heq]
    exact Finset.mem_range.2 hv

private theorem pairOk_tag {a : ℕ × ℕ} {b : ℕ} {a' : ℕ × ℕ} {b' : ℕ}
    (h : pairOk a b a' b' = true) : a = a' → b = b' := by
  intro hab
  subst hab
  simp only [pairOk, decide_true, Bool.and_self, Bool.not_true, Bool.false_or,
    Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

private theorem pairOk_rev {a : ℕ × ℕ} {b : ℕ} {a' : ℕ × ℕ} {b' : ℕ}
    (h : pairOk a b a' b' = true) : ¬ (a'.1 = a.2 ∧ a'.2 = a.1) := by
  intro h'
  simp [pairOk, h'.1, h'.2] at h

private theorem joins_iff {e : ℕ × ℕ} {a b : ℕ} :
    joins e a b = true ↔ (e.1 = a ∧ e.2 = b) ∨ (e.1 = b ∧ e.2 = a) := by
  simp [joins]

/-- Tagged pairs pass `pairsOk`: the tags force distinct entries. -/
private theorem nodup_of_pairsOk {E : List (ℕ × ℕ)} {T : List ℕ} {tb : ℕ}
    (h : pairsOk E T = true) (hc : chainOk (0 :: T) (T ++ [tb]) = true) :
    E.length = T.length ∧ E.Nodup ∧ ∀ p ∈ E.zip T, ∀ q ∈ E.zip T,
      pairOk p.1 p.2 q.1 q.2 = true := by
  simp only [pairsOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨hlen, hpairs⟩ := h
  have hpair : ∀ p ∈ E.zip T, ∀ q ∈ E.zip T, pairOk p.1 p.2 q.1 q.2 = true := by
    intro p hp q hq
    have := hpairs p hp
    simp only [rowOk, Bool.and_eq_true, List.all_eq_true] at this
    exact this.2 q hq
  have hTnd : T.Nodup := by
    rw [chainOk_iff] at hc
    obtain ⟨-, -, hpw⟩ := chain_sound T 0 tb hc.2
    exact hpw.imp (fun h => ne_of_lt h)
  exact ⟨hlen, nodup_of_tags E T hlen hTnd fun p hp q hq => pairOk_tag (hpair p hp q hq),
    hpair⟩

/-- The adjacency of the subgraph spanned by the entries of `E` that occur in `S`. -/
private theorem adj_of_joins {n : ℕ} {E S : List (ℕ × ℕ)}
    (hE : ∀ e ∈ E, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) (hSE : ∀ s ∈ S, s ∈ E) {e : ℕ × ℕ}
    (he : e ∈ S) {u v : Fin n} (h : joins e u.val v.val = true) :
    (edgeGraph n (E.filter fun e => decide (e ∈ S))).Adj u v := by
  have hmem : e ∈ E.filter fun e => decide (e ∈ S) :=
    List.mem_filter.2 ⟨hSE e he, decide_eq_true he⟩
  have hne := (hE e (hSE e he)).2.2
  change u ≠ v ∧ ((u.val, v.val) ∈ E.filter (fun e => decide (e ∈ S)) ∨
    (v.val, u.val) ∈ E.filter (fun e => decide (e ∈ S)))
  rcases joins_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨fun huv => hne (by rw [h1, h2, huv]), Or.inl ?_⟩
    rw [← h1, ← h2]
    exact hmem
  · refine ⟨fun huv => hne (by rw [h1, h2, huv]), Or.inr ?_⟩
    rw [← h1, ← h2]
    exact hmem

/-- **Soundness.** A passing certificate gives a well-formed instance with a connected bipartite
spanning subgraph of at least `K` edges. -/
private theorem check_sound {n K : ℕ} {E : List (ℕ × ℕ)} {r sc tb : ℕ} {V T U A : List ℕ}
    {R S : List (ℕ × ℕ)} (h : checkWith n K E r sc tb V T U A R S = true) :
    WellFormed (n, E, K) ∧ ConnectedBipartiteSubgraphFeasible (n, E, K) := by
  classical
  simp only [checkWith, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩,
    h14⟩, h15⟩, h16⟩ := h
  have hE : ∀ e ∈ E, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 := by
    intro e he
    have := List.all_eq_true.1 h1 e he
    simp only [edgeOk, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      decide_eq_false_iff_not] at this
    exact ⟨this.1.1, this.1.2, this.2⟩
  obtain ⟨hlen, hEnd, hpair⟩ := nodup_of_pairsOk h2 h3
  have hrev : ∀ e ∈ E, (e.2, e.1) ∉ E := by
    intro e he he'
    obtain ⟨t, ht⟩ := exists_mem_zip E T hlen.le e he
    obtain ⟨t', ht'⟩ := exists_mem_zip E T hlen.le _ he'
    exact pairOk_rev (hpair _ ht _ ht') ⟨rfl, rfl⟩
  have hV := cover_of_chain h4 (by simpa using h5)
  have hSE : ∀ s ∈ S, s ∈ E := by
    intro s hs
    have := List.all_eq_true.1 h6 s hs
    simp only [memE, eqP, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at this
    obtain ⟨e, he, h1', h2'⟩ := this
    have : e = s := Prod.ext h1' h2'
    rw [← this]
    exact he
  obtain ⟨-, hSnd, -⟩ := nodup_of_pairsOk h7 h8
  have hK0 : 0 < K := by simpa using h10
  have hSsc : S.length = sc := by simpa using h11
  have hscK : K ≤ sc := by simpa using h12
  have hrn : r < n := by simpa using h13
  have hRlt : ∀ p ∈ R, p.1 < n := fun p hp => by
    simpa [recLt] using List.all_eq_true.1 h14 p hp
  set es := E.filter fun e => decide (e ∈ S) with hes
  have hSes : S.length ≤ es.length :=
    (List.Nodup.subperm hSnd fun s hs => List.mem_filter.2 ⟨hSE s hs, decide_eq_true hs⟩).length_le
  have hesE : es.length ≤ E.length := List.length_filter_le _ _
  have hmem_es : ∀ e ∈ es, e ∈ S := fun e he => by
    simpa using (List.mem_filter.1 he).2
  refine ⟨⟨⟨hEnd, fun e he => ⟨(hE e he).1, (hE e he).2.1, (hE e he).2.2, hrev e he⟩⟩,
    hK0, by dsimp only; omega⟩, es, List.filter_sublist, by dsimp only; omega, ?_, ?_⟩
  · -- Connectivity: every record reaches the root.
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    let ρ : Fin n := ⟨r, hrn⟩
    have hreach : ∀ d, ∀ (p : ℕ × ℕ) (hp : p ∈ R), p.2 = d →
        (edgeGraph n es).Reachable ρ ⟨p.1, hRlt p hp⟩ := by
      intro d
      induction d using Nat.strong_induction_on with
      | _ d ih =>
        intro p hp hpd
        have hrec := List.all_eq_true.1 h15 p hp
        simp only [recOk, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at hrec
        rcases hrec with hpr | ⟨q, hq, hpq⟩
        · have : (⟨p.1, hRlt p hp⟩ : Fin n) = ρ := Fin.ext hpr
          rw [this]
        · simp only [pred, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at hpq
          obtain ⟨hlt, e, he, hjoin⟩ := hpq
          refine (ih q.2 (hpd ▸ hlt) q hq rfl).trans (SimpleGraph.Adj.reachable ?_)
          exact adj_of_joins hE hSE he hjoin
    refine ⟨ρ, fun w => ?_⟩
    have hw := List.all_eq_true.1 h16 w.val (hV w.val w.isLt)
    simp only [covOk, recIs, List.any_eq_true, decide_eq_true_eq] at hw
    obtain ⟨p, hp, hpw⟩ := hw
    have := hreach p.2 p hp rfl
    have e : (⟨p.1, hRlt p hp⟩ : Fin n) = w := Fin.ext hpw
    rwa [e] at this
  · -- The bipartition.
    refine ⟨SimpleGraph.Coloring.mk (fun v => if A.any (isA v.val) then 1 else 0) ?_⟩
    intro u v huv
    change u ≠ v ∧ ((u.val, v.val) ∈ es ∨ (v.val, u.val) ∈ es) at huv
    have key : ∀ e ∈ es, ∀ a b : Fin n, e = (a.val, b.val) →
        (if A.any (isA a.val) then (1 : Fin 2) else 0) ≠
          (if A.any (isA b.val) then (1 : Fin 2) else 0) := by
      intro e he a b hab
      have := List.all_eq_true.1 h9 e (hmem_es e he)
      rw [hab] at this
      simp only [bipOk] at this
      cases ha : A.any (isA a.val) <;> cases hb : A.any (isA b.val) <;> simp_all
    rcases huv.2 with h | h
    · exact key _ h u v rfl
    · exact (key _ h v u rfl).symm

/-! ### Completeness -/

/-- A connected spanning subgraph forces every vertex other than a root to be an endpoint of an
edge, so `n ≤ 2 |es| + 1`. -/
private theorem vertex_bound {n : ℕ} {es : List (ℕ × ℕ)} (hc : (edgeGraph n es).Connected) :
    n ≤ 2 * es.length + 1 := by
  classical
  obtain ⟨r⟩ := hc.nonempty
  let endpoints := (es.flatMap fun e => [e.1, e.2]).toFinset
  have endpoint_of_adj (u v : Fin n) (h : (edgeGraph n es).Adj u v) :
      v.val ∈ endpoints := by
    change u ≠ v ∧ ((u.val, v.val) ∈ es ∨ (v.val, u.val) ∈ es) at h
    change v.val ∈ (es.flatMap fun e => [e.1, e.2]).toFinset
    simp only [List.mem_toFinset, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
    rcases h.2 with h | h
    · exact ⟨(u.val, v.val), h, Or.inr rfl⟩
    · exact ⟨(v.val, u.val), h, Or.inl rfl⟩
  have cover : (Finset.univ : Finset (Fin n)).image Fin.val ⊆ insert r.val endpoints := by
    intro v hv
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hv
    by_cases he : v = r
    · simp [he]
    · apply Finset.mem_insert_of_mem
      have hs := SimpleGraph.mem_support_of_reachable he (hc v r)
      obtain ⟨u, hu⟩ := (SimpleGraph.mem_support _).mp hs
      exact endpoint_of_adj u v hu.symm
  have hcard := Finset.card_le_card cover
  have he : endpoints.card ≤ 2 * es.length := by
    calc
      endpoints.card ≤ (es.flatMap fun e => [e.1, e.2]).length :=
        List.toFinset_card_le _
      _ = 2 * es.length := by
        induction es with
        | nil => simp
        | cons e es ih => simp; omega
  have hins := Finset.card_insert_le r.val endpoints
  rw [Finset.card_image_of_injective _ Fin.val_injective] at hcard
  simp only [Finset.card_univ, Fintype.card_fin] at hcard
  omega

private theorem chain_range' :
    ∀ (k a s b : ℕ), s = a + 1 → s + k ≤ b →
      ∀ p ∈ (a :: List.range' s k).zip (List.range' s k ++ [b]), p.1 < p.2
  | 0, a, s, b, hs, hb, p, hp => by
    simp only [List.range'_zero, List.nil_append, List.zip_cons_cons, List.zip_nil_left,
      List.mem_singleton] at hp
    subst hp
    simp only
    omega
  | k + 1, a, s, b, hs, hb, p, hp => by
    simp only [List.range'_succ, List.cons_append, List.zip_cons_cons, List.mem_cons] at hp
    rcases hp with rfl | hp
    · simp only
      omega
    · exact chain_range' k s (s + 1) b rfl (by omega) p (by simpa using hp)

private theorem zip_snd_unique {X Y : Type} :
    ∀ (xs : List X) (ys : List Y), xs.Nodup → ∀ p ∈ xs.zip ys, ∀ q ∈ xs.zip ys,
      p.1 = q.1 → p.2 = q.2
  | [], _, _, p, hp, _, _, _ => by simp at hp
  | _ :: _, [], _, p, hp, _, _, _ => by simp at hp
  | x :: xs, y :: ys, hnd, p, hp, q, hq, hpq => by
    rw [List.nodup_cons] at hnd
    simp only [List.zip_cons_cons, List.mem_cons] at hp hq
    rcases hp with rfl | hp <;> rcases hq with rfl | hq
    · rfl
    · have hm := (List.of_mem_zip hq).1
      simp only at hpq
      rw [← hpq] at hm
      exact absurd hm hnd.1
    · have hm := (List.of_mem_zip hp).1
      simp only at hpq
      rw [hpq] at hm
      exact absurd hm hnd.1
    · exact zip_snd_unique xs ys hnd.2 p hp q hq hpq

private theorem pairOk_of {a : ℕ × ℕ} {b : ℕ} {a' : ℕ × ℕ} {b' : ℕ} (h1 : a = a' → b = b')
    (h2 : ¬ (a'.1 = a.2 ∧ a'.2 = a.1)) : pairOk a b a' b' = true := by
  obtain ⟨x, y⟩ := a
  obtain ⟨x', y'⟩ := a'
  simp only [Prod.mk.injEq] at h1
  simp only at h2
  simp only [pairOk, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_true_eq]
  tauto

/-- A duplicate-free list of edges, none reversed in `E ⊇ L`, passes `pairsOk` with consecutive
tags. -/
private theorem pairsOk_range {n : ℕ} {E L : List (ℕ × ℕ)} (hnd : L.Nodup)
    (hLE : ∀ e ∈ L, e ∈ E)
    (hE : ∀ e ∈ E, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ E) :
    pairsOk L (List.range' 1 L.length) = true := by
  have hTl : L.length = (List.range' 1 L.length).length := by simp
  simp only [pairsOk, rowOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨hTl, fun p hp => ⟨hTl, fun q hq =>
    pairOk_of (fun hpq => zip_snd_unique L _ hnd p hp q hq hpq) ?_⟩⟩
  rintro ⟨h1', h2'⟩
  have hq1 := hLE _ (List.of_mem_zip hq).1
  have hp1 := hLE _ (List.of_mem_zip hp).1
  apply (hE p.1 hp1).2.2.2
  have : (p.1.2, p.1.1) = q.1 := Prod.ext h1'.symm h2'.symm
  rw [this]
  exact hq1

private theorem length_encode_pair {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (a : α) (b : β) :
    (bitEncode (a, b)).length = 2 * (bitEncode a).length + 1 + (bitEncode b).length := by
  change (delimit (bitEncode a) ++ bitEncode b).length = _
  rw [List.length_append, length_delimit]

private theorem length_encode_pairs_le (T : List (ℕ × ℕ)) (a b : ℕ)
    (h : ∀ p ∈ T, p.1.size ≤ a ∧ p.2.size ≤ b) :
    (bitEncode T).length ≤ T.length * (4 * a + 2 * b + 3) := by
  induction T with
  | nil => change (0 : ℕ) ≤ _; exact Nat.zero_le _
  | cons p T ih =>
    have hp := h p (by simp)
    have hT := ih fun q hq => h q (by simp [hq])
    change (delimit (bitEncode p) ++ bitEncode T).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.bitEncode_pair_nat_length,
      List.length_cons, Nat.add_mul]
    omega

/-- **Completeness.** A well-formed instance with a connected bipartite spanning subgraph of at
least `K` edges has a passing certificate, of length at most `1000 (|x| + 1)²` on an
encoding `x`. -/
private theorem check_complete {x : List Bool} {n K : ℕ} {E : List (ℕ × ℕ)}
    (hx : bitDecode x = some (n, E, K)) (hw : WellFormed (n, E, K))
    (hf : ConnectedBipartiteSubgraphFeasible (n, E, K)) :
    ∃ c : Certificate, checkWith n K E c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2.1
      c.2.2.2.2.2.2.1 c.2.2.2.2.2.2.2.1 c.2.2.2.2.2.2.2.2 = true ∧
      (bitEncode c).length ≤ 1000 * (x.length + 1) ^ 2 := by
  classical
  obtain ⟨⟨hnd, hE⟩, hK0, -⟩ := hw
  obtain ⟨es, hsub, hKes, hc, ⟨col⟩⟩ := hf
  dsimp only at hE hK0 hKes hsub hc col
  have hesE : ∀ e ∈ es, e ∈ E := fun e he => hsub.subset he
  have hesnd : es.Nodup := hsub.nodup hnd
  have hesl : es.length ≤ E.length := hsub.length_le
  have hvb := vertex_bound hc
  obtain ⟨ρ⟩ := hc.nonempty
  let tag : Fin n → ℕ := fun v => (edgeGraph n es).dist ρ v
  let R : List (ℕ × ℕ) := (List.finRange n).map fun v => (v.val, tag v)
  let A : List ℕ := ((List.finRange n).filter fun v => decide (col v = 1)).map Fin.val
  let V : List ℕ := List.range' 0 n
  let T : List ℕ := List.range' 1 E.length
  let U : List ℕ := List.range' 1 es.length
  have hmemR : ∀ p ∈ R, ∃ v : Fin n, p = (v.val, tag v) := by
    intro p hp
    obtain ⟨v, -, rfl⟩ := List.mem_map.1 hp
    exact ⟨v, rfl⟩
  have hvR : ∀ v : Fin n, (v.val, tag v) ∈ R := fun v =>
    List.mem_map.2 ⟨v, List.mem_finRange v, rfl⟩
  have hRlen : R.length = n := by simp [R]
  have htag : ∀ v, tag v ≤ n := by
    intro v
    obtain ⟨p, hp, hpl⟩ := (hc.preconnected ρ v).exists_path_of_dist
    have hlt := hp.length_lt_natCard
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at hlt
    have : tag v = p.length := hpl.symm
    omega
  have h1 : E.all (edgeOk n) = true := List.all_eq_true.2 fun e he => by
    obtain ⟨a, b, c, -⟩ := hE e he
    simp [edgeOk, a, b, c]
  have h2 : pairsOk E T = true := pairsOk_range hnd (fun e he => he) hE
  have h3 : chainOk (0 :: T) (T ++ [E.length + 1]) = true :=
    (chainOk_iff _ _).2 ⟨by simp [T], chain_range' E.length 0 1 (E.length + 1) rfl (by omega)⟩
  have h4 : chainOk V (V.tail ++ [n]) = true := by
    obtain ⟨k, hk⟩ : ∃ k, n = k + 1 := ⟨n - 1, by have := ρ.isLt; omega⟩
    have hV : V = 0 :: List.range' 1 k := by simp [V, hk, List.range'_succ]
    rw [hV, List.tail_cons]
    exact (chainOk_iff _ _).2 ⟨by simp [hk], chain_range' k 0 1 n rfl (by omega)⟩
  have h5 : decide (V.length = n) = true := by simp [V]
  have h6 : es.all (memE E) = true := List.all_eq_true.2 fun s hs => by
    simp only [memE, List.any_eq_true]
    exact ⟨s, hesE s hs, by simp [eqP]⟩
  have h7 : pairsOk es U = true := pairsOk_range hesnd hesE hE
  have h8 : chainOk (0 :: U) (U ++ [E.length + 1]) = true :=
    (chainOk_iff _ _).2 ⟨by simp [U], chain_range' es.length 0 1 (E.length + 1) rfl (by omega)⟩
  have key : ∀ a b : Fin 2, a ≠ b → (decide (a = 1) != decide (b = 1)) = true := by decide
  have hA : ∀ (x : ℕ) (hx : x < n), A.any (isA x) = decide (col ⟨x, hx⟩ = 1) := by
    intro x hx
    apply Bool.eq_iff_iff.2
    rw [List.any_eq_true, decide_eq_true_iff]
    constructor
    · rintro ⟨y, hy, hyx⟩
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hy
      have hv1 := (List.mem_filter.1 hv).2
      have hvx : v.val = x := by simpa [isA] using hyx
      have : v = ⟨x, hx⟩ := Fin.ext hvx
      subst this
      simpa using hv1
    · intro h
      exact ⟨x, List.mem_map.2 ⟨⟨x, hx⟩, List.mem_filter.2 ⟨List.mem_finRange _,
        by simpa using h⟩, rfl⟩, by simp [isA]⟩
  have h9 : es.all (bipOk A) = true := List.all_eq_true.2 fun e he => by
    obtain ⟨a, b, c, -⟩ := hE e (hesE e he)
    have hadj : (edgeGraph n es).Adj ⟨e.1, a⟩ ⟨e.2, b⟩ :=
      ⟨fun h => c (congrArg Fin.val h), Or.inl he⟩
    simp only [bipOk, hA e.1 a, hA e.2 b]
    exact key _ _ (col.valid hadj)
  have h10 : decide (0 < K) = true := decide_eq_true hK0
  have h12 : (!decide (es.length < K)) = true := by simpa using hKes
  have h13 : decide (ρ.val < n) = true := decide_eq_true ρ.isLt
  have h14 : R.all (recLt n) = true := List.all_eq_true.2 fun p hp => by
    obtain ⟨v, rfl⟩ := hmemR p hp
    simp [recLt]
  have h15 : R.all (recOk ρ.val es R) = true := List.all_eq_true.2 fun p hp => by
    obtain ⟨v, rfl⟩ := hmemR p hp
    simp only [recOk, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true]
    by_cases hvr : v = ρ
    · left
      rw [hvr]
    · right
      obtain ⟨w, hw⟩ := (hc.preconnected v ρ).exists_walk_length_eq_dist
      cases w with
      | nil => exact absurd rfl hvr
      | @cons _ s' _ hadj q =>
        have hq := SimpleGraph.dist_le q
        rw [SimpleGraph.Walk.length_cons] at hw
        refine ⟨(s'.val, tag s'), hvR s', ?_⟩
        simp only [pred, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true]
        constructor
        · calc tag s' = (edgeGraph n es).dist ρ s' := rfl
            _ = (edgeGraph n es).dist s' ρ := SimpleGraph.dist_comm
            _ ≤ q.length := hq
            _ < q.length + 1 := Nat.lt_succ_self _
            _ = (edgeGraph n es).dist v ρ := hw
            _ = (edgeGraph n es).dist ρ v := SimpleGraph.dist_comm
        · have hadj' : v ≠ s' ∧ ((v.val, s'.val) ∈ es ∨ (s'.val, v.val) ∈ es) := hadj
          rcases hadj'.2 with he | he
          · exact ⟨_, he, by simp [joinsPred, joins]⟩
          · exact ⟨_, he, by simp [joinsPred, joins]⟩
  have h16 : V.all (covOk R) = true := List.all_eq_true.2 fun v hv => by
    have hvn : v < n := by
      simp only [V, List.mem_range'_1] at hv
      omega
    simp only [covOk, List.any_eq_true]
    exact ⟨(v, tag ⟨v, hvn⟩), hvR ⟨v, hvn⟩, by simp [recIs]⟩
  refine ⟨(ρ.val, es.length, E.length + 1, V, T, U, A, R, es), ?_, ?_⟩
  · dsimp only
    simp only [checkWith, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h12, h13, h14, h15, h16,
      decide_true, Bool.and_self]
  · -- The certificate is short.
    have hm : E.length ≤ x.length :=
      Cslib.Complexity.PolynomialEncoding.decoded_middle_list_length_le hx
    set B := n + E.length + 1 with hB
    have hsz : ∀ a, a ≤ B → a.size ≤ B := fun a ha =>
      Nat.size_le.2 (lt_of_le_of_lt ha B.lt_two_pow_self)
    have hlist : ∀ as : List ℕ, as.length ≤ B → (∀ a ∈ as, a ≤ B) →
        (bitEncode as).length ≤ B * (2 * B + 1) := fun as hl ha =>
      ((Cslib.Complexity.PolynomialEncoding.list_nat_encode_length_le as B
        fun a h => hsz a (ha a h))).trans (Nat.mul_le_mul_right _ hl)
    have hr := hsz ρ.val (by have := ρ.isLt; omega)
    have hsc := hsz es.length (by omega)
    have htb := hsz (E.length + 1) (by omega)
    have hVl := hlist V (by simp [V]; omega) fun a ha => by
      simp only [V, List.mem_range'_1] at ha
      omega
    have hTl := hlist T (by simp [T]; omega) fun a ha => by
      simp only [T, List.mem_range'_1] at ha
      omega
    have hUl := hlist U (by simp [U]; omega) fun a ha => by
      simp only [U, List.mem_range'_1] at ha
      omega
    have hAl := hlist A (by
      have := List.length_filter_le (fun v : Fin n => decide (col v = 1)) (List.finRange n)
      simp only [A, List.length_map]
      simp only [List.length_finRange] at this
      omega) fun a ha => by
        obtain ⟨v, -, rfl⟩ := List.mem_map.1 ha
        have := v.isLt
        omega
    have hRl : (bitEncode R).length ≤ B * (4 * B + 2 * B + 3) :=
      (length_encode_pairs_le R B B fun p hp => by
        obtain ⟨v, rfl⟩ := hmemR p hp
        exact ⟨hsz _ (by have := v.isLt; omega), hsz _ (by have := htag v; omega)⟩).trans
        (Nat.mul_le_mul_right _ (by omega))
    have hSl : (bitEncode es).length ≤ B * (4 * B + 2 * B + 3) :=
      (length_encode_pairs_le es B B fun p hp => by
        obtain ⟨a, b, -⟩ := hE p (hesE p hp)
        exact ⟨hsz _ (by omega), hsz _ (by omega)⟩).trans
        (Nat.mul_le_mul_right _ (by omega))
    simp only [length_encode_pair, BinaryNatEncoding.length_bitEncode]
    have hX : B ≤ 3 * x.length + 2 := by omega
    have hXX : B * B ≤ (3 * x.length + 2) * (3 * x.length + 2) := Nat.mul_le_mul hX hX
    nlinarith

/-! ### The check on raw bit strings -/

/-- The edge `e` joins `a` and `b`, on raw bit strings. -/
private def joinsRaw (e a b : List Bool) : Bool :=
  (decide (decodeNat (firstFrame e) = decodeNat a) &&
      decide (decodeNat (afterFrame e) = decodeNat b)) ||
    (decide (decodeNat (firstFrame e) = decodeNat b) &&
      decide (decodeNat (afterFrame e) = decodeNat a))

/-- An edge `e`, read on `N`. -/
private def edgeOkRaw (N e : List Bool) : Bool :=
  decide (decodeNat (firstFrame e) < decodeNat N) &&
    decide (decodeNat (afterFrame e) < decodeNat N) &&
    !decide (decodeNat (firstFrame e) = decodeNat (afterFrame e))

/-- A tagged edge `(e, t)`, read on `delimit a ++ b`. -/
private def pairOkRaw (c e t : List Bool) : Bool :=
  (!(decide (decodeNat (firstFrame (firstFrame c)) = decodeNat (firstFrame e)) &&
      decide (decodeNat (afterFrame (firstFrame c)) = decodeNat (afterFrame e))) ||
    decide (decodeNat (afterFrame c) = decodeNat t)) &&
  !(decide (decodeNat (firstFrame e) = decodeNat (afterFrame (firstFrame c))) &&
    decide (decodeNat (afterFrame e) = decodeNat (firstFrame (firstFrame c))))

/-- A tagged edge `(e, t)` against all tagged edges, read on `delimit E ++ T`. -/
private def rowRaw (c e t : List Bool) : Bool :=
  all2 pairOkRaw (delimit e ++ t) (firstFrame c) (afterFrame c)

/-- Strict comparison on raw bit strings. -/
private def ltRaw (_ a b : List Bool) : Bool := decide (decodeNat a < decodeNat b)

/-- Equality of the pairs `e` and `c` on raw bit strings. -/
private def eqPRaw (c e : List Bool) : Bool :=
  decide (decodeNat (firstFrame e) = decodeNat (firstFrame c)) &&
    decide (decodeNat (afterFrame e) = decodeNat (afterFrame c))

/-- The pair `s` is an entry of the edge list `c`. -/
private def memERaw (c s : List Bool) : Bool := anyF eqPRaw s c

/-- Equality with `c` on raw bit strings. -/
private def eqRaw (c a : List Bool) : Bool := decide (decodeNat a = decodeNat c)

/-- An edge `e` with exactly one endpoint in `A`. -/
private def bipRaw (A e : List Bool) : Bool :=
  anyF eqRaw (firstFrame e) A != anyF eqRaw (afterFrame e) A

/-- A record `p` of the vertex `c`. -/
private def recIsRaw (c p : List Bool) : Bool := decide (decodeNat (firstFrame p) = decodeNat c)

/-- A record `p` of a vertex below `N`. -/
private def recLtRaw (N p : List Bool) : Bool := decide (decodeNat (firstFrame p) < decodeNat N)

/-- An edge `e` joining `a` and `b`, read on `delimit a ++ b`. -/
private def joinsPredRaw (c e : List Bool) : Bool := joinsRaw e (firstFrame c) (afterFrame c)

/-- A predecessor `q` of the record `p`, read on `delimit p ++ S`. -/
private def predRaw (c q : List Bool) : Bool :=
  decide (decodeNat (afterFrame q) < decodeNat (afterFrame (firstFrame c))) &&
    anyF joinsPredRaw (delimit (firstFrame q) ++ firstFrame (firstFrame c)) (afterFrame c)

/-- A record `p`, read on `delimit r ++ (delimit S ++ R)`. -/
private def recOkRaw (c p : List Bool) : Bool :=
  decide (decodeNat (firstFrame p) = decodeNat (firstFrame c)) ||
    anyF predRaw (delimit p ++ firstFrame (afterFrame c)) (afterFrame (afterFrame c))

/-- A vertex `v` with a record in `c`. -/
private def covRaw (c v : List Bool) : Bool := anyF recIsRaw v c

/-- The check on the raw fields of an instance `(N, E, K)` and a certificate
`(r, sc, tb, V, T, U, A, R, S)`. -/
private def checkFields (N Ew Kw r sc tb V T U Aw R S : List Bool) : Bool :=
  allF edgeOkRaw N Ew && all2 rowRaw (delimit Ew ++ T) Ew T &&
    all2 ltRaw [] (delimit [] ++ T) (T ++ delimit tb) &&
    all2 ltRaw [] V (afterFrame V ++ delimit N) && frameCountEq N V && allF memERaw Ew S &&
    all2 rowRaw (delimit S ++ U) S U && all2 ltRaw [] (delimit [] ++ U) (U ++ delimit tb) &&
    allF bipRaw Aw S && decide (decodeNat [] < decodeNat Kw) && frameCountEq sc S &&
    !decide (decodeNat sc < decodeNat Kw) && decide (decodeNat r < decodeNat N) &&
    allF recLtRaw N R && allF recOkRaw (delimit r ++ (delimit S ++ R)) R && allF covRaw R V

/-- The check on a raw instance `x` and a raw certificate `w`. -/
private def checkRaw (x w : List Bool) : Bool :=
  checkFields (firstFrame x) (firstFrame (afterFrame x)) (afterFrame (afterFrame x))
    (firstFrame w) (firstFrame (afterFrame w)) (firstFrame (afterFrame (afterFrame w)))
    (firstFrame (afterFrame (afterFrame (afterFrame w))))
    (firstFrame (afterFrame (afterFrame (afterFrame (afterFrame w)))))
    (firstFrame (afterFrame (afterFrame (afterFrame (afterFrame (afterFrame w))))))
    (firstFrame (afterFrame (afterFrame (afterFrame (afterFrame (afterFrame (afterFrame w)))))))
    (firstFrame (afterFrame (afterFrame (afterFrame (afterFrame (afterFrame (afterFrame
      (afterFrame w))))))))
    (afterFrame (afterFrame (afterFrame (afterFrame (afterFrame (afterFrame (afterFrame
      (afterFrame w))))))))

/-- **The verifier.** The instance and the certificate decode, and the check passes. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := ConnectedBipartiteSubgraphInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && checkRaw q.1 q.2

/-! ### The raw check reads the decoded data -/

private theorem decodeNat_eq_of_decode {p : List Bool} {n : ℕ}
    (h : bitDecode (α := ℕ) p = some n) : decodeNat p = n :=
  Option.some.inj h

private theorem bitDecode_list_iff {α : Type} [BitstringEncoding α] (x : List Bool)
    (l : List α) : bitDecode x = some l ↔ ∃ bs : List (List Bool),
      x = (bs.map delimit).flatten ∧ List.Forall₂ (fun b a => bitDecode b = some a) bs l := by
  constructor
  · intro h
    change (undelimitBlocks x).bind (List.mapM bitDecode) = some l at h
    obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨bs, Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb,
      List.mapM_eq_some_iff_forall₂.mp hm⟩
  · rintro ⟨bs, rfl, hf⟩
    change (undelimitBlocks _).bind (List.mapM bitDecode) = some l
    rw [undelimitBlocks_flatten_delimit, Option.bind_some]
    exact List.mapM_eq_some_iff_forall₂.mpr hf

private theorem decode_cons {α : Type} [BitstringEncoding α] {p X : List Bool} {a : α}
    {as : List α} (hp : bitDecode p = some a) (hX : bitDecode X = some as) :
    bitDecode (delimit p ++ X) = some (a :: as) := by
  obtain ⟨bs, rfl, hf⟩ := (bitDecode_list_iff X as).1 hX
  exact (bitDecode_list_iff _ _).2 ⟨p :: bs, by simp, List.Forall₂.cons hp hf⟩

private theorem decode_snoc {α : Type} [BitstringEncoding α] {p X : List Bool} {a : α}
    {as : List α} (hX : bitDecode X = some as) (hp : bitDecode p = some a) :
    bitDecode (X ++ delimit p) = some (as ++ [a]) := by
  obtain ⟨bs, rfl, hf⟩ := (bitDecode_list_iff X as).1 hX
  refine (bitDecode_list_iff _ _).2 ⟨bs ++ [p], by simp, ?_⟩
  clear hX
  induction hf with
  | nil => exact List.Forall₂.cons hp List.Forall₂.nil
  | cons h _ ih => exact List.Forall₂.cons h ih

private theorem decode_after {α : Type} [BitstringEncoding α] {X : List Bool}
    {as : List α} (hX : bitDecode X = some as) :
    bitDecode (afterFrame X) = some as.tail := by
  obtain ⟨bs, rfl, hf⟩ := (bitDecode_list_iff X as).1 hX
  cases hf with
  | nil => exact (bitDecode_list_iff _ _).2 ⟨[], rfl, List.Forall₂.nil⟩
  | cons _ hf =>
    simp only [List.map_cons, List.flatten_cons, afterFrame_delimit, List.tail_cons]
    exact (bitDecode_list_iff _ _).2 ⟨_, rfl, hf⟩

private theorem decode_zero : bitDecode (α := ℕ) [] = some 0 := by
  change some (decodeNat []) = some 0
  rw [(decodeNat_eq_zero_iff []).2 rfl]

private theorem joinsRaw_eq {e a b : List Bool} {ed : ℕ × ℕ} (he : bitDecode e = some ed) :
    joinsRaw e a b = joins ed (decodeNat a) (decodeNat b) := by
  obtain ⟨e1, e2⟩ := ed
  obtain ⟨h1, h2⟩ := decode_pair_fields he
  simp only [joinsRaw, joins, decodeNat_eq_of_decode h1, decodeNat_eq_of_decode h2]

private theorem edgeOkRaw_eq (N : List Bool) {e : List Bool} {ed : ℕ × ℕ}
    (he : bitDecode e = some ed) : edgeOkRaw N e = edgeOk (decodeNat N) ed := by
  obtain ⟨e1, e2⟩ := ed
  obtain ⟨h1, h2⟩ := decode_pair_fields he
  simp only [edgeOkRaw, edgeOk, decodeNat_eq_of_decode h1, decodeNat_eq_of_decode h2]

private theorem pairOkRaw_eq {pe pt e t : List Bool} {a a' : ℕ × ℕ} {b b' : ℕ}
    (hpe : bitDecode pe = some a) (hpt : bitDecode pt = some b) (he : bitDecode e = some a')
    (ht : bitDecode t = some b') : pairOkRaw (delimit pe ++ pt) e t = pairOk a b a' b' := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨a1', a2'⟩ := a'
  obtain ⟨h1, h2⟩ := decode_pair_fields hpe
  obtain ⟨h1', h2'⟩ := decode_pair_fields he
  simp only [pairOkRaw, pairOk, firstFrame_delimit, afterFrame_delimit,
    decodeNat_eq_of_decode h1, decodeNat_eq_of_decode h2, decodeNat_eq_of_decode h1',
    decodeNat_eq_of_decode h2', decodeNat_eq_of_decode hpt, decodeNat_eq_of_decode ht]

private theorem rowRaw_eq {Ew Tw e t : List Bool} {E : List (ℕ × ℕ)} {T : List ℕ}
    {a : ℕ × ℕ} {b : ℕ} (hE : bitDecode Ew = some E) (hT : bitDecode Tw = some T)
    (he : bitDecode e = some a) (ht : bitDecode t = some b) :
    rowRaw (delimit Ew ++ Tw) e t = rowOk E T a b := by
  simp only [rowRaw, firstFrame_delimit, afterFrame_delimit]
  exact all2_decode (Q := pairOk a b) hE hT fun e' t' a' b' he' ht' =>
    pairOkRaw_eq he ht he' ht'

private theorem ltRaw_eq (c : List Bool) {x y : List Bool} {a b : ℕ}
    (hx : bitDecode x = some a) (hy : bitDecode y = some b) : ltRaw c x y = lt2 a b := by
  simp only [ltRaw, lt2, decodeNat_eq_of_decode hx, decodeNat_eq_of_decode hy]

private theorem memERaw_eq {Ew s : List Bool} {E : List (ℕ × ℕ)} {sd : ℕ × ℕ}
    (hE : bitDecode Ew = some E) (hs : bitDecode s = some sd) : memERaw Ew s = memE E sd := by
  obtain ⟨s1, s2⟩ := sd
  obtain ⟨h1, h2⟩ := decode_pair_fields hs
  simp only [memERaw, memE]
  exact anyF_decode (Q := eqP (s1, s2)) hE fun b a hb => by
    obtain ⟨a1, a2⟩ := a
    obtain ⟨hb1, hb2⟩ := decode_pair_fields hb
    simp only [eqPRaw, eqP, decodeNat_eq_of_decode h1, decodeNat_eq_of_decode h2,
      decodeNat_eq_of_decode hb1, decodeNat_eq_of_decode hb2]

private theorem bipRaw_eq {Aw e : List Bool} {A : List ℕ} {ed : ℕ × ℕ}
    (hA : bitDecode Aw = some A) (he : bitDecode e = some ed) : bipRaw Aw e = bipOk A ed := by
  obtain ⟨e1, e2⟩ := ed
  obtain ⟨h1, h2⟩ := decode_pair_fields he
  simp only [bipRaw, bipOk]
  rw [anyF_decode (Q := isA e1) hA fun b a hb => by
      simp only [eqRaw, isA, decodeNat_eq_of_decode hb, decodeNat_eq_of_decode h1],
    anyF_decode (Q := isA e2) hA fun b a hb => by
      simp only [eqRaw, isA, decodeNat_eq_of_decode hb, decodeNat_eq_of_decode h2]]

private theorem recIsRaw_eq (c : List Bool) {p : List Bool} {pd : ℕ × ℕ}
    (hp : bitDecode p = some pd) : recIsRaw c p = recIs (decodeNat c) pd := by
  obtain ⟨p1, p2⟩ := pd
  obtain ⟨h1, -⟩ := decode_pair_fields hp
  simp only [recIsRaw, recIs, decodeNat_eq_of_decode h1]

private theorem recLtRaw_eq (c : List Bool) {p : List Bool} {pd : ℕ × ℕ}
    (hp : bitDecode p = some pd) : recLtRaw c p = recLt (decodeNat c) pd := by
  obtain ⟨p1, p2⟩ := pd
  obtain ⟨h1, -⟩ := decode_pair_fields hp
  simp only [recLtRaw, recLt, decodeNat_eq_of_decode h1]

private theorem predRaw_eq {p Ew q : List Bool} {pd qd : ℕ × ℕ} {E : List (ℕ × ℕ)}
    (hp : bitDecode p = some pd) (hE : bitDecode Ew = some E) (hq : bitDecode q = some qd) :
    predRaw (delimit p ++ Ew) q = pred E pd qd := by
  obtain ⟨p1, p2⟩ := pd
  obtain ⟨q1, q2⟩ := qd
  obtain ⟨hp1, hp2⟩ := decode_pair_fields hp
  obtain ⟨hq1, hq2⟩ := decode_pair_fields hq
  simp only [predRaw, pred, firstFrame_delimit, afterFrame_delimit, decodeNat_eq_of_decode hp2,
    decodeNat_eq_of_decode hq2]
  rw [anyF_decode (Q := joinsPred q1 p1) hE fun b a hb => by
    simp only [joinsPredRaw, joinsPred, firstFrame_delimit, afterFrame_delimit, joinsRaw_eq hb,
      decodeNat_eq_of_decode hp1, decodeNat_eq_of_decode hq1]]

private theorem recOkRaw_eq {rw Ew Rw p : List Bool} {E R : List (ℕ × ℕ)} {pd : ℕ × ℕ}
    (hE : bitDecode Ew = some E) (hR : bitDecode Rw = some R) (hp : bitDecode p = some pd) :
    recOkRaw (delimit rw ++ (delimit Ew ++ Rw)) p = recOk (decodeNat rw) E R pd := by
  obtain ⟨p1, p2⟩ := pd
  obtain ⟨hp1, -⟩ := decode_pair_fields hp
  simp only [recOkRaw, recOk, firstFrame_delimit, afterFrame_delimit, decodeNat_eq_of_decode hp1]
  rw [anyF_decode (Q := pred E (p1, p2)) hR fun b a hb => predRaw_eq hp hE hb]

private theorem covRaw_eq {Rw v : List Bool} {R : List (ℕ × ℕ)} (hR : bitDecode Rw = some R) :
    covRaw Rw v = covOk R (decodeNat v) :=
  anyF_decode (Q := recIs (decodeNat v)) hR fun _ _ hb => recIsRaw_eq v hb

/-- On decoded fields, the raw check is the check. -/
private theorem checkFields_eq {N Ew Kw rw scw tbw Vw Tw Uw Aw Rw Sw : List Bool} {n K : ℕ}
    {E : List (ℕ × ℕ)} {r sc tb : ℕ} {V T U A : List ℕ} {R S : List (ℕ × ℕ)}
    (hN : bitDecode N = some n) (hE : bitDecode Ew = some E) (hK : bitDecode Kw = some K)
    (hr : bitDecode rw = some r) (hsc : bitDecode scw = some sc)
    (htb : bitDecode tbw = some tb) (hV : bitDecode Vw = some V) (hT : bitDecode Tw = some T)
    (hU : bitDecode Uw = some U) (hA : bitDecode Aw = some A) (hR : bitDecode Rw = some R)
    (hS : bitDecode Sw = some S) :
    checkFields N Ew Kw rw scw tbw Vw Tw Uw Aw Rw Sw = checkWith n K E r sc tb V T U A R S := by
  have eN := decodeNat_eq_of_decode hN
  have eK := decodeNat_eq_of_decode hK
  have er := decodeNat_eq_of_decode hr
  have esc := decodeNat_eq_of_decode hsc
  unfold checkFields checkWith
  rw [allF_decode (Q := edgeOk (decodeNat N)) hE fun e ed he => edgeOkRaw_eq _ he,
    all2_decode (Q := rowOk E T) hE hT fun e t a b he ht => rowRaw_eq hE hT he ht,
    all2_decode (Q := lt2) (decode_cons decode_zero hT) (decode_snoc hT htb)
      fun a b a' b' ha hb => ltRaw_eq _ ha hb,
    all2_decode (Q := lt2) hV (decode_snoc (decode_after hV) hN)
      fun a b a' b' ha hb => ltRaw_eq _ ha hb,
    frameCountEq_decode hV, allF_decode (Q := memE E) hS fun s sd hs => memERaw_eq hE hs,
    all2_decode (Q := rowOk S U) hS hU fun e t a b he ht => rowRaw_eq hS hU he ht,
    all2_decode (Q := lt2) (decode_cons decode_zero hU) (decode_snoc hU htb)
      fun a b a' b' ha hb => ltRaw_eq _ ha hb,
    allF_decode (Q := bipOk A) hS fun e ed he => bipRaw_eq hA he,
    frameCountEq_decode hS,
    allF_decode (Q := recLt (decodeNat N)) hR fun p pd hp => recLtRaw_eq _ hp,
    allF_decode (Q := recOk (decodeNat rw) S R) hR fun p pd hp => recOkRaw_eq hS hR hp,
    allF_decode (Q := covOk R) hV fun v vd hv => by
      rw [covRaw_eq hR, decodeNat_eq_of_decode hv],
    (decodeNat_eq_zero_iff []).2 rfl, eN, eK, er, esc]
  rfl

/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {x w : List Bool} {n K : ℕ} {E : List (ℕ × ℕ)} {r sc tb : ℕ}
    {V T U A : List ℕ} {R S : List (ℕ × ℕ)} (hx : bitDecode x = some (n, E, K))
    (hw : bitDecode w = some (r, sc, tb, V, T, U, A, R, S)) :
    checkRaw x w = checkWith n K E r sc tb V T U A R S := by
  obtain ⟨hN, hx1⟩ := decode_pair_fields hx
  obtain ⟨hE, hK⟩ := decode_pair_fields hx1
  obtain ⟨hr, hw1⟩ := decode_pair_fields hw
  obtain ⟨hsc, hw2⟩ := decode_pair_fields hw1
  obtain ⟨htb, hw3⟩ := decode_pair_fields hw2
  obtain ⟨hV, hw4⟩ := decode_pair_fields hw3
  obtain ⟨hT, hw5⟩ := decode_pair_fields hw4
  obtain ⟨hU, hw6⟩ := decode_pair_fields hw5
  obtain ⟨hA, hw7⟩ := decode_pair_fields hw6
  obtain ⟨hR, hS⟩ := decode_pair_fields hw7
  exact checkFields_eq hN hE hK hr hsc htb hV hT hU hA hR hS

private theorem verify_of_decode {x w : List Bool} {n K : ℕ} {E : List (ℕ × ℕ)} {r sc tb : ℕ}
    {V T U A : List ℕ} {R S : List (ℕ × ℕ)} (hx : bitDecode x = some (n, E, K))
    (hw : bitDecode w = some (r, sc, tb, V, T, U, A, R, S)) :
    verify (x, w) = checkWith n K E r sc tb V T U A R S := by
  simp [verify, hx, hw, checkRaw_eq hx hw]

private theorem verify_of_decode_none_left {x : List Bool}
    (hx : bitDecode (α := ConnectedBipartiteSubgraphInstance) x = none) (w : List Bool) :
    verify (x, w) = false := by
  simp [verify, hx]

private theorem verify_of_decode_none_right {w : List Bool}
    (hw : bitDecode (α := Certificate) w = none) (x : List Bool) : verify (x, w) = false := by
  simp [verify, hw]

/-! ### The verifier is polynomial-time -/

private theorem polyJoins {e a b : List Bool → List Bool} (he : IsPolyTime e)
    (ha : IsPolyTime a) (hb : IsPolyTime b) : IsPolyTime fun s => joinsRaw (e s) (a s) (b s) :=
  combine Bool.or
    (combine Bool.and (polyNatEq (he.comp polyFirstFrame) ha)
      (polyNatEq (he.comp polyAfterFrame) hb))
    (combine Bool.and (polyNatEq (he.comp polyFirstFrame) hb)
      (polyNatEq (he.comp polyAfterFrame) ha))

private theorem polyCheckFields {N Ew Kw r sc tb V T U Aw R S : List Bool → List Bool}
    (hN : IsPolyTime N) (hEw : IsPolyTime Ew) (hK : IsPolyTime Kw) (hr : IsPolyTime r)
    (hsc : IsPolyTime sc) (htb : IsPolyTime tb) (hV : IsPolyTime V) (hT : IsPolyTime T)
    (hU : IsPolyTime U) (hAw : IsPolyTime Aw) (hR : IsPolyTime R) (hS : IsPolyTime S) :
    IsPolyTime fun s => checkFields (N s) (Ew s) (Kw s) (r s) (sc s) (tb s) (V s) (T s) (U s)
      (Aw s) (R s) (S s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hEdge : IsPolyTime fun s => edgeOkRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and (polyNatLt (hA.comp hF) hF) (polyNatLt (hA.comp hA) hF))
      (polyNotB (polyNatEq (hA.comp hF) (hA.comp hA)))
  have hPair : IsPolyTime fun s =>
      pairOkRaw (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    combine Bool.and
      (combine Bool.or
        (polyNotB (combine Bool.and (polyNatEq ((hF.comp hF).comp hF) ((hA.comp hF).comp hF))
          (polyNatEq ((hF.comp hF).comp hA) ((hA.comp hF).comp hA))))
        (polyNatEq (hF.comp hA) (hA.comp hA)))
      (polyNotB (combine Bool.and (polyNatEq ((hA.comp hF).comp hF) ((hF.comp hF).comp hA))
        (polyNatEq ((hA.comp hF).comp hA) ((hF.comp hF).comp hF))))
  have hRow : IsPolyTime fun s =>
      rowRaw (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    polyAll2 hPair (polyPack (hA.comp hF) (hA.comp hA)) (hF.comp hF) (hF.comp hA)
  have hLt : IsPolyTime fun s =>
      ltRaw (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    polyNatLt (hA.comp hF) (hA.comp hA)
  have hEqP : IsPolyTime fun s => eqPRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatEq (hA.comp hF) (hF.comp hF)) (polyNatEq (hA.comp hA) (hF.comp hA))
  have hMemE : IsPolyTime fun s => memERaw (firstFrame s) (afterFrame s) :=
    polyAnyF hEqP hA hF
  have hEq : IsPolyTime fun s => eqRaw (firstFrame s) (afterFrame s) := polyNatEq hA hF
  have hBip : IsPolyTime fun s => bipRaw (firstFrame s) (afterFrame s) :=
    combine (fun a b => a != b) (polyAnyF hEq (hA.comp hF) hF)
      (polyAnyF hEq (hA.comp hA) hF)
  have hRecIs : IsPolyTime fun s => recIsRaw (firstFrame s) (afterFrame s) :=
    polyNatEq (hA.comp hF) hF
  have hRecLt : IsPolyTime fun s => recLtRaw (firstFrame s) (afterFrame s) :=
    polyNatLt (hA.comp hF) hF
  have hJP : IsPolyTime fun s => joinsPredRaw (firstFrame s) (afterFrame s) :=
    polyJoins hA (hF.comp hF) (hF.comp hA)
  have hPred : IsPolyTime fun s => predRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatLt (hA.comp hA) ((hF.comp hF).comp hA))
      (polyAnyF hJP (polyPack (hA.comp hF) ((hF.comp hF).comp hF)) (hF.comp hA))
  have hRecOk : IsPolyTime fun s => recOkRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNatEq (hA.comp hF) (hF.comp hF))
      (polyAnyF hPred (polyPack hA ((hF.comp hA).comp hF)) ((hF.comp hA).comp hA))
  have hCov : IsPolyTime fun s => covRaw (firstFrame s) (afterFrame s) :=
    polyAnyF hRecIs hA hF
  have hNil := MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst []
  have hDel := polyDelimit
  have c1 := polyAllF hEdge hN hEw
  have c2 := polyAll2 hRow (polyPack hEw hT) hEw hT
  have c3 := polyAll2 hLt hNil (polyPack hNil hT) (polyAppend hT (htb.comp hDel))
  have c4 := polyAll2 hLt hNil hV (polyAppend (hV.comp hA) (hN.comp hDel))
  have c5 := polyFrameCountEq hN hV
  have c6 := polyAllF hMemE hEw hS
  have c7 := polyAll2 hRow (polyPack hS hU) hS hU
  have c8 := polyAll2 hLt hNil (polyPack hNil hU) (polyAppend hU (htb.comp hDel))
  have c9 := polyAllF hBip hAw hS
  have c10 := polyNatLt hNil hK
  have c11 := polyFrameCountEq hsc hS
  have c12 := polyNotB (polyNatLt hsc hK)
  have c13 := polyNatLt hr hN
  have c14 := polyAllF hRecLt hN hR
  have c15 := polyAllF hRecOk (polyPack hr (polyPack hS hR)) hR
  have c16 := polyAllF hCov hR hV
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
      (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
        (combine Bool.and c1 c2) c3) c4) c5) c6) c7) c8) c9) c10) c11) c12) c13) c14) c15) c16

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hW1 := hW.comp hA
  have hW2 := hW1.comp hA
  have hW3 := hW2.comp hA
  have hW4 := hW3.comp hA
  have hW5 := hW4.comp hA
  have hW6 := hW5.comp hA
  have hW7 := hW6.comp hA
  have hW8 := hW7.comp hA
  exact polyCheckFields (hX.comp hF) ((hX.comp hA).comp hF) ((hX.comp hA).comp hA) (hW.comp hF)
    (hW1.comp hF) (hW2.comp hF) (hW3.comp hF) (hW4.comp hF) (hW5.comp hF) (hW6.comp hF)
    (hW7.comp hF) hW8

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hP := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have hLN := polyDecodable_list polyDecodable_nat
  have hLP := polyDecodable_list hP
  have hinst : PolyDecodable ConnectedBipartiteSubgraphInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod hLP polyDecodable_nat)
  have hcert : PolyDecodable Certificate :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod polyDecodable_nat (polyDecodable_prod hLN (polyDecodable_prod hLN
        (polyDecodable_prod hLN (polyDecodable_prod hLN (polyDecodable_prod hLP hLP)))))))
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) (polyCheckRaw hX hW)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode, verify]

end Helpers

/-- **CONNECTED BIPARTITE SUBGRAPH belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem connectedBipartiteSubgraph_mem_NP :
    connectedBipartiteSubgraphDec ∈ Cslib.Complexity.NP
    := by
  classical
  refine ⟨Polynomial.C 1000 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : MetaMathlibExt.BitstringEncoding.bitDecode
      (α := ConnectedBipartiteSubgraphInstance) x with
  | none => simp [connectedBipartiteSubgraphDec, hx, verify_of_decode_none_left hx]
  | some i =>
    obtain ⟨n, E, K⟩ := i
    simp only [connectedBipartiteSubgraphDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨⟨r, sc, tb, V, T, U, A, R, S⟩, hc, hl⟩ := check_complete hx hw hf
      refine ⟨MetaMathlibExt.BitstringEncoding.bitEncode (r, sc, tb, V, T, U, A, R, S), ?_, ?_⟩
      · simpa using hl
      · rw [verify_of_decode hx (MetaMathlibExt.BitstringEncoding.bitDecode_bitEncode _)]
        exact hc
    · rintro ⟨w, -, hv⟩
      cases hw : MetaMathlibExt.BitstringEncoding.bitDecode (α := Certificate) w with
      | none => simp [verify_of_decode_none_right hw] at hv
      | some c =>
        obtain ⟨r, sc, tb, V, T, U, A, R, S⟩ := c
        rw [verify_of_decode hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.ConnectedBipartiteSubgraph
