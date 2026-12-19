/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# BIPARTITE SUBGRAPH on triangle-free graphs of maximum degree 3 belongs to NP

Source of the problem definition:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT25] BIPARTITE SUBGRAPH,
restricted to triangle-free graphs with no vertex degree exceeding 3.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.Complexity.Karp.Color
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Finite
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.Karp.PartitionMembership
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.BipartiteSubgraphDegreeThreeTriangleFree

/-!
# BIPARTITE SUBGRAPH on triangle-free graphs of maximum degree 3 belongs to NP

This module proves `bipartiteSubgraphDegreeThreeTriangleFree_mem_NP`.

INSTANCE: a graph `G = (V, E)` with no vertex degree exceeding 3 and no triangles, and a
positive integer `K ≤ |E|`. QUESTION: is there a subset `E' ⊆ E` with `|E'| ≥ K` such that
`G' = (V, E')` is bipartite? This is BIPARTITE SUBGRAPH (Garey and Johnson [GT25]) restricted as
in the [GT25] comment.

The number `n` of vertices is written in binary, so a certificate cannot list all vertices.
A certificate for an instance `(n, E, K)` is a tuple `(t, T, P, M, A)`:

* `T` tags the edges with a strictly increasing sequence bounded by `t`; two equal edges carry
  equal tags, so the edge list has no repeated entries.
* `P` gives every edge a port below `3` at each endpoint; two different edges with a common
  endpoint have different ports there, so every vertex has degree at most `3`.
* `M` marks every edge with `0` or `1`; the marked edges form `E'`, and the verifier checks that
  the sum of `M`, computed in binary, is at least `K`.
* `A` lists the vertices of one colour of a proper `2`-coloring of `(V, E')`: every marked edge
  has exactly one endpoint in `A`.

Triangle-freeness is tested by three nested loops over the edge list: no edge `e` meets an edge
`f` at its second endpoint while a third edge joins the remaining endpoints. The check is read on
the raw bit strings with the polynomial-time loops over frames of
`Cslib.Complexity.PolynomialEncoding.FrameLoop`, and the binary sum comes from the PARTITION to
SUBSET SUM map.
-/

/-- An instance: vertex count `n` (vertices `Fin n`), edge list, bound `K`. -/
abbrev BipartiteSubgraphDegreeThreeTriangleFreeInstance := ℕ × List (ℕ × ℕ) × ℕ

/-- The graph of the instance as a `SimpleGraph (Fin n)`. -/
def Graph (i : BipartiteSubgraphDegreeThreeTriangleFreeInstance) : SimpleGraph (Fin i.1) :=
  Cslib.Complexity.Karp.edgeGraph i.1 i.2.1

open Classical in
/-- Well-formedness of an instance: the edge list describes a simple graph on `Fin n` (no
duplicate edges in either orientation, no self-loops, endpoints in range), no vertex has degree
exceeding 3, the graph has no triangles, and `0 < K ≤ |E|`, the length of the edge list. -/
def WellFormed (i : BipartiteSubgraphDegreeThreeTriangleFreeInstance) : Prop :=
  (i.2.1.Nodup ∧ ∀ e ∈ i.2.1, e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ i.2.1) ∧
    (∀ v, (Graph i).degree v ≤ 3) ∧ (Graph i).CliqueFree 3 ∧
    0 < i.2.2 ∧ i.2.2 ≤ i.2.1.length

/-- Some sublist `E'` of the edge list with at least `K` entries spans a bipartite subgraph
`(V, E')`. -/
def BipartiteSubgraphDegreeThreeTriangleFreeFeasible
    (i : BipartiteSubgraphDegreeThreeTriangleFreeInstance) : Prop :=
  ∃ es : List (ℕ × ℕ), es.Sublist i.2.1 ∧ i.2.2 ≤ es.length ∧
    (Cslib.Complexity.Karp.edgeGraph i.1 es).IsBipartite

open Classical in
/-- BIPARTITE SUBGRAPH on triangle-free graphs of maximum degree 3 as a decision problem over
bitstrings. -/
noncomputable def bipartiteSubgraphDegreeThreeTriangleFreeDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := BipartiteSubgraphDegreeThreeTriangleFreeInstance) x with
  | some i => decide (WellFormed i ∧ BipartiteSubgraphDegreeThreeTriangleFreeFeasible i)
  | none => false

section Helpers

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

/-! ### The check on decoded data -/

/-- The certificate `(t, T, P, M, A)`. -/
private abbrev Certificate :=
  ℕ × List ℕ × List (ℕ × ℕ) × List ℕ × List ℕ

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

/-- Two edges with their ports: the edges are equal, or the ports differ at every common
endpoint. -/
private def portOk (a b a' b' : ℕ × ℕ) : Bool :=
  (decide (a.1 = a'.1) && decide (a.2 = a'.2)) ||
    ((!decide (a.1 = a'.1) || !decide (b.1 = b'.1)) &&
      (!decide (a.1 = a'.2) || !decide (b.1 = b'.2)) &&
      (!decide (a.2 = a'.1) || !decide (b.2 = b'.1)) &&
      (!decide (a.2 = a'.2) || !decide (b.2 = b'.2)))

/-- One edge with its ports against all edges with their ports. -/
private def portRow (E P : List (ℕ × ℕ)) (a b : ℕ × ℕ) : Bool :=
  decide (E.length = P.length) && (E.zip P).all fun q => portOk a b q.1 q.2

/-- All pairs of edges with their ports. -/
private def portsOk (E P : List (ℕ × ℕ)) : Bool :=
  decide (E.length = P.length) && (E.zip P).all fun p => portRow E P p.1 p.2

/-- Both ports are below `k`. -/
private def portLt (k : ℕ) (p : ℕ × ℕ) : Bool := decide (p.1 < k) && decide (p.2 < k)

/-- Strict comparison. -/
private def lt2 (a b : ℕ) : Bool := decide (a < b)

/-- Two lists of the same length, compared entrywise. -/
private def chainOk (xs ys : List ℕ) : Bool :=
  decide (xs.length = ys.length) && (xs.zip ys).all fun p => lt2 p.1 p.2

/-- Equality with `c`. -/
private def isA (c a : ℕ) : Bool := decide (a = c)

/-- An edge has exactly one endpoint in `A`. -/
private def bipOk (A : List ℕ) (e : ℕ × ℕ) : Bool :=
  A.any (isA e.1) != A.any (isA e.2)

/-- The edge `e` joins `a` and `b`. -/
private def joins (e : ℕ × ℕ) (a b : ℕ) : Bool :=
  (decide (e.1 = a) && decide (e.2 = b)) || (decide (e.1 = b) && decide (e.2 = a))

/-- The edges `e`, `f`, `g` form a triangle: `f` meets `e` at its second endpoint and `g` joins
the first endpoint of `e` to the other endpoint of `f`. -/
private def bad (e f g : ℕ × ℕ) : Bool :=
  (decide (f.2 = e.2) && joins g e.1 f.1) || (decide (f.1 = e.2) && joins g e.1 f.2)

/-- The innermost loop of the triangle test. -/
private def triG (e f g : ℕ × ℕ) : Bool := !bad e f g

/-- The middle loop of the triangle test. -/
private def triF (E : List (ℕ × ℕ)) (e f : ℕ × ℕ) : Bool := E.all (triG e f)

/-- The outer loop of the triangle test. -/
private def triE (E : List (ℕ × ℕ)) (e : ℕ × ℕ) : Bool := E.all (triF E e)

/-- A marked edge: the mark is `0` or `1`, and an edge marked `1` crosses `A`. -/
private def maskRow (A : List ℕ) (e : ℕ × ℕ) (b : ℕ) : Bool :=
  decide (b < 2) && (decide (b = 0) || bipOk A e)

/-- The check of a certificate `(tb, T, P, M, A)` against an instance `(n, E, K)`. -/
private def checkWith (n K : ℕ) (E : List (ℕ × ℕ)) (tb : ℕ) (T : List ℕ)
    (P : List (ℕ × ℕ)) (M A : List ℕ) : Bool :=
  E.all (edgeOk n) && pairsOk E T && chainOk (0 :: T) (T ++ [tb]) && portsOk E P &&
    P.all (portLt 3) && E.all (triE E) &&
    (decide (E.length = M.length) && (E.zip M).all fun q => maskRow A q.1 q.2) &&
    decide (0 < K) && !decide (M.sum < K)

/-! ### Soundness -/

private theorem eg_adj {n : ℕ} {L : List (ℕ × ℕ)} {u v : Fin n} :
    (Cslib.Complexity.Karp.edgeGraph n L).Adj u v ↔
      u ≠ v ∧ ((u.val, v.val) ∈ L ∨ (v.val, u.val) ∈ L) :=
  Iff.rfl

private theorem graph_adj {n K : ℕ} {E : List (ℕ × ℕ)} {u v : Fin n} :
    (Graph (n, E, K)).Adj u v ↔ u ≠ v ∧ ((u.val, v.val) ∈ E ∨ (v.val, u.val) ∈ E) :=
  Iff.rfl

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
    have : t = t' := h (e, t) (by simp) (e, t') (by simp [ht']) rfl
    exact hT.1 (this ▸ (List.of_mem_zip ht').2)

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

private theorem pairOk_tag {a : ℕ × ℕ} {b : ℕ} {a' : ℕ × ℕ} {b' : ℕ}
    (h : pairOk a b a' b' = true) : a = a' → b = b' := by
  intro hab
  subst hab
  by_contra hb
  simp [pairOk, hb] at h

private theorem pairOk_rev {a : ℕ × ℕ} {b : ℕ} {a' : ℕ × ℕ} {b' : ℕ}
    (h : pairOk a b a' b' = true) : ¬ (a'.1 = a.2 ∧ a'.2 = a.1) := by
  intro h'
  simp [pairOk, h'.1, h'.2] at h

private theorem joins_iff {e : ℕ × ℕ} {a b : ℕ} :
    joins e a b = true ↔ (e.1 = a ∧ e.2 = b) ∨ (e.1 = b ∧ e.2 = a) := by
  simp [joins]

/-- The adjacency given by a joining edge of a list of edges with distinct endpoints. -/
private theorem adj_of_joins {n K : ℕ} {E : List (ℕ × ℕ)}
    (hE : ∀ e ∈ E, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) {e : ℕ × ℕ} (he : e ∈ E) {u v : Fin n}
    (h : joins e u.val v.val = true) : (Graph (n, E, K)).Adj u v := by
  rw [graph_adj]
  have hne := (hE e he).2.2
  rcases joins_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨fun huv => hne (by rw [h1, h2, huv]), Or.inl ?_⟩
    rw [← h1, ← h2]
    exact he
  · refine ⟨fun huv => hne (by rw [h1, h2, huv]), Or.inr ?_⟩
    rw [← h1, ← h2]
    exact he

/-- The port at `v` of an edge `q.1` with ports `q.2`. -/
private def portAt (v : ℕ) (q : (ℕ × ℕ) × (ℕ × ℕ)) : ℕ := if q.1.1 = v then q.2.1 else q.2.2

/-- Two different edges with a common endpoint `v` have different ports at `v`. -/
private theorem portAt_ne {q q' : (ℕ × ℕ) × (ℕ × ℕ)} {v : ℕ}
    (h : portOk q.1 q.2 q'.1 q'.2 = true) (hne : q.1 ≠ q'.1) (hq : q.1.1 ≠ q.1.2)
    (hq' : q'.1.1 ≠ q'.1.2) (hv : q.1.1 = v ∨ q.1.2 = v) (hv' : q'.1.1 = v ∨ q'.1.2 = v) :
    portAt v q ≠ portAt v q' := by
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ := q
  obtain ⟨⟨c1, c2⟩, ⟨d1, d2⟩⟩ := q'
  simp only [ne_eq, Prod.mk.injEq] at hne hq hq' hv hv'
  simp only [portOk, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not] at h
  simp only [portAt]
  split_ifs <;> omega

/-- Adjacency of two numbers through a list of edges. -/
private def adjL (E : List (ℕ × ℕ)) (u v : ℕ) : Prop := (u, v) ∈ E ∨ (v, u) ∈ E

/-- A triangle on the edge `e` gives a failing triple of the triangle test. -/
private theorem bad_of_adj {E : List (ℕ × ℕ)} {e : ℕ × ℕ} {c : ℕ} (h2 : adjL E e.2 c)
    (h1 : adjL E e.1 c) : ∃ f ∈ E, ∃ g ∈ E, bad e f g = true := by
  have hg : ∃ g ∈ E, joins g e.1 c = true := by
    rcases h1 with h | h
    · exact ⟨_, h, by simp [joins]⟩
    · exact ⟨_, h, by simp [joins]⟩
  obtain ⟨g, hgE, hgj⟩ := hg
  rcases h2 with h | h
  · exact ⟨_, h, g, hgE, by simp [bad, hgj]⟩
  · exact ⟨_, h, g, hgE, by simp [bad, hgj]⟩

/-- The marked edges. -/
private def marked (E : List (ℕ × ℕ)) (M : List ℕ) : List (ℕ × ℕ) :=
  ((E.zip M).filter fun q => !decide (q.2 = 0)).map Prod.fst

private theorem sum_le_marked :
    ∀ (E : List (ℕ × ℕ)) (M : List ℕ), E.length = M.length → (∀ q ∈ E.zip M, q.2 < 2) →
      M.sum ≤ (marked E M).length
  | [], [], _, _ => by simp [marked]
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | e :: E, b :: M, hl, hb => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    have ih := sum_le_marked E M hl fun q hq => hb q (by simp [hq])
    have hb0 : b < 2 := hb (e, b) (by simp)
    simp only [marked, List.zip_cons_cons, List.filter_cons, List.sum_cons] at ih ⊢
    by_cases h : b = 0
    · simp only [h, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, zero_add]
      exact ih
    · simp only [h, decide_false, Bool.not_false, ↓reduceIte, List.map_cons, List.length_cons]
      omega

private theorem marked_sublist (E : List (ℕ × ℕ)) (M : List ℕ) (h : E.length = M.length) :
    (marked E M).Sublist E := by
  have := (List.filter_sublist (l := E.zip M) (p := fun q => !decide (q.2 = 0))).map Prod.fst
  rwa [List.map_fst_zip (le_of_eq h)] at this

private theorem mem_marked {E : List (ℕ × ℕ)} {M : List ℕ} {e : ℕ × ℕ} (h : e ∈ marked E M) :
    ∃ b, (e, b) ∈ E.zip M ∧ b ≠ 0 := by
  simp only [marked, List.mem_map, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not]
    at h
  obtain ⟨⟨a, b⟩, ⟨hq, hb⟩, rfl⟩ := h
  exact ⟨b, hq, hb⟩

/-- **Soundness.** A passing certificate gives a well-formed instance with a bipartite subgraph of
at least `K` edges. -/
private theorem check_sound {n K : ℕ} {E : List (ℕ × ℕ)} {tb : ℕ} {T : List ℕ}
    {P : List (ℕ × ℕ)} {M A : List ℕ} (h : checkWith n K E tb T P M A = true) :
    WellFormed (n, E, K) ∧ BipartiteSubgraphDegreeThreeTriangleFreeFeasible (n, E, K) := by
  classical
  simp only [checkWith, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, ⟨hlenM, h7⟩⟩, h8⟩, h9⟩ := h
  have hE : ∀ e ∈ E, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 := by
    intro e he
    have := List.all_eq_true.1 h1 e he
    simp only [edgeOk, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      decide_eq_false_iff_not] at this
    exact ⟨this.1.1, this.1.2, this.2⟩
  simp only [pairsOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h2
  obtain ⟨hlen, hpairs⟩ := h2
  have hpair : ∀ p ∈ E.zip T, ∀ q ∈ E.zip T, pairOk p.1 p.2 q.1 q.2 = true := by
    intro p hp q hq
    have := hpairs p hp
    simp only [rowOk, Bool.and_eq_true, List.all_eq_true] at this
    exact this.2 q hq
  have hTnd : T.Nodup := by
    rw [chainOk_iff] at h3
    obtain ⟨-, -, hpw⟩ := chain_sound T 0 tb h3.2
    exact hpw.imp (fun h => ne_of_lt h)
  have hEnd : E.Nodup := nodup_of_tags E T hlen hTnd fun p hp q hq =>
    pairOk_tag (hpair p hp q hq)
  have hrev : ∀ e ∈ E, (e.2, e.1) ∉ E := by
    intro e he he'
    obtain ⟨t, ht⟩ := exists_mem_zip E T hlen.le e he
    obtain ⟨t', ht'⟩ := exists_mem_zip E T hlen.le _ he'
    exact pairOk_rev (hpair _ ht _ ht') ⟨rfl, rfl⟩
  simp only [portsOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h4
  obtain ⟨hlenP, hports⟩ := h4
  have hport : ∀ p ∈ E.zip P, ∀ q ∈ E.zip P, portOk p.1 p.2 q.1 q.2 = true := by
    intro p hp q hq
    have := hports p hp
    simp only [portRow, Bool.and_eq_true, List.all_eq_true] at this
    exact this.2 q hq
  have hPlt : ∀ p ∈ P, p.1 < 3 ∧ p.2 < 3 := fun p hp => by
    simpa [portLt] using List.all_eq_true.1 h5 p hp
  have htri : ∀ e ∈ E, ∀ f ∈ E, ∀ g ∈ E, bad e f g = false := by
    intro e he f hf g hg
    have := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 h6 e he) f hf) g hg
    simpa [triG] using this
  have hlenM' : E.length = M.length := by simpa using hlenM
  have hmask : ∀ q ∈ E.zip M, q.2 < 2 ∧ (q.2 = 0 ∨ bipOk A q.1 = true) := by
    intro q hq
    have := List.all_eq_true.1 h7 q hq
    simpa [maskRow] using this
  have hK0 : 0 < K := by simpa using h8
  have hKM : K ≤ M.sum := by simpa using h9
  have hsum := sum_le_marked E M hlenM' fun q hq => (hmask q hq).1
  have hsub := marked_sublist E M hlenM'
  refine ⟨⟨⟨hEnd, fun e he => ⟨(hE e he).1, (hE e he).2.1, (hE e he).2.2, hrev e he⟩⟩,
    ?_, ?_, hK0, le_trans hKM (le_trans hsum hsub.length_le)⟩,
    ⟨marked E M, hsub, le_trans hKM hsum, ?_⟩⟩
  · -- The degree bound, through the ports.
    intro v
    have hsel : ∀ w : Fin n, (Graph (n, E, K)).Adj v w →
        ∃ q ∈ E.zip P, q.1 = (v.val, w.val) ∨ q.1 = (w.val, v.val) := by
      intro w hw
      rw [graph_adj] at hw
      rcases hw.2 with he | he
      · obtain ⟨p, hp⟩ := exists_mem_zip E P hlenP.le _ he
        exact ⟨_, hp, Or.inl rfl⟩
      · obtain ⟨p, hp⟩ := exists_mem_zip E P hlenP.le _ he
        exact ⟨_, hp, Or.inr rfl⟩
    let f : Fin n → ℕ := fun w =>
      if hw : (Graph (n, E, K)).Adj v w then portAt v.val (Classical.choose (hsel w hw)) else 0
    have hf3 : ∀ w, f w < 3 := by
      intro w
      simp only [f]
      split_ifs with hw
      · have hq := (Classical.choose_spec (hsel w hw)).1
        have := hPlt (Classical.choose (hsel w hw)).2 (List.of_mem_zip hq).2
        simp only [portAt]
        split_ifs <;> omega
      · omega
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine le_trans (Finset.card_le_card_of_injOn (t := Finset.range 3) f
      (fun w _ => Finset.mem_coe.2 (Finset.mem_range.2 (hf3 w))) ?_) (by simp)
    intro w1 hw1 w2 hw2 heq
    rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hw1 hw2
    by_contra hne
    simp only [f, hw1, hw2, ↓reduceDIte] at heq
    obtain ⟨hq1, hs1⟩ := Classical.choose_spec (hsel w1 hw1)
    obtain ⟨hq2, hs2⟩ := Classical.choose_spec (hsel w2 hw2)
    have hv1 : v.val ≠ w1.val := fun h => hw1.ne (Fin.ext h)
    have hv2 : v.val ≠ w2.val := fun h => hw2.ne (Fin.ext h)
    have hw12 : w1.val ≠ w2.val := fun h => hne (Fin.ext h)
    refine portAt_ne (hport _ hq1 _ hq2) ?_ ?_ ?_ ?_ ?_ heq
    · rcases hs1 with h | h <;> rcases hs2 with h' | h' <;> rw [h, h'] <;> intro hh <;>
        injection hh <;> omega
    · rcases hs1 with h | h <;> rw [h] <;> simp only [ne_eq] <;> omega
    · rcases hs2 with h | h <;> rw [h] <;> simp only [ne_eq] <;> omega
    · rcases hs1 with h | h <;> rw [h] <;> simp
    · rcases hs2 with h | h <;> rw [h] <;> simp
  · -- No triangles.
    intro s hs
    obtain ⟨a, b, c, hab, hac, hbc, -⟩ := SimpleGraph.is3Clique_iff.1 hs
    rw [graph_adj] at hab hac hbc
    rcases hab.2 with he | he
    · obtain ⟨f, hf, g, hg, hb⟩ := bad_of_adj (E := E) (e := (a.val, b.val)) (c := c.val)
        hbc.2 hac.2
      rw [htri _ he f hf g hg] at hb
      exact absurd hb (by simp)
    · obtain ⟨f, hf, g, hg, hb⟩ := bad_of_adj (E := E) (e := (b.val, a.val)) (c := c.val)
        hac.2 hbc.2
      rw [htri _ he f hf g hg] at hb
      exact absurd hb (by simp)
  · -- The bipartition of the marked edges.
    refine ⟨SimpleGraph.Coloring.mk (fun v => if A.any (isA v.val) then 1 else 0) ?_⟩
    intro u v huv
    rw [eg_adj] at huv
    have key : ∀ e ∈ marked E M, ∀ a b : Fin n, e = (a.val, b.val) →
        (if A.any (isA a.val) then (1 : Fin 2) else 0) ≠
          (if A.any (isA b.val) then (1 : Fin 2) else 0) := by
      intro e he a b hab
      obtain ⟨bm, hq, hb0⟩ := mem_marked he
      have := (hmask _ hq).2
      rcases this with h0 | this
      · exact absurd h0 hb0
      rw [hab] at this
      simp only [bipOk] at this
      cases ha : A.any (isA a.val) <;> cases hb : A.any (isA b.val) <;> simp_all
    rcases huv.2 with h | h
    · exact key _ h u v rfl
    · exact (key _ h v u rfl).symm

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

/-- An edge `e` with ports `p`, read on `delimit a ++ b`. -/
private def portOkRaw (c e p : List Bool) : Bool :=
  (decide (decodeNat (firstFrame (firstFrame c)) = decodeNat (firstFrame e)) &&
      decide (decodeNat (afterFrame (firstFrame c)) = decodeNat (afterFrame e))) ||
    ((!decide (decodeNat (firstFrame (firstFrame c)) = decodeNat (firstFrame e)) ||
        !decide (decodeNat (firstFrame (afterFrame c)) = decodeNat (firstFrame p))) &&
      (!decide (decodeNat (firstFrame (firstFrame c)) = decodeNat (afterFrame e)) ||
        !decide (decodeNat (firstFrame (afterFrame c)) = decodeNat (afterFrame p))) &&
      (!decide (decodeNat (afterFrame (firstFrame c)) = decodeNat (firstFrame e)) ||
        !decide (decodeNat (afterFrame (afterFrame c)) = decodeNat (firstFrame p))) &&
      (!decide (decodeNat (afterFrame (firstFrame c)) = decodeNat (afterFrame e)) ||
        !decide (decodeNat (afterFrame (afterFrame c)) = decodeNat (afterFrame p))))

/-- An edge `e` with ports `p` against all edges with their ports, read on `delimit E ++ P`. -/
private def portRowRaw (c e p : List Bool) : Bool :=
  all2 portOkRaw (delimit e ++ p) (firstFrame c) (afterFrame c)

/-- Both ports of `p` are below `c`, on raw bit strings. -/
private def portLtRaw (c p : List Bool) : Bool :=
  decide (decodeNat (firstFrame p) < decodeNat c) &&
    decide (decodeNat (afterFrame p) < decodeNat c)

/-- Strict comparison on raw bit strings. -/
private def ltRaw (_ a b : List Bool) : Bool := decide (decodeNat a < decodeNat b)

/-- Equality with `c` on raw bit strings. -/
private def eqRaw (c a : List Bool) : Bool := decide (decodeNat a = decodeNat c)

/-- An edge `e` with exactly one endpoint in `A`. -/
private def bipRaw (A e : List Bool) : Bool :=
  anyF eqRaw (firstFrame e) A != anyF eqRaw (afterFrame e) A

/-- The number `2` in binary. -/
private def two : List Bool := [false, true]

/-- The number `3` in binary. -/
private def three : List Bool := [true, true]

/-- A marked edge `e` with mark `b`, read on `A`. -/
private def maskRaw (A e b : List Bool) : Bool :=
  decide (decodeNat b < decodeNat two) &&
    (decide (decodeNat b = decodeNat []) || bipRaw A e)

/-- The triangle test on three raw edges. -/
private def badRaw (e f g : List Bool) : Bool :=
  (decide (decodeNat (afterFrame f) = decodeNat (afterFrame e)) &&
      joinsRaw g (firstFrame e) (firstFrame f)) ||
    (decide (decodeNat (firstFrame f) = decodeNat (afterFrame e)) &&
      joinsRaw g (firstFrame e) (afterFrame f))

/-- The innermost loop of the triangle test, read on `delimit e ++ f`. -/
private def triGRaw (c g : List Bool) : Bool := !badRaw (firstFrame c) (afterFrame c) g

/-- The middle loop of the triangle test, read on `delimit e ++ E`. -/
private def triFRaw (c f : List Bool) : Bool :=
  allF triGRaw (delimit (firstFrame c) ++ f) (afterFrame c)

/-- The outer loop of the triangle test, read on `E`. -/
private def triERaw (c e : List Bool) : Bool := allF triFRaw (delimit e ++ c) c

/-- The sum of a framed list of binary numbers, written in binary. -/
private def sumBits (y : List Bool) : List Bool :=
  field true false (MetaMathlibExt.Complexity.NPComplete.Partition.reduceToSubsetSum y)

/-- The check on the raw fields of an instance and a certificate. -/
private def checkFields (N Ew Kw tbw Tw Pw Mw Aw : List Bool) : Bool :=
  allF edgeOkRaw N Ew && all2 rowRaw (delimit Ew ++ Tw) Ew Tw &&
    all2 ltRaw [] (delimit [] ++ Tw) (Tw ++ delimit tbw) &&
    all2 portRowRaw (delimit Ew ++ Pw) Ew Pw && allF portLtRaw three Pw &&
    allF triERaw Ew Ew && all2 maskRaw Aw Ew Mw &&
    decide (decodeNat [] < decodeNat Kw) && !decide (decodeNat (sumBits Mw) < decodeNat Kw)

/-- The check on a raw instance `x` and a raw certificate `w`. -/
private def checkRaw (x w : List Bool) : Bool :=
  checkFields (firstFrame x) (firstFrame (afterFrame x)) (afterFrame (afterFrame x))
    (firstFrame w) (firstFrame (afterFrame w)) (firstFrame (afterFrame (afterFrame w)))
    (firstFrame (afterFrame (afterFrame (afterFrame w))))
    (afterFrame (afterFrame (afterFrame (afterFrame w))))

/-- **The verifier.** The instance and the certificate decode, and the check passes. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := BipartiteSubgraphDegreeThreeTriangleFreeInstance) q.1).isSome &&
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

private theorem decode_zero : bitDecode (α := ℕ) [] = some 0 := by
  change some (decodeNat []) = some 0
  rw [(decodeNat_eq_zero_iff []).2 rfl]

private theorem decodeNat_two : decodeNat two = 2 := rfl

private theorem decodeNat_three : decodeNat three = 3 := rfl

private theorem isPolyTime_sumBits : IsPolyTime sumBits :=
  MetaMathlibExt.Complexity.NPComplete.Partition.MembershipMachine.isPolyTime_reduceToSubsetSum.comp
    (polyField true false)

private theorem decodeNat_sumBits (ps : List (List Bool)) :
    decodeNat (sumBits (ps.map delimit).flatten) = (ps.map decodeNat).sum := by
  have h : bitDecode (α := List ℕ) (ps.map delimit).flatten = some (ps.map decodeNat) := by
    rw [decode_list_nat, undelimitBlocks_flatten_delimit]
    rfl
  rw [sumBits, MetaMathlibExt.Complexity.NPComplete.Partition.reduceToSubsetSum, h]
  simp [Cslib.Complexity.Karp.encodeSS, field_delimit, decode_encodeNat]

private theorem decodeNat_sumBits_list {Mw : List Bool} {M : List ℕ}
    (hM : bitDecode Mw = some M) : decodeNat (sumBits Mw) = M.sum := by
  obtain ⟨bs, rfl, hf⟩ := (bitDecode_list_iff Mw M).1 hM
  rw [decodeNat_sumBits]
  congr 1
  clear hM
  induction hf with
  | nil => rfl
  | cons h _ ih => rw [List.map_cons, ih, decodeNat_eq_of_decode h]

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

private theorem portOkRaw_eq {pe pp e p : List Bool} {a b a' b' : ℕ × ℕ}
    (hpe : bitDecode pe = some a) (hpp : bitDecode pp = some b) (he : bitDecode e = some a')
    (hp : bitDecode p = some b') : portOkRaw (delimit pe ++ pp) e p = portOk a b a' b' := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  obtain ⟨a1', a2'⟩ := a'
  obtain ⟨b1', b2'⟩ := b'
  obtain ⟨h1, h2⟩ := decode_pair_fields hpe
  obtain ⟨g1, g2⟩ := decode_pair_fields hpp
  obtain ⟨h1', h2'⟩ := decode_pair_fields he
  obtain ⟨g1', g2'⟩ := decode_pair_fields hp
  simp only [portOkRaw, portOk, firstFrame_delimit, afterFrame_delimit,
    decodeNat_eq_of_decode h1, decodeNat_eq_of_decode h2, decodeNat_eq_of_decode h1',
    decodeNat_eq_of_decode h2', decodeNat_eq_of_decode g1, decodeNat_eq_of_decode g2,
    decodeNat_eq_of_decode g1', decodeNat_eq_of_decode g2']

private theorem portRowRaw_eq {Ew Pw e p : List Bool} {E P : List (ℕ × ℕ)} {a b : ℕ × ℕ}
    (hE : bitDecode Ew = some E) (hP : bitDecode Pw = some P) (he : bitDecode e = some a)
    (hp : bitDecode p = some b) : portRowRaw (delimit Ew ++ Pw) e p = portRow E P a b := by
  simp only [portRowRaw, firstFrame_delimit, afterFrame_delimit]
  exact all2_decode (Q := portOk a b) hE hP fun e' p' a' b' he' hp' =>
    portOkRaw_eq he hp he' hp'

private theorem portLtRaw_eq (c : List Bool) {p : List Bool} {pd : ℕ × ℕ}
    (hp : bitDecode p = some pd) : portLtRaw c p = portLt (decodeNat c) pd := by
  obtain ⟨p1, p2⟩ := pd
  obtain ⟨h1, h2⟩ := decode_pair_fields hp
  simp only [portLtRaw, portLt, decodeNat_eq_of_decode h1, decodeNat_eq_of_decode h2]

private theorem ltRaw_eq (c : List Bool) {x y : List Bool} {a b : ℕ}
    (hx : bitDecode x = some a) (hy : bitDecode y = some b) : ltRaw c x y = lt2 a b := by
  simp only [ltRaw, lt2, decodeNat_eq_of_decode hx, decodeNat_eq_of_decode hy]

private theorem bipRaw_eq {Aw e : List Bool} {A : List ℕ} {ed : ℕ × ℕ}
    (hA : bitDecode Aw = some A) (he : bitDecode e = some ed) : bipRaw Aw e = bipOk A ed := by
  obtain ⟨e1, e2⟩ := ed
  obtain ⟨h1, h2⟩ := decode_pair_fields he
  simp only [bipRaw, bipOk]
  rw [anyF_decode (Q := isA e1) hA fun b a hb => by
      simp only [eqRaw, isA, decodeNat_eq_of_decode hb, decodeNat_eq_of_decode h1],
    anyF_decode (Q := isA e2) hA fun b a hb => by
      simp only [eqRaw, isA, decodeNat_eq_of_decode hb, decodeNat_eq_of_decode h2]]

private theorem maskRaw_eq {Aw e b : List Bool} {A : List ℕ} {ed : ℕ × ℕ} {bd : ℕ}
    (hA : bitDecode Aw = some A) (he : bitDecode e = some ed) (hb : bitDecode b = some bd) :
    maskRaw Aw e b = maskRow A ed bd := by
  simp only [maskRaw, maskRow, bipRaw_eq hA he, decodeNat_eq_of_decode hb, decodeNat_two,
    (decodeNat_eq_zero_iff []).2 rfl]

private theorem badRaw_eq {e f g : List Bool} {ed fd gd : ℕ × ℕ} (he : bitDecode e = some ed)
    (hf : bitDecode f = some fd) (hg : bitDecode g = some gd) : badRaw e f g = bad ed fd gd := by
  obtain ⟨e1, e2⟩ := ed
  obtain ⟨f1, f2⟩ := fd
  obtain ⟨h1, h2⟩ := decode_pair_fields he
  obtain ⟨k1, k2⟩ := decode_pair_fields hf
  simp only [badRaw, bad, joinsRaw_eq hg, decodeNat_eq_of_decode h1, decodeNat_eq_of_decode h2,
    decodeNat_eq_of_decode k1, decodeNat_eq_of_decode k2]

private theorem triGRaw_eq {e f g : List Bool} {ed fd gd : ℕ × ℕ} (he : bitDecode e = some ed)
    (hf : bitDecode f = some fd) (hg : bitDecode g = some gd) :
    triGRaw (delimit e ++ f) g = triG ed fd gd := by
  simp only [triGRaw, triG, firstFrame_delimit, afterFrame_delimit, badRaw_eq he hf hg]

private theorem triFRaw_eq {Ew e f : List Bool} {E : List (ℕ × ℕ)} {ed fd : ℕ × ℕ}
    (hE : bitDecode Ew = some E) (he : bitDecode e = some ed) (hf : bitDecode f = some fd) :
    triFRaw (delimit e ++ Ew) f = triF E ed fd := by
  simp only [triFRaw, triF, firstFrame_delimit, afterFrame_delimit]
  exact allF_decode hE fun g gd hg => triGRaw_eq he hf hg

private theorem triERaw_eq {Ew e : List Bool} {E : List (ℕ × ℕ)} {ed : ℕ × ℕ}
    (hE : bitDecode Ew = some E) (he : bitDecode e = some ed) : triERaw Ew e = triE E ed := by
  simp only [triERaw, triE]
  exact allF_decode hE fun f fd hf => triFRaw_eq hE he hf

/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {x w : List Bool} {n K : ℕ} {E : List (ℕ × ℕ)} {tb : ℕ}
    {T : List ℕ} {P : List (ℕ × ℕ)} {M A : List ℕ} (hx : bitDecode x = some (n, E, K))
    (hw : bitDecode w = some (tb, T, P, M, A)) :
    checkRaw x w = checkWith n K E tb T P M A := by
  obtain ⟨hN, hx1⟩ := decode_pair_fields hx
  obtain ⟨hE, hK⟩ := decode_pair_fields hx1
  obtain ⟨htb, hw1⟩ := decode_pair_fields hw
  obtain ⟨hT, hw2⟩ := decode_pair_fields hw1
  obtain ⟨hP, hw3⟩ := decode_pair_fields hw2
  obtain ⟨hM, hA⟩ := decode_pair_fields hw3
  have eN := decodeNat_eq_of_decode hN
  have eK := decodeNat_eq_of_decode hK
  unfold checkRaw checkFields checkWith
  rw [allF_decode (Q := edgeOk (decodeNat (firstFrame x))) hE fun e ed he => edgeOkRaw_eq _ he,
    all2_decode (Q := rowOk E T) hE hT fun e t a b he ht => rowRaw_eq hE hT he ht,
    all2_decode (Q := lt2) (decode_cons decode_zero hT) (decode_snoc hT htb)
      fun a b a' b' ha hb => ltRaw_eq _ ha hb,
    all2_decode (Q := portRow E P) hE hP fun e p a b he hp => portRowRaw_eq hE hP he hp,
    allF_decode (Q := portLt (decodeNat three)) hP fun p pd hp => portLtRaw_eq _ hp,
    allF_decode (Q := triE E) hE fun e ed he => triERaw_eq hE he,
    all2_decode (Q := maskRow A) hE hM fun e b ed bd he hb => maskRaw_eq hA he hb,
    decodeNat_sumBits_list hM, (decodeNat_eq_zero_iff []).2 rfl, decodeNat_three, eN, eK]
  rfl

private theorem verify_of_decode {x w : List Bool} {n K : ℕ} {E : List (ℕ × ℕ)} {tb : ℕ}
    {T : List ℕ} {P : List (ℕ × ℕ)} {M A : List ℕ} (hx : bitDecode x = some (n, E, K))
    (hw : bitDecode w = some (tb, T, P, M, A)) :
    verify (x, w) = checkWith n K E tb T P M A := by
  simp [verify, hx, hw, checkRaw_eq hx hw]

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

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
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
  have c11 := (hF.comp hF).comp hF
  have c12 := (hF.comp hF).comp hA
  have c21 := (hF.comp hA).comp hF
  have c22 := (hF.comp hA).comp hA
  have e1 := (hA.comp hF).comp hF
  have e2 := (hA.comp hF).comp hA
  have p1 := (hA.comp hA).comp hF
  have p2 := (hA.comp hA).comp hA
  have hPortOk : IsPolyTime fun s =>
      portOkRaw (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    combine Bool.or (combine Bool.and (polyNatEq c11 e1) (polyNatEq c12 e2))
      (combine Bool.and (combine Bool.and (combine Bool.and
        (combine Bool.or (polyNotB (polyNatEq c11 e1)) (polyNotB (polyNatEq c21 p1)))
        (combine Bool.or (polyNotB (polyNatEq c11 e2)) (polyNotB (polyNatEq c21 p2))))
        (combine Bool.or (polyNotB (polyNatEq c12 e1)) (polyNotB (polyNatEq c22 p1))))
        (combine Bool.or (polyNotB (polyNatEq c12 e2)) (polyNotB (polyNatEq c22 p2))))
  have hPortRow : IsPolyTime fun s =>
      portRowRaw (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    polyAll2 hPortOk (polyPack (hA.comp hF) (hA.comp hA)) (hF.comp hF) (hF.comp hA)
  have hPortLt : IsPolyTime fun s => portLtRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatLt (hA.comp hF) hF) (polyNatLt (hA.comp hA) hF)
  have hLt : IsPolyTime fun s =>
      ltRaw (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    polyNatLt (hA.comp hF) (hA.comp hA)
  have hEq : IsPolyTime fun s => eqRaw (firstFrame s) (afterFrame s) := polyNatEq hA hF
  have eS := hA.comp hF
  have bS := hA.comp hA
  have hMask : IsPolyTime fun s =>
      maskRaw (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    combine Bool.and (polyNatLt bS (polyConst two))
      (combine Bool.or (polyNatEq bS (polyConst []))
        (combine (fun a b => a != b) (polyAnyF hEq (eS.comp hF) hF)
          (polyAnyF hEq (eS.comp hA) hF)))
  have eR := hF.comp hF
  have fR := hF.comp hA
  have hTriG : IsPolyTime fun s => triGRaw (firstFrame s) (afterFrame s) :=
    polyNotB (combine Bool.or
      (combine Bool.and (polyNatEq (fR.comp hA) (eR.comp hA))
        (polyJoins hA (eR.comp hF) (fR.comp hF)))
      (combine Bool.and (polyNatEq (fR.comp hF) (eR.comp hA))
        (polyJoins hA (eR.comp hF) (fR.comp hA))))
  have hTriF : IsPolyTime fun s => triFRaw (firstFrame s) (afterFrame s) :=
    polyAllF hTriG (polyPack (hF.comp hF) hA) (hF.comp hA)
  have hTriE : IsPolyTime fun s => triERaw (firstFrame s) (afterFrame s) :=
    polyAllF hTriF (polyPack hA hF) hF
  have hN := hX.comp hF
  have hEw := (hX.comp hA).comp hF
  have hK := (hX.comp hA).comp hA
  have htb := hW.comp hF
  have hW1 := hW.comp hA
  have hT := hW1.comp hF
  have hW2 := hW1.comp hA
  have hP := hW2.comp hF
  have hW3 := hW2.comp hA
  have hM := hW3.comp hF
  have hAw := hW3.comp hA
  have hNil := polyConst []
  have k1 := polyAllF hEdge hN hEw
  have k2 := polyAll2 hRow (polyPack hEw hT) hEw hT
  have k3 := polyAll2 hLt hNil (polyPack hNil hT) (polyAppend hT (htb.comp polyDelimit))
  have k4 := polyAll2 hPortRow (polyPack hEw hP) hEw hP
  have k5 := polyAllF hPortLt (polyConst three) hP
  have k6 := polyAllF hTriE hEw hEw
  have k7 := polyAll2 hMask hAw hEw hM
  have k8 := polyNatLt hNil hK
  have k9 := polyNotB (polyNatLt (hM.comp isPolyTime_sumBits) hK)
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
      k1 k2) k3) k4) k5) k6) k7) k8) k9

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hinst : PolyDecodable BipartiteSubgraphDegreeThreeTriangleFreeInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
      polyDecodable_nat)
  have hcert : PolyDecodable Certificate :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod (polyDecodable_list
      polyDecodable_nat) (polyDecodable_prod (polyDecodable_list (polyDecodable_prod
        polyDecodable_nat polyDecodable_nat)) (polyDecodable_prod (polyDecodable_list
          polyDecodable_nat) (polyDecodable_list polyDecodable_nat))))
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) (polyCheckRaw hX hW)
  refine polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode, verify]

/-! ### Completeness -/

private theorem chain_range' :
    ∀ (k a s b : ℕ), s = a + 1 → b = s + k →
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
    · exact absurd ((show x = q.1 from hpq) ▸ (List.of_mem_zip hq).1) hnd.1
    · exact absurd ((show x = p.1 from hpq.symm) ▸ (List.of_mem_zip hp).1) hnd.1
    · exact zip_snd_unique xs ys hnd.2 p hp q hq hpq

private theorem mem_zip_map {X Y : Type} (g : X → Y) :
    ∀ (l : List X) (q : X × Y), q ∈ l.zip (l.map g) → q.1 ∈ l ∧ q.2 = g q.1
  | [], q, h => by simp at h
  | a :: l, q, h => by
    simp only [List.map_cons, List.zip_cons_cons, List.mem_cons] at h
    rcases h with rfl | h
    · simp
    · have := mem_zip_map g l q h
      exact ⟨List.mem_cons_of_mem _ this.1, this.2⟩

private theorem pairOk_of {a : ℕ × ℕ} {b : ℕ} {a' : ℕ × ℕ} {b' : ℕ} (h1 : a = a' → b = b')
    (h2 : ¬ (a'.1 = a.2 ∧ a'.2 = a.1)) : pairOk a b a' b' = true := by
  obtain ⟨x, y⟩ := a
  obtain ⟨x', y'⟩ := a'
  simp only [Prod.mk.injEq] at h1
  simp only at h2
  simp only [pairOk, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_true_eq]
  omega

private theorem portOk_of {a b a' b' : ℕ × ℕ}
    (h : a ≠ a' → (a.1 = a'.1 → b.1 ≠ b'.1) ∧ (a.1 = a'.2 → b.1 ≠ b'.2) ∧
      (a.2 = a'.1 → b.2 ≠ b'.1) ∧ (a.2 = a'.2 → b.2 ≠ b'.2)) : portOk a b a' b' = true := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  obtain ⟨c1, c2⟩ := a'
  obtain ⟨d1, d2⟩ := b'
  simp only [ne_eq, Prod.mk.injEq] at h
  simp only [portOk, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not]
  by_cases h1 : a1 = c1 <;> by_cases h2 : a2 = c2
  · exact Or.inl ⟨h1, h2⟩
  all_goals
    right
    have := h (by omega)
    omega

private theorem sum_map_ite {X : Type} (p : X → Prop) [DecidablePred p] :
    ∀ E : List X,
      (E.map fun e => if p e then 1 else 0).sum = (E.filter fun e => decide (p e)).length
  | [] => rfl
  | e :: E => by
    have ih := sum_map_ite p E
    by_cases h : p e
    · simp only [List.map_cons, List.sum_cons, List.filter_cons, h, decide_true, ↓reduceIte,
        List.length_cons, ih]
      omega
    · simp only [List.map_cons, List.sum_cons, List.filter_cons, h, decide_false, ↓reduceIte,
        Bool.false_eq_true, ih]
      omega

private theorem length_flatMap_pair (E : List (ℕ × ℕ)) :
    (E.flatMap fun e => [e.1, e.2]).length = 2 * E.length := by
  induction E with
  | nil => rfl
  | cons e es ih =>
    rw [List.flatMap_cons, List.length_append, ih, List.length_cons]
    simp only [List.length_cons, List.length_nil]
    omega

private theorem length_pair {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (a : α)
    (b : β) : (bitEncode (a, b)).length = 2 * (bitEncode a).length + 1 + (bitEncode b).length := by
  change (delimit (bitEncode a) ++ bitEncode b).length = _
  simp only [List.length_append, length_delimit]

private theorem length_bitEncode_list_le {α : Type} [BitstringEncoding α] (l : List α) (m : ℕ)
    (h : ∀ b ∈ l, (bitEncode b).length ≤ m) : (bitEncode l).length ≤ l.length * (2 * m + 1) := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons b l ih =>
    have hb := h b (by simp)
    have hl := ih fun c hc => h c (by simp [hc])
    change (delimit (bitEncode b) ++ bitEncode l).length ≤ _
    simp only [List.length_append, length_delimit, List.length_cons, Nat.add_mul]
    omega

private theorem size_decodeNat_le (p : List Bool) : (decodeNat p).size ≤ p.length + 1 := by
  rw [← BinaryNatEncoding.length_encodeNat,
    ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
  exact Cslib.Complexity.FramedCNF.length_normalizeNat_le p

/-- **Completeness.** A well-formed instance with a large bipartite subgraph has a passing
certificate, of length at most `400 (|x| + 1)²` on an encoding `x`. -/
private theorem check_complete {x : List Bool} {n K : ℕ} {E : List (ℕ × ℕ)}
    (hx : bitDecode (α := BipartiteSubgraphDegreeThreeTriangleFreeInstance) x = some (n, E, K))
    (hw : WellFormed (n, E, K))
    (hf : BipartiteSubgraphDegreeThreeTriangleFreeFeasible (n, E, K)) :
    ∃ c : Certificate, checkWith n K E c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2 = true ∧
      (bitEncode c).length ≤ 400 * (x.length + 1) ^ 2 := by
  classical
  obtain ⟨⟨hnd, hE⟩, hdeg, hcf, hK0, -⟩ := hw
  obtain ⟨es, hsub, hKes, ⟨col⟩⟩ := hf
  dsimp only at hnd hE hK0 hsub hKes
  have hE' : ∀ e ∈ E, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 := fun e he =>
    ⟨(hE e he).1, (hE e he).2.1, (hE e he).2.2.1⟩
  set m := E.length with hm_def
  -- The endpoints of the edges.
  let NV : Finset ℕ := (E.flatMap fun e => [e.1, e.2]).toFinset
  have hmemNV : ∀ e ∈ E, e.1 ∈ NV ∧ e.2 ∈ NV := by
    intro e he
    constructor <;> rw [List.mem_toFinset, List.mem_flatMap] <;> exact ⟨e, he, by simp⟩
  have hNVlt : ∀ v ∈ NV, v < n := by
    intro v hv
    rw [List.mem_toFinset, List.mem_flatMap] at hv
    obtain ⟨e, he, hv⟩ := hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact (hE e he).1
    · exact (hE e he).2.1
  have hNVcard : NV.card ≤ 2 * m := by
    have h2 := List.toFinset_card_le (E.flatMap fun e => [e.1, e.2])
    rw [length_flatMap_pair] at h2
    exact h2
  -- The degree bound gives ports below `3`.
  let pt : ℕ → ℕ × ℕ → ℕ := fun u e =>
    (E.filter fun e' => decide (e'.1 = u) || decide (e'.2 = u)).idxOf e
  have hF3 : ∀ u, u < n →
      (E.filter fun e' => decide (e'.1 = u) || decide (e'.2 = u)).length ≤ 3 := by
    intro u hu
    have hFnd := hnd.filter (fun e' => decide (e'.1 = u) || decide (e'.2 = u))
    rw [← List.toFinset_card_of_nodup hFnd]
    have hd := hdeg ⟨u, hu⟩
    rw [← SimpleGraph.card_neighborFinset_eq_degree] at hd
    refine le_trans (Finset.card_le_card_of_injOn (fun e : ℕ × ℕ => e.1 + e.2 - u) ?_ ?_)
      (le_trans (Finset.card_image_le (f := Fin.val)) hd)
    · rintro ⟨a, b⟩ he
      rw [Finset.mem_coe, List.mem_toFinset, List.mem_filter] at he
      obtain ⟨he, hinc⟩ := he
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hinc
      obtain ⟨ha, hb, hab, -⟩ := hE _ he
      dsimp only at ha hb hab
      rw [Finset.mem_coe, Finset.mem_image]
      rcases hinc with h | h
      · refine ⟨⟨b, hb⟩, ?_, by dsimp only; omega⟩
        rw [SimpleGraph.mem_neighborFinset, graph_adj]
        refine ⟨fun hh => hab ?_, Or.inl ?_⟩
        · have := congrArg Fin.val hh
          dsimp only at this
          omega
        · change (u, b) ∈ E
          rw [← h]
          exact he
      · refine ⟨⟨a, ha⟩, ?_, by dsimp only; omega⟩
        rw [SimpleGraph.mem_neighborFinset, graph_adj]
        refine ⟨fun hh => hab ?_, Or.inr ?_⟩
        · have := congrArg Fin.val hh
          dsimp only at this
          omega
        · change (a, u) ∈ E
          rw [← h]
          exact he
    · rintro ⟨a, b⟩ he ⟨c, d⟩ he' heq
      rw [Finset.mem_coe, List.mem_toFinset, List.mem_filter] at he he'
      simp only [Bool.or_eq_true, decide_eq_true_eq] at he he'
      dsimp only at heq
      have hr := (hE _ he.1).2.2.2
      dsimp only at hr
      rcases he.2 with h1 | h1 <;> rcases he'.2 with h2 | h2
      · exact Prod.ext (by dsimp only; omega) (by dsimp only; omega)
      · exact absurd (show (b, a) ∈ E by
          rw [show b = c by omega, show a = d by omega]; exact he'.1) hr
      · exact absurd (show (b, a) ∈ E by
          rw [show b = c by omega, show a = d by omega]; exact he'.1) hr
      · exact Prod.ext (by dsimp only; omega) (by dsimp only; omega)
  have hpt_lt : ∀ e ∈ E, ∀ u, (e.1 = u ∨ e.2 = u) → u < n → pt u e < 3 := by
    intro e he u hu hun
    have hm : e ∈ E.filter (fun e' => decide (e'.1 = u) || decide (e'.2 = u)) :=
      List.mem_filter.2 ⟨he, by simpa using hu⟩
    exact lt_of_lt_of_le (List.idxOf_lt_length_of_mem hm) (hF3 u hun)
  have hpt_ne : ∀ e ∈ E, ∀ e', e ≠ e' → ∀ u, (e.1 = u ∨ e.2 = u) → pt u e ≠ pt u e' := by
    intro e he e' hne u hu heq
    have hm : e ∈ E.filter (fun e' => decide (e'.1 = u) || decide (e'.2 = u)) :=
      List.mem_filter.2 ⟨he, by simpa using hu⟩
    exact hne ((List.idxOf_inj hm).1 heq)
  -- The certificate.
  let A : List ℕ := (NV.filter fun v => ∃ h : v < n, col ⟨v, h⟩ = 1).sort (· ≤ ·)
  let T : List ℕ := List.range' 1 m
  let P : List (ℕ × ℕ) := E.map fun e => (pt e.1 e, pt e.2 e)
  let M : List ℕ := E.map fun e => if e ∈ es then 1 else 0
  refine ⟨(m + 1, T, P, M, A), ?_, ?_⟩
  · change checkWith n K E (m + 1) T P M A = true
    simp only [checkWith, Bool.and_eq_true]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ⟨?_, ?_⟩⟩, ?_⟩, ?_⟩
    · exact List.all_eq_true.2 fun e he => by
        simp [edgeOk, (hE e he).1, (hE e he).2.1, (hE e he).2.2.1]
    · have hlenT : E.length = T.length := by simp [T, hm_def]
      simp only [pairsOk, rowOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
      refine ⟨hlenT, fun p hp => ⟨hlenT, fun q hq =>
        pairOk_of (zip_snd_unique E T hnd p hp q hq) ?_⟩⟩
      rintro ⟨h1, h2⟩
      apply (hE p.1 (List.of_mem_zip hp).1).2.2.2
      have : q.1 = (p.1.2, p.1.1) := Prod.ext h1 h2
      rw [← this]
      exact (List.of_mem_zip hq).1
    · rw [chainOk_iff]
      exact ⟨by simp [T], chain_range' m 0 1 (m + 1) rfl (by omega)⟩
    · have hlenP : E.length = P.length := by simp [P]
      simp only [portsOk, portRow, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
      refine ⟨hlenP, fun p hp => ⟨hlenP, fun q hq => portOk_of fun hne => ?_⟩⟩
      obtain ⟨hpE, hp2⟩ := mem_zip_map _ E p hp
      obtain ⟨-, hq2⟩ := mem_zip_map _ E q hq
      rw [hp2, hq2]
      dsimp only
      refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
      · rw [← h]
        exact hpt_ne _ hpE _ hne _ (Or.inl rfl)
      · rw [← h]
        exact hpt_ne _ hpE _ hne _ (Or.inl rfl)
      · rw [← h]
        exact hpt_ne _ hpE _ hne _ (Or.inr rfl)
      · rw [← h]
        exact hpt_ne _ hpE _ hne _ (Or.inr rfl)
    · refine List.all_eq_true.2 fun q hq => ?_
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hq
      have h1 := hpt_lt e he e.1 (Or.inl rfl) (hE e he).1
      have h2 := hpt_lt e he e.2 (Or.inr rfl) (hE e he).2.1
      simp [portLt, h1, h2]
    · -- No triangle makes the triangle test fail.
      refine List.all_eq_true.2 fun e he => List.all_eq_true.2 fun f hf =>
        List.all_eq_true.2 fun g hg => ?_
      simp only [triG, Bool.not_eq_true']
      cases hb : bad e f g
      · rfl
      · exfalso
        simp only [bad, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hb
        have hEe := hE' e he
        have hEf := hE' f hf
        rcases hb with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hcf _ (SimpleGraph.is3Clique_iff.2 ⟨⟨e.1, hEe.1⟩, ⟨e.2, hEe.2.1⟩, ⟨f.1, hEf.1⟩,
            adj_of_joins hE' he (by simp [joins]), adj_of_joins hE' hg h2,
            adj_of_joins hE' hf (by simp [joins, h1]), rfl⟩)
        · exact hcf _ (SimpleGraph.is3Clique_iff.2 ⟨⟨e.1, hEe.1⟩, ⟨e.2, hEe.2.1⟩, ⟨f.2, hEf.2.1⟩,
            adj_of_joins hE' he (by simp [joins]), adj_of_joins hE' hg h2,
            adj_of_joins hE' hf (by simp [joins, h1]), rfl⟩)
    · simp [M]
    · have hAiff : ∀ w (hw : w < n), w ∈ NV → (A.any (isA w) = true ↔ col ⟨w, hw⟩ = 1) := by
        intro w hw hwN
        simp only [List.any_eq_true, isA, decide_eq_true_eq, A, Finset.mem_sort,
          Finset.mem_filter]
        constructor
        · rintro ⟨y, ⟨-, hy, hc⟩, rfl⟩
          exact hc
        · intro hc
          exact ⟨w, ⟨hwN, hw, hc⟩, rfl⟩
      refine List.all_eq_true.2 fun q hq => ?_
      obtain ⟨hqE, hq2⟩ := mem_zip_map _ E q hq
      rw [hq2]
      by_cases hes : q.1 ∈ es
      · simp only [hes, ↓reduceIte, maskRow, Nat.one_lt_ofNat, decide_true, Bool.true_and,
          one_ne_zero, decide_false, Bool.false_or]
        obtain ⟨ha, hb, hne, -⟩ := hE q.1 hqE
        have hadj : (Cslib.Complexity.Karp.edgeGraph n es).Adj ⟨q.1.1, ha⟩ ⟨q.1.2, hb⟩ :=
          eg_adj.2 ⟨fun h => hne (congrArg Fin.val h), Or.inl hes⟩
        have hcne := col.valid hadj
        have key : A.any (isA q.1.1) = true ↔ ¬ A.any (isA q.1.2) = true := by
          rw [hAiff q.1.1 ha (hmemNV q.1 hqE).1, hAiff q.1.2 hb (hmemNV q.1 hqE).2, Fin.ext_iff,
            Fin.ext_iff]
          have h1 := (col ⟨q.1.1, ha⟩).isLt
          have h2 := (col ⟨q.1.2, hb⟩).isLt
          have h3 : (col ⟨q.1.1, ha⟩).val ≠ (col ⟨q.1.2, hb⟩).val := fun h => hcne (Fin.ext h)
          simp only [Fin.val_one]
          omega
        simp only [bipOk, bne_iff_ne, ne_eq]
        intro hxy
        rw [hxy] at key
        exact iff_not_self key
      · simp [maskRow, hes]
    · exact decide_eq_true hK0
    · have hMsum : M.sum = (E.filter fun e => decide (e ∈ es)).length :=
        sum_map_ite (fun e => e ∈ es) E
      have hles : es.length ≤ (E.filter fun e => decide (e ∈ es)).length := by
        have := (hsub.filter (fun e => decide (e ∈ es))).length_le
        rwa [List.filter_eq_self.2 (fun a ha => by simpa using ha)] at this
      simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_lt]
      omega
  · -- The certificate is short.
    have hm : m ≤ x.length := decoded_middle_list_length_le hx
    have hnsz : n.size ≤ x.length + 1 := by
      obtain ⟨hN, -⟩ := decode_pair_fields hx
      rw [← decodeNat_eq_of_decode hN]
      exact (size_decodeNat_le _).trans (by have := length_frames x; omega)
    set B := x.length + 1 with hB
    have hB1 : 1 ≤ B := by omega
    have hBB : B ≤ B * B := Nat.le_mul_self B
    have hs_n : ∀ a, a ≤ n → (bitEncode a).length ≤ B + 2 := fun a ha => by
      rw [BinaryNatEncoding.length_bitEncode]
      exact (Nat.size_le_size ha).trans (by omega)
    have hs_m : ∀ a, a ≤ m + 1 → (bitEncode a).length ≤ B + 2 := fun a ha => by
      rw [BinaryNatEncoding.length_bitEncode]
      exact (Nat.size_le_size ha).trans ((Nat.size_le.2 Nat.lt_two_pow_self).trans (by omega))
    have hs_3 : ∀ a, a < 3 → (bitEncode a).length ≤ B + 2 := fun a ha => by
      rw [BinaryNatEncoding.length_bitEncode]
      exact (Nat.size_le_size (show a ≤ 3 by omega)).trans
        ((Nat.size_le.2 (by decide : 3 < 2 ^ 2)).trans (by omega))
    have hsz : ∀ l : List ℕ, (∀ a ∈ l, (bitEncode a).length ≤ B + 2) →
        (bitEncode l).length ≤ l.length * (2 * (B + 2) + 1) := fun l h =>
      length_bitEncode_list_le l (B + 2) h
    have eA := hsz A fun a ha => hs_n a (hNVlt a (by
      simp only [A, Finset.mem_sort, Finset.mem_filter] at ha
      exact ha.1)).le
    have eT := hsz T fun a ha => hs_m a (by
      simp only [T, List.mem_range'_1] at ha
      omega)
    have eM := hsz M fun a ha => hs_m a (by
      obtain ⟨e, -, rfl⟩ := List.mem_map.1 ha
      split_ifs <;> omega)
    have eP := length_bitEncode_list_le P (3 * (B + 2) + 1) fun q hq => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hq
      rw [length_pair]
      have h1 := hs_3 _ (hpt_lt e he e.1 (Or.inl rfl) (hE e he).1)
      have h2 := hs_3 _ (hpt_lt e he e.2 (Or.inr rfl) (hE e he).2.1)
      omega
    have hAlen : A.length ≤ NV.card := by
      simp only [A, Finset.length_sort]
      exact Finset.card_filter_le _ _
    have hTlen : T.length = m := by simp [T]
    have hPlen : P.length = m := by simp [P, hm_def]
    have hMlen : M.length = m := by simp [M, hm_def]
    have lA : A.length ≤ 2 * B := by omega
    have lT : T.length ≤ B := by omega
    have lP : P.length ≤ B := by omega
    have lM : M.length ≤ B := by omega
    have eA' := eA.trans (Nat.mul_le_mul_right (2 * (B + 2) + 1) lA)
    have eT' := eT.trans (Nat.mul_le_mul_right (2 * (B + 2) + 1) lT)
    have eM' := eM.trans (Nat.mul_le_mul_right (2 * (B + 2) + 1) lM)
    have eP' := eP.trans (Nat.mul_le_mul_right (2 * (3 * (B + 2) + 1) + 1) lP)
    have s1 := hs_m (m + 1) le_rfl
    simp only [length_pair]
    nlinarith

end Helpers

/-- **BIPARTITE SUBGRAPH on triangle-free graphs of maximum degree 3 belongs to NP.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem bipartiteSubgraphDegreeThreeTriangleFree_mem_NP :
    bipartiteSubgraphDegreeThreeTriangleFreeDec ∈ Cslib.Complexity.NP
    := by
  classical
  refine ⟨Polynomial.C 400 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : MetaMathlibExt.BitstringEncoding.bitDecode
      (α := BipartiteSubgraphDegreeThreeTriangleFreeInstance) x with
  | none => simp [bipartiteSubgraphDegreeThreeTriangleFreeDec, hx, verify]
  | some i =>
    obtain ⟨n, E, K⟩ := i
    simp only [bipartiteSubgraphDegreeThreeTriangleFreeDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hwf, hfeas⟩
      obtain ⟨⟨tb, T, P, M, A⟩, hc, hlen⟩ := check_complete hx hwf hfeas
      refine ⟨MetaMathlibExt.BitstringEncoding.bitEncode (tb, T, P, M, A),
        by simpa using hlen, ?_⟩
      rw [verify_of_decode hx (MetaMathlibExt.BitstringEncoding.bitDecode_bitEncode _)]
      exact hc
    · rintro ⟨w, -, hv⟩
      cases hw : MetaMathlibExt.BitstringEncoding.bitDecode (α := Certificate) w with
      | none =>
        rw [verify_of_decode_none_right hw] at hv
        exact absurd hv (by simp)
      | some c =>
        obtain ⟨tb, T, P, M, A⟩ := c
        rw [verify_of_decode hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.BipartiteSubgraphDegreeThreeTriangleFree
