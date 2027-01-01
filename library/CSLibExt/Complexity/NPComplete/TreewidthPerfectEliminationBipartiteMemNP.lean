/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TreewidthPerfectEliminationBipartiteSatDecPolyManyOneRedTreewidthPerfectEliminationBipartite
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.TreewidthRankedBags
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds

/-!
# TREEWIDTH OF PERFECT ELIMINATION BIPARTITE GRAPHS belongs to NP

INSTANCE: a perfect elimination bipartite graph `G = (V, E)` and an integer `K`.
QUESTION: is the treewidth of `G` at most `K`?

This is TREEWIDTH restricted to perfect elimination bipartite graphs: the instance type, graph,
well-formedness and question are those of `CSLibExt.Complexity.NPComplete.TreewidthDefs`, and the
restriction is added to well-formedness. The predicate is
`FeedbackVertexSetPerfectEliminationBipartite.IsPerfectEliminationBipartite` from
`CSLibExt.Complexity.NPComplete.FeedbackVertexSetPerfectEliminationBipartiteDefs` (Mathlib's
`SimpleGraph.IsBipartite` plus a perfect edge elimination ordering, given as a list of vertex
pairs). The decision problem `treewidthPerfectEliminationBipartiteDec` and its well-formedness
`PerfectEliminationBipartiteWellFormed` are defined with the SAT reduction
`satDec_polyManyOneRed_treewidthPerfectEliminationBipartite`.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

This module proves `treewidthPerfectEliminationBipartite_mem_NP`, in the namespace
`MetaMathlibExt.Complexity.NPComplete.TreewidthPerfectEliminationBipartite`: TREEWIDTH OF PERFECT
ELIMINATION BIPARTITE GRAPHS belongs to NP.
-/

public section

namespace MetaMathlibExt.Complexity.NPComplete.TreewidthPerfectEliminationBipartite

open Treewidth
open FeedbackVertexSetPerfectEliminationBipartite (IsPerfectEliminationBipartite
  IsPerfectEdgeEliminationOrdering IsBisimplicialIn endpoints)
open BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-! ### The check on decoded certificates -/

/-- An entry `(t, a, b)` of the elimination ordering: its position `t` and its edge `a b`. -/
private abbrev Entry := ℕ × (ℕ × ℕ)

/-- A row `(u, d, B)` for a vertex `u` on an edge: a rank `d` and the earlier vertices `B` of the
bag of `u`. -/
private abbrev Row := ℕ × (ℕ × List ℕ)

/-- A certificate: a two-colouring certificate, the elimination ordering and the rows. -/
private abbrev Cert := List (ℕ × ℕ) × List Entry × List Row

/-- The numbers `u` and `v` differ and the edge list `E` joins them. -/
private def joins (E : List (ℕ × ℕ)) (u v : ℕ) : Bool :=
  !decide (u = v) && (E.contains (u, v) || E.contains (v, u))

/-- Some entry before position `t` has `x` as an endpoint. -/
private def earlier (Es : List Entry) (t x : ℕ) : Bool :=
  Es.any fun s => decide (s.1 < t) && (decide (s.2.1 = x) || decide (s.2.2 = x))

/-- Some entry has `x` as an endpoint. -/
private def covered (Es : List Entry) (x : ℕ) : Bool :=
  Es.any fun s => decide (s.2.1 = x) || decide (s.2.2 = x)

/-- The bisimplicial test of entry `s` on the vertices `x` and `y`. -/
private def pairOk (E : List (ℕ × ℕ)) (Es : List Entry) (s : Entry) (x y : ℕ) : Bool :=
  !joins E s.2.1 x || !joins E s.2.2 y || earlier Es s.1 x || earlier Es s.1 y || joins E x y

/-- Entry `s` is an edge whose endpoints are not endpoints of earlier entries, and it is
bisimplicial among the vertices of the rows. -/
private def entryOk (E : List (ℕ × ℕ)) (Es : List Entry) (R : List Row) (s : Entry) : Bool :=
  joins E s.2.1 s.2.2 && !earlier Es s.1 s.2.1 && !earlier Es s.1 s.2.2 &&
    R.all fun r => R.all fun r' => pairOk E Es s r.1 r'.1

/-- Some row is the row of `x`. -/
private def hasRow (R : List Row) (x : ℕ) : Bool := R.any fun r => decide (r.1 = x)

/-- The row of `u` has `v` among its earlier vertices. -/
private def inBag (R : List Row) (u v : ℕ) : Bool :=
  R.any fun r => decide (r.1 = u) && r.2.2.contains v

/-- The edge `e` has a covered endpoint, both endpoints have rows, and the bag of one endpoint
holds the other. -/
private def edgeOk (Es : List Entry) (R : List Row) (e : ℕ × ℕ) : Bool :=
  (covered Es e.1 || covered Es e.2) && hasRow R e.1 && hasRow R e.2 &&
    (inBag R e.1 e.2 || inBag R e.2 e.1)

/-- Row `p` has a smaller rank than row `r`, and each earlier vertex of `r` is the vertex of `p`
or one of its earlier vertices. -/
private def parentOk (r p : Row) : Bool :=
  decide (p.2.1 < r.2.1) && r.2.2.all fun a => (p.1 :: p.2.2).contains a

/-- Row `r` has at most `k` earlier vertices, and none or a parent row. -/
private def rowOk (k : ℕ) (R : List Row) (r : Row) : Bool :=
  !decide (k < r.2.2.length) && (r.2.2.isEmpty || R.any (parentOk r))

/-- Read colour `1` if any occurrence of `v` in the edges paired with `C` has that colour,
and `0` otherwise, including for isolated vertices. -/
private def colour (E C : List (ℕ × ℕ)) (v : ℕ) : ℕ :=
  if (E.zip C).any fun p =>
      (decide (p.1.1 = v) && decide (p.2.1 = 1)) || (decide (p.1.2 = v) && decide (p.2.2 = 1))
  then 1 else 0

/-- The edges form a simple graph on `n` vertices, and `C` lists exactly the endpoint colours
of a proper two-colouring, in edge order. -/
private def coloursOk (n : ℕ) (E C : List (ℕ × ℕ)) : Bool :=
  decide (E.dedup = E) && decide (C = E.map fun e => (colour E C e.1, colour E C e.2)) &&
    E.all fun e => decide (e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ E ∧
      colour E C e.1 ≠ colour E C e.2)

/-- The first coordinates increase strictly and are all below `n`. -/
private def ordered {α : Type} (l : List (ℕ × α)) (n : ℕ) : Bool :=
  decide ((l.map Prod.fst).Pairwise (· < ·)) && l.all fun a => decide (a.1 < n)

/-- The check of a certificate `(C, Es, R)` against an instance `(n, E, k)`. -/
private def check (i : TreewidthInstance) (c : Cert) : Bool :=
  coloursOk i.1 i.2.1 c.1 && ordered c.2.1 i.1 && ordered c.2.2 i.1 &&
    c.2.1.all (entryOk i.2.1 c.2.1 c.2.2) && i.2.1.all (edgeOk c.2.1 c.2.2) &&
    c.2.2.all (rowOk i.2.2 c.2.2)

/-- Run the typed check on the encoded pair, rejecting a failed decode of either component. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := TreewidthInstance × Cert) (delimit q.1 ++ q.2)).elim false
    fun p => check p.1 p.2

variable {n k : ℕ} {E : List (ℕ × ℕ)}

private theorem adj_iff_joins (u v : Fin n) :
    (Graph (n, E, k)).Adj u v ↔ joins E u v = true := by
  rw [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  simp only [joins, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    Bool.or_eq_true, List.contains_iff_mem, ne_eq, Fin.ext_iff]

/-- Keys that increase strictly order the positions. -/
private theorem lt_iff_of_pairwise {Es : List Entry} (h : (Es.map Prod.fst).Pairwise (· < ·))
    {i j : ℕ} (hi : i < Es.length) (hj : j < Es.length) : Es[j].1 < Es[i].1 ↔ j < i := by
  have h' := (List.sortedLT_iff_pairwise.2 h).getElem_lt_getElem_iff
    (i := j) (j := i) (hi := by simpa using hj) (hj := by simpa using hi)
  rw [List.getElem_map, List.getElem_map] at h'
  exact h'

private theorem earlier_iff {Es : List Entry} (h : (Es.map Prod.fst).Pairwise (· < ·)) {i : ℕ}
    (hi : i < Es.length) (x : ℕ) :
    earlier Es Es[i].1 x = true ↔
      ∃ j, ∃ hj : j < Es.length, j < i ∧ (Es[j].2.1 = x ∨ Es[j].2.2 = x) := by
  simp only [earlier, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true]
  constructor
  · rintro ⟨s, hs, hlt, hx⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hs
    exact ⟨j, hj, (lt_iff_of_pairwise h hi hj).1 hlt, hx⟩
  · rintro ⟨j, hj, hlt, hx⟩
    exact ⟨Es[j], List.getElem_mem hj, (lt_iff_of_pairwise h hi hj).2 hlt, hx⟩

/-! ### Soundness -/

/-- The edges of the entries on `Fin n`, once every endpoint is a vertex. -/
private def toEdges (Es : List Entry) (h : ∀ s ∈ Es, s.2.1 < n ∧ s.2.2 < n) :
    List (Fin n × Fin n) :=
  Es.pmap (fun s hs => (⟨s.2.1, hs.1⟩, ⟨s.2.2, hs.2⟩)) h

private theorem getElem_toEdges {Es : List Entry} {h : ∀ s ∈ Es, s.2.1 < n ∧ s.2.2 < n} {i : ℕ}
    (hi : i < Es.length) : (toEdges Es h)[i]'(by simpa [toEdges] using hi) =
      (⟨Es[i].2.1, (h _ (List.getElem_mem hi)).1⟩, ⟨Es[i].2.2, (h _ (List.getElem_mem hi)).2⟩) := by
  simp [toEdges]

private theorem mem_endpoints_take {Es : List Entry} {h : ∀ s ∈ Es, s.2.1 < n ∧ s.2.2 < n}
    (i : ℕ) (v : Fin n) : v ∈ endpoints ((toEdges Es h).take i) ↔
      ∃ j, ∃ hj : j < Es.length, j < i ∧ (Es[j].2.1 = v ∨ Es[j].2.2 = v) := by
  simp only [endpoints, Set.mem_ofPred_eq, List.mem_take_iff_getElem]
  constructor
  · rintro ⟨e, ⟨j, hj, rfl⟩, hv⟩
    have hj' : j < Es.length := by simp only [toEdges, List.length_pmap] at hj; omega
    refine ⟨j, hj', by omega, ?_⟩
    simp only [toEdges, List.getElem_pmap, Fin.ext_iff] at hv
    exact hv.imp Eq.symm Eq.symm
  · rintro ⟨j, hj, hji, hv⟩
    refine ⟨(toEdges Es h)[j]'(by simp [toEdges, hj]), ⟨j, by simp [toEdges]; omega, rfl⟩, ?_⟩
    simp only [toEdges, List.getElem_pmap, Fin.ext_iff]
    exact hv.imp Eq.symm Eq.symm

private theorem mem_endpoints {Es : List Entry} {h : ∀ s ∈ Es, s.2.1 < n ∧ s.2.2 < n}
    (v : Fin n) : v ∈ endpoints (toEdges Es h) ↔ covered Es v = true := by
  simp only [endpoints, Set.mem_ofPred_eq, covered, List.any_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, toEdges, List.mem_pmap]
  constructor
  · rintro ⟨e, ⟨s, hs, rfl⟩, hv⟩
    simp only [Fin.ext_iff] at hv
    exact ⟨s, hs, hv.imp Eq.symm Eq.symm⟩
  · rintro ⟨s, hs, hv⟩
    exact ⟨_, ⟨s, hs, rfl⟩, by simp only [Fin.ext_iff]; exact hv.imp Eq.symm Eq.symm⟩

private theorem lt_of_joins (hw : WellFormed (n, E, k)) {u v : ℕ} (h : joins E u v = true) :
    u < n ∧ v < n := by
  simp only [joins, Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem] at h
  rcases h.2 with h | h
  · exact ⟨(hw.2 _ h).1, (hw.2 _ h).2.1⟩
  · exact ⟨(hw.2 _ h).2.1, (hw.2 _ h).1⟩

/-- An endpoint of an edge has a row. -/
private theorem hasRow_of_joins {Es : List Entry} {R : List Row}
    (hedge : ∀ e ∈ E, edgeOk Es R e = true) {u v : ℕ} (h : joins E u v = true) :
    ∃ r ∈ R, r.1 = v := by
  simp only [joins, Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem] at h
  rcases h.2 with h | h
  · have := hedge _ h
    simp only [edgeOk, hasRow, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at this
    exact this.1.2
  · have := hedge _ h
    simp only [edgeOk, hasRow, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at this
    exact this.1.1.2

/-- The entries give a perfect edge elimination ordering. -/
private theorem peeo_of_entries {Es : List Entry} {R : List Row} (hw : WellFormed (n, E, k))
    (hord : (Es.map Prod.fst).Pairwise (· < ·)) (hent : ∀ s ∈ Es, entryOk E Es R s = true)
    (hedge : ∀ e ∈ E, edgeOk Es R e = true) :
    ∃ es, IsPerfectEdgeEliminationOrdering (Graph (n, E, k)) es := by
  have spec (s) (hs : s ∈ Es) := hent s hs
  simp only [entryOk, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at spec
  have hin : ∀ s ∈ Es, s.2.1 < n ∧ s.2.2 < n := fun s hs => lt_of_joins hw (spec s hs).1.1.1
  refine ⟨toEdges Es hin, fun i hi => ?_, fun x y hx hy hxy => ?_⟩
  · have hi' : i < Es.length := by simpa [toEdges] using hi
    obtain ⟨⟨⟨hab, hna⟩, hnb⟩, hpairs⟩ := spec _ (List.getElem_mem hi')
    rw [getElem_toEdges hi']
    have notIn (z : ℕ) (hz : z < n) (hz' : earlier Es Es[i].1 z = false) :
        (⟨z, hz⟩ : Fin n) ∈ (endpoints ((toEdges Es hin).take i))ᶜ := by
      rw [Set.mem_compl_iff, mem_endpoints_take]
      intro hm
      rw [← earlier_iff hord hi'] at hm
      simp [hm] at hz'
    refine ⟨notIn _ _ hna, notIn _ _ hnb, (adj_iff_joins _ _).2 hab, ?_⟩
    intro x hx y hy hax hby
    rw [adj_iff_joins] at hax hby ⊢
    obtain ⟨r, hr, hrx⟩ := hasRow_of_joins hedge hax
    obtain ⟨r', hr', hry⟩ := hasRow_of_joins hedge hby
    have hp := hpairs r hr r' hr'
    have hx' : earlier Es Es[i].1 x = false := by
      rw [Set.mem_compl_iff, mem_endpoints_take, ← earlier_iff hord hi'] at hx
      simpa using hx
    have hy' : earlier Es Es[i].1 y = false := by
      rw [Set.mem_compl_iff, mem_endpoints_take, ← earlier_iff hord hi'] at hy
      simpa using hy
    simp only [pairOk, hrx, hry, hax, hby, hx', hy', Bool.not_true, Bool.false_or] at hp
    exact hp
  · rw [adj_iff_joins] at hxy
    simp only [joins, Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hxy
    rw [mem_endpoints] at hx hy
    rcases hxy.2 with h | h
    · have := hedge _ h
      simp only [edgeOk, Bool.and_eq_true, Bool.or_eq_true] at this
      rcases this.1.1.1 with h' | h'
      · exact hx h'
      · exact hy h'
    · have := hedge _ h
      simp only [edgeOk, Bool.and_eq_true, Bool.or_eq_true] at this
      rcases this.1.1.1 with h' | h'
      · exact hy h'
      · exact hx h'

/-- The vertices of `Fin n` whose numbers lie in `l`. -/
private def bagOf (n : ℕ) (l : List ℕ) : Finset (Fin n) := Finset.univ.filter fun v => (v : ℕ) ∈ l

private theorem card_bagOf_le (l : List ℕ) : (bagOf n l).card ≤ l.length := by
  classical
  calc (bagOf n l).card ≤ l.toFinset.card :=
        Finset.card_le_card_of_injOn (fun v => (v : ℕ))
          (fun v hv => by simpa [bagOf] using hv) (fun a _ b _ h => Fin.ext h)
    _ ≤ l.length := List.toFinset_card_le l

/-- The row of `v`, if any. -/
private def rowOf (R : List Row) (v : ℕ) : Option Row := R.find? fun r => decide (r.1 = v)

private theorem rowOf_eq {R : List Row} (h : (R.map Prod.fst).Pairwise (· < ·)) {r : Row}
    (hr : r ∈ R) : rowOf R r.1 = some r := by
  obtain ⟨r', hr'⟩ : ∃ r', rowOf R r.1 = some r' :=
    Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨r, hr, by simp⟩)
  have hk := List.find?_some hr'
  simp only [decide_eq_true_eq] at hk
  rw [hr', List.inj_on_of_nodup_map (h.imp ne_of_lt) (List.mem_of_find?_eq_some hr') hr hk]

/-- Rows that cover the edges and have parents give a tree decomposition of width at most `k`. -/
private theorem treewidth_of_rows {Es : List Entry} {R : List Row}
    (hord : (R.map Prod.fst).Pairwise (· < ·)) (hlt : ∀ r ∈ R, r.1 < n)
    (hedge : ∀ e ∈ E, edgeOk Es R e = true) (hrow : ∀ r ∈ R, rowOk k R r = true) :
    TreewidthAtMost (Graph (n, E, k)) k := by
  classical
  let d : Fin n → ℕ := fun v => ((rowOf R v).map (·.2.1)).getD 0
  let B : Fin n → Finset (Fin n) := fun v => bagOf n (((rowOf R v).map (·.2.2)).getD [])
  have hB (v : Fin n) (r : Row) (hr : r ∈ R) (hrv : r.1 = v) :
      d v = r.2.1 ∧ B v = bagOf n r.2.2 := by
    have := rowOf_eq hord hr
    rw [hrv] at this
    simp only [d, B, this, Option.map_some, Option.getD_some, and_self]
  have hnone (v : Fin n) (hv : rowOf R v = none) : B v = ∅ := by
    simp [B, hv, bagOf]
  refine treewidthAtMost_of_rankedBags d B (fun u => ?_) (fun u v huv => ?_) (fun u => ?_)
  · cases hu : rowOf R u with
    | none => simp [hnone u hu]
    | some r =>
      have hr := List.mem_of_find?_eq_some hu
      have hk := hrow r hr
      simp only [rowOk, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
        not_lt] at hk
      simp only [B, hu, Option.map_some, Option.getD_some]
      exact (card_bagOf_le _).trans hk.1
  · rw [adj_iff_joins] at huv
    simp only [joins, Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem] at huv
    have cover (a b : Fin n) (hab : ((a : ℕ), (b : ℕ)) ∈ E) : b ∈ B a ∨ a ∈ B b := by
      have := hedge _ hab
      simp only [edgeOk, inBag, Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true,
        decide_eq_true_eq, List.contains_iff_mem] at this
      rcases this.2 with ⟨r, hr, hra, hrb⟩ | ⟨r, hr, hrb, hra⟩
      · left
        rw [(hB a r hr hra).2]
        simpa [bagOf] using hrb
      · right
        rw [(hB b r hr hrb).2]
        simpa [bagOf] using hra
    rcases huv.2 with h | h
    · exact cover u v h
    · exact (cover v u h).symm
  · cases hu : rowOf R u with
    | none => exact Or.inl (hnone u hu)
    | some r =>
      have hr := List.mem_of_find?_eq_some hu
      have hru : r.1 = u := by simpa using List.find?_some hu
      have hk := hrow r hr
      simp only [rowOk, Bool.and_eq_true, Bool.or_eq_true, List.isEmpty_iff,
        List.any_eq_true] at hk
      rcases hk.2 with h0 | ⟨p, hp, hpar⟩
      · left
        rw [(hB u r hr hru).2, h0]
        simp [bagOf]
      · right
        simp only [parentOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
          List.contains_iff_mem] at hpar
        refine ⟨⟨p.1, hlt p hp⟩, ?_, ?_⟩
        · rw [(hB ⟨p.1, hlt p hp⟩ p hp rfl).1, (hB u r hr hru).1]
          exact hpar.1
        · rw [(hB ⟨p.1, hlt p hp⟩ p hp rfl).2, (hB u r hr hru).2]
          intro v hv
          simp only [bagOf, Finset.mem_filter, Finset.mem_univ, true_and] at hv
          rcases List.mem_cons.1 (hpar.2 _ hv) with h | h
          · exact Finset.mem_insert.2 (Or.inl (Fin.ext h))
          · exact Finset.mem_insert.2 (Or.inr (by simpa [bagOf] using h))

/-- **Soundness.** A passing certificate gives a well-formed instance whose graph is perfect
elimination bipartite and has treewidth at most `k`. -/
private theorem check_sound {c : Cert} (h : check (n, E, k) c = true) :
    PerfectEliminationBipartiteWellFormed (n, E, k) ∧ TreewidthFeasible (n, E, k) := by
  obtain ⟨C, Es, R⟩ := c
  simp only [check, ordered, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hgc, hEs⟩, hR⟩, hent⟩, hedge⟩, hrow⟩ := h
  simp only [coloursOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    List.dedup_eq_self] at hgc
  obtain ⟨⟨hnd, -⟩, hcol⟩ := hgc
  have hw : WellFormed (n, E, k) := by
    refine ⟨hnd, fun e he => ?_⟩
    obtain ⟨hu, hv, hne, hrev, -⟩ := hcol e he
    exact ⟨hu, hv, hne, hrev⟩
  refine ⟨⟨hw, ?_, peeo_of_entries hw hEs.1 hent hedge⟩, treewidth_of_rows hR.1 hR.2 hedge hrow⟩
  refine ⟨SimpleGraph.Coloring.mk (fun v => ⟨colour E C v, by unfold colour; split <;> decide⟩)
    (fun {u v} huv => ?_)⟩
  rw [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at huv
  intro heq
  rcases huv.2 with h | h
  · exact (hcol _ h).2.2.2.2 (congrArg Fin.val heq)
  · exact (hcol _ h).2.2.2.2 (congrArg Fin.val heq.symm)

/-! ### Completeness -/

/-- Restricting the bags to `S` keeps a parent for every nonempty restricted bag: go down the ranks
past the vertices outside `S`. -/
private theorem prune_parent {d : Fin n → ℕ} {B : Fin n → Finset (Fin n)} (S : Finset (Fin n))
    (hp : ∀ u, B u = ∅ ∨ ∃ p, d p < d u ∧ B u ⊆ insert p (B p)) (u : Fin n) :
    B u ∩ S = ∅ ∨ ∃ p ∈ S, d p < d u ∧ B u ∩ S ⊆ insert p (B p ∩ S) := by
  classical
  suffices key : ∀ m u, d u = m →
      B u ∩ S = ∅ ∨ ∃ p ∈ S, d p < d u ∧ B u ∩ S ⊆ insert p (B p ∩ S) from key _ u rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro u hm
    rcases hp u with h0 | ⟨p, hlt, hsub⟩
    · exact Or.inl (by simp [h0])
    by_cases hpS : p ∈ S
    · refine Or.inr ⟨p, hpS, hlt, fun v hv => ?_⟩
      obtain ⟨hvB, hvS⟩ := Finset.mem_inter.1 hv
      rcases Finset.mem_insert.1 (hsub hvB) with rfl | hvp
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_inter.2 ⟨hvp, hvS⟩)
    have hsub' : B u ∩ S ⊆ B p ∩ S := fun v hv => by
      obtain ⟨hvB, hvS⟩ := Finset.mem_inter.1 hv
      rcases Finset.mem_insert.1 (hsub hvB) with rfl | hvp
      · exact absurd hvS hpS
      · exact Finset.mem_inter.2 ⟨hvp, hvS⟩
    rcases ih (d p) (hm ▸ hlt) p rfl with h0 | ⟨q, hqS, hqlt, hq⟩
    · exact Or.inl (Finset.subset_empty.1 (h0 ▸ hsub'))
    · exact Or.inr ⟨q, hqS, by omega, hsub'.trans hq⟩

/-- The endpoints of a perfect edge elimination ordering are distinct. -/
private theorem nodup_ends {G : SimpleGraph (Fin n)} {es : List (Fin n × Fin n)}
    (h : IsPerfectEdgeEliminationOrdering G es) : (es.flatMap fun e => [e.1, e.2]).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨fun e he => ?_, List.pairwise_iff_getElem.2 fun i j hi hj hij => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
    simp [(h.1 i hi).2.2.1.ne]
  · intro x hx hx'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hx'
    have hmem : x ∈ endpoints (es.take j) :=
      ⟨es[i], List.mem_take_iff_getElem.2 ⟨i, by omega, rfl⟩, hx⟩
    rcases hx' with rfl | rfl
    · exact (h.1 j hj).1 hmem
    · exact (h.1 j hj).2.1 hmem

private theorem length_ends {α : Type*} (l : List (α × α)) :
    (l.flatMap fun e => [e.1, e.2]).length = 2 * l.length := by
  induction l <;> simp_all [Nat.mul_succ]

/-- A perfect edge elimination ordering has at most `n / 2` and at most `|E|` edges. -/
private theorem length_le_of_peeo {es : List (Fin n × Fin n)}
    (h : IsPerfectEdgeEliminationOrdering (Graph (n, E, k)) es) :
    2 * es.length ≤ n ∧ es.length ≤ E.length := by
  have hnd := nodup_ends h
  refine ⟨by have := hnd.length_le_card; rw [length_ends, Fintype.card_fin] at this; exact this, ?_⟩
  have hsub : ((es.flatMap fun e => [e.1, e.2]).map Fin.val) ⊆ E.flatMap fun e => [e.1, e.2] := by
    intro x hx
    simp only [List.mem_map, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hx
    obtain ⟨v, ⟨e, he, hv⟩, rfl⟩ := hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
    have hadj := (adj_iff_joins _ _).1 (h.1 i hi).2.2.1
    simp only [joins, Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hadj
    simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
    rcases hadj.2 with h' | h' <;> rcases hv with rfl | rfl
    · exact ⟨_, h', Or.inl rfl⟩
    · exact ⟨_, h', Or.inr rfl⟩
    · exact ⟨_, h', Or.inr rfl⟩
    · exact ⟨_, h', Or.inl rfl⟩
  have := ((hnd.map Fin.val_injective).subperm hsub).length_le
  rw [List.length_map, length_ends, length_ends] at this
  omega

/-- The entries of an ordering: each edge with its position. -/
private def entriesOf (es : List (Fin n × Fin n)) : List Entry :=
  es.mapIdx fun t e => (t, (e.1 : ℕ), (e.2 : ℕ))

private theorem getElem_entriesOf (es : List (Fin n × Fin n)) {i : ℕ} (hi : i < es.length) :
    (entriesOf es)[i]'(by simp [entriesOf, hi]) = (i, (es[i].1 : ℕ), (es[i].2 : ℕ)) := by
  simp [entriesOf, List.getElem_mapIdx]

private theorem pairwise_entriesOf (es : List (Fin n × Fin n)) :
    ((entriesOf es).map Prod.fst).Pairwise (· < ·) := by
  have : (entriesOf es).map Prod.fst = List.range es.length := by
    apply List.ext_getElem (by simp [entriesOf])
    intro i h₁ h₂
    simp [entriesOf, List.getElem_mapIdx]
  rw [this]
  exact List.pairwise_lt_range

private theorem lt_of_mem_entriesOf {es : List (Fin n × Fin n)} {s : Entry}
    (hs : s ∈ entriesOf es) : s.1 < es.length ∧ s.2.1 < n ∧ s.2.2 < n := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hs
  have hi' : i < es.length := by simpa [entriesOf] using hi
  rw [getElem_entriesOf es hi']
  exact ⟨hi', (es[i].1).isLt, (es[i].2).isLt⟩

private theorem toEdges_entriesOf (es : List (Fin n × Fin n))
    (h : ∀ s ∈ entriesOf es, s.2.1 < n ∧ s.2.2 < n) : toEdges (entriesOf es) h = es := by
  apply List.ext_getElem (by simp [toEdges, entriesOf])
  intro i h₁ h₂
  simp [toEdges, entriesOf, List.getElem_mapIdx]

/-- For a well-formed instance, the entries of a perfect edge elimination ordering have strictly
increasing positions below `n`, pass the entry checks against any rows and cover an endpoint of
each edge. -/
private theorem entries_ok (hw : WellFormed (n, E, k)) {es : List (Fin n × Fin n)}
    (h : IsPerfectEdgeEliminationOrdering (Graph (n, E, k)) es) (R : List Row) :
    ordered (entriesOf es) n = true ∧
      (∀ s ∈ entriesOf es, entryOk E (entriesOf es) R s = true) ∧
      ∀ e ∈ E, (covered (entriesOf es) e.1 || covered (entriesOf es) e.2) = true := by
  set Es := entriesOf es with hEs
  have hin : ∀ s ∈ Es, s.2.1 < n ∧ s.2.2 < n := fun s hs => (lt_of_mem_entriesOf hs).2
  have hte : toEdges Es hin = es := toEdges_entriesOf es hin
  have hord : (Es.map Prod.fst).Pairwise (· < ·) := pairwise_entriesOf es
  have hlenEs : Es.length = es.length := by simp [hEs, entriesOf]
  have hear (i : ℕ) (hi : i < es.length) (x : Fin n) :
      earlier Es i x = true ↔ x ∈ endpoints (es.take i) := by
    have h₁ := earlier_iff hord (hlenEs ▸ hi) x
    have h₂ := mem_endpoints_take (h := hin) i x
    rw [hte] at h₂
    rw [h₂, ← h₁]
    simp only [hEs, getElem_entriesOf es hi]
  have hcov (x : Fin n) : covered Es x = true ↔ x ∈ endpoints es := by
    rw [← mem_endpoints (h := hin), hte]
  obtain ⟨h2n, -⟩ := length_le_of_peeo h
  refine ⟨?_, fun s hs => ?_, fun e he => ?_⟩
  · simp only [ordered, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨hord, fun a ha => ?_⟩
    have := (lt_of_mem_entriesOf ha).1
    omega
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hs
    have hi' : i < es.length := by simpa [hEs, entriesOf] using hi
    have bp := h.1 i hi'
    have hs' : Es[i] = (i, (es[i].1 : ℕ), (es[i].2 : ℕ)) := getElem_entriesOf es hi'
    have notE (x : Fin n) (hx : x ∈ (endpoints (es.take i))ᶜ) : earlier Es i x = false := by
      cases hx' : earlier Es i x
      · rfl
      · exact absurd ((hear i hi' x).1 hx') hx
    have hpair (x y : ℕ) : pairOk E Es Es[i] x y = true := by
      rw [hs']
      unfold pairOk
      cases hax : joins E (es[i].1 : ℕ) x <;> cases hby : joins E (es[i].2 : ℕ) y <;>
        simp only [Bool.not_false, Bool.true_or, Bool.not_true, Bool.false_or]
      have hx := (lt_of_joins hw hax).2
      have hy := (lt_of_joins hw hby).2
      cases hex : earlier Es i x <;> cases hey : earlier Es i y <;>
        simp only [Bool.true_or, Bool.or_true, Bool.false_or]
      have hxW : (⟨x, hx⟩ : Fin n) ∈ (endpoints (es.take i))ᶜ := fun hm => by
        rw [← hear i hi'] at hm
        simp [hm] at hex
      have hyW : (⟨y, hy⟩ : Fin n) ∈ (endpoints (es.take i))ᶜ := fun hm => by
        rw [← hear i hi'] at hm
        simp [hm] at hey
      exact (adj_iff_joins (⟨x, hx⟩ : Fin n) ⟨y, hy⟩).1
        (bp.2.2.2 _ hxW _ hyW ((adj_iff_joins _ _).2 hax) ((adj_iff_joins _ _).2 hby))
    simp only [entryOk, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true]
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, fun r _ r' _ => hpair _ _⟩
    · rw [hs']
      exact (adj_iff_joins _ _).1 bp.2.2.1
    · rw [hs']
      exact notE _ bp.1
    · rw [hs']
      exact notE _ bp.2.1
  · obtain ⟨h₁, h₂, hne, -⟩ := hw.2 e he
    have hadj : (Graph (n, E, k)).Adj ⟨e.1, h₁⟩ ⟨e.2, h₂⟩ := by
      rw [adj_iff_joins]
      simp only [joins, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
        Bool.or_eq_true, List.contains_iff_mem]
      exact ⟨hne, Or.inl he⟩
    by_contra hc
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hc
    refine h.2 ⟨e.1, h₁⟩ ⟨e.2, h₂⟩ (fun hm => ?_) (fun hm => ?_) hadj
    · rw [← hcov] at hm
      simp [hm] at hc
    · rw [← hcov] at hm
      simp [hm] at hc

/-- The vertices on an edge of `E`. -/
private def onEdge (n : ℕ) (E : List (ℕ × ℕ)) : Finset (Fin n) :=
  Finset.univ.filter fun v => ∃ e ∈ E, e.1 = v ∨ e.2 = v

/-- One row per vertex on an edge, with its rank and its bag restricted to those vertices. -/
private noncomputable def rowsOf (n : ℕ) (E : List (ℕ × ℕ)) (d : Fin n → ℕ)
    (B : Fin n → Finset (Fin n)) : List Row :=
  ((List.finRange n).filter fun v => decide (v ∈ onEdge n E)).map fun v : Fin n =>
    ((v : ℕ), d v, (B v ∩ onEdge n E).toList.map Fin.val)

private theorem mem_rowsOf {d : Fin n → ℕ} {B : Fin n → Finset (Fin n)} {r : Row} :
    r ∈ rowsOf n E d B ↔ ∃ v : Fin n, v ∈ onEdge n E ∧
      r = ((v : ℕ), d v, (B v ∩ onEdge n E).toList.map Fin.val) := by
  simp only [rowsOf, List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
  exact ⟨fun ⟨v, hv, h⟩ => ⟨v, hv, h.symm⟩, fun ⟨v, hv, h⟩ => ⟨v, hv, h.symm⟩⟩

private theorem length_onEdge_le :
    ((List.finRange n).filter fun v => decide (v ∈ onEdge n E)).length ≤ 2 * E.length := by
  have hnd : (((List.finRange n).filter fun v => decide (v ∈ onEdge n E)).map Fin.val).Nodup :=
    ((List.nodup_finRange n).filter _).map Fin.val_injective
  have hsub : (((List.finRange n).filter fun v => decide (v ∈ onEdge n E)).map Fin.val) ⊆
      E.flatMap fun e => [e.1, e.2] := by
    intro x hx
    simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq,
      onEdge, Finset.mem_filter, Finset.mem_univ] at hx
    obtain ⟨v, ⟨e, he, hv⟩, rfl⟩ := hx
    simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
    exact ⟨e, he, hv.imp Eq.symm Eq.symm⟩
  have := (hnd.subperm hsub).length_le
  rwa [List.length_map, length_ends] at this

private theorem card_onEdge_le : (onEdge n E).card ≤ 2 * E.length := by
  classical
  calc (onEdge n E).card ≤ (E.flatMap fun e => [e.1, e.2]).toFinset.card := by
        refine Finset.card_le_card_of_injOn (fun v => (v : ℕ)) (fun v hv => ?_)
          (fun a _ b _ h => Fin.ext h)
        simp only [onEdge, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hv
        obtain ⟨e, he, hv⟩ := hv
        simp only [Finset.mem_coe, List.mem_toFinset, List.mem_flatMap, List.mem_cons,
          List.not_mem_nil, or_false]
        exact ⟨e, he, hv.imp Eq.symm Eq.symm⟩
    _ ≤ (E.flatMap fun e => [e.1, e.2]).length := List.toFinset_card_le _
    _ = 2 * E.length := length_ends E

/-- In a well-formed instance, suppose each set of earlier vertices has size at most `k`, each
edge has one end in the other end's set, and each nonempty set is contained in the union of a
lower-ranked parent's singleton and its set. The resulting rows are ordered below `n`, pass the
row checks and give both endpoints and the required bag inclusion for each edge. -/
private theorem rows_ok (hw : WellFormed (n, E, k)) {d : Fin n → ℕ} {B : Fin n → Finset (Fin n)}
    (hB : ∀ u, (B u).card ≤ k) (he : ∀ u v, (Graph (n, E, k)).Adj u v → v ∈ B u ∨ u ∈ B v)
    (hp : ∀ u, B u = ∅ ∨ ∃ p, d p < d u ∧ B u ⊆ insert p (B p)) :
    ordered (rowsOf n E d B) n = true ∧
      (∀ e ∈ E, (hasRow (rowsOf n E d B) e.1 && hasRow (rowsOf n E d B) e.2 &&
        (inBag (rowsOf n E d B) e.1 e.2 || inBag (rowsOf n E d B) e.2 e.1)) = true) ∧
      ∀ r ∈ rowsOf n E d B, rowOk k (rowsOf n E d B) r = true := by
  classical
  set R := rowsOf n E d B with hR
  have rowIn (v : Fin n) (hv : v ∈ onEdge n E) :
      ((v : ℕ), d v, (B v ∩ onEdge n E).toList.map Fin.val) ∈ R :=
    mem_rowsOf.2 ⟨v, hv, rfl⟩
  have inS (e : ℕ × ℕ) (he : e ∈ E) (v : Fin n) (hv : e.1 = v ∨ e.2 = v) : v ∈ (onEdge n E) := by
    simp only [onEdge, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨e, he, hv⟩
  refine ⟨?_, fun e hE => ?_, fun r hr => ?_⟩
  · simp only [ordered, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨?_, fun a ha => ?_⟩
    · simp only [hR, rowsOf, List.map_map]
      refine List.Pairwise.map _ (fun a b h => ?_) ((List.pairwise_lt_finRange n).filter _)
      exact h
    · obtain ⟨v, -, rfl⟩ := mem_rowsOf.1 ha
      exact v.isLt
  · obtain ⟨h₁, h₂, hne, -⟩ := hw.2 e hE
    have hadj : (Graph (n, E, k)).Adj ⟨e.1, h₁⟩ ⟨e.2, h₂⟩ := by
      rw [adj_iff_joins]
      simp only [joins, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
        Bool.or_eq_true, List.contains_iff_mem]
      exact ⟨hne, Or.inl hE⟩
    have hS₁ : (⟨e.1, h₁⟩ : Fin n) ∈ (onEdge n E) := inS e hE _ (Or.inl rfl)
    have hS₂ : (⟨e.2, h₂⟩ : Fin n) ∈ (onEdge n E) := inS e hE _ (Or.inr rfl)
    simp only [hasRow, inBag, Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true,
      decide_eq_true_eq, List.contains_iff_mem]
    refine ⟨⟨⟨_, rowIn _ hS₁, rfl⟩, ⟨_, rowIn _ hS₂, rfl⟩⟩, ?_⟩
    rcases he _ _ hadj with h | h
    · refine Or.inl ⟨_, rowIn _ hS₁, rfl, ?_⟩
      simp only [List.mem_map, Finset.mem_toList, Finset.mem_inter]
      exact ⟨_, ⟨h, hS₂⟩, rfl⟩
    · refine Or.inr ⟨_, rowIn _ hS₂, rfl, ?_⟩
      simp only [List.mem_map, Finset.mem_toList, Finset.mem_inter]
      exact ⟨_, ⟨h, hS₁⟩, rfl⟩
  · obtain ⟨v, hv, rfl⟩ := mem_rowsOf.1 hr
    simp only [rowOk, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt,
      Bool.or_eq_true, List.isEmpty_iff, List.any_eq_true]
    refine ⟨?_, ?_⟩
    · rw [List.length_map, Finset.length_toList]
      exact (Finset.card_le_card Finset.inter_subset_left).trans (hB v)
    · rcases prune_parent (onEdge n E) hp v with h0 | ⟨p, hpS, hlt, hsub⟩
      · left
        simp [h0]
      · right
        refine ⟨_, rowIn p hpS, ?_⟩
        simp only [parentOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
          List.contains_iff_mem]
        refine ⟨hlt, fun a ha => ?_⟩
        simp only [List.mem_map, Finset.mem_toList] at ha
        obtain ⟨w, hw', rfl⟩ := ha
        rcases Finset.mem_insert.1 (hsub hw') with rfl | hwp
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_map.2 ⟨w, Finset.mem_toList.2 hwp, rfl⟩)

/-- For a well-formed treewidth instance with a bipartite graph, recording the two colours on
both ends of each edge gives a passing list of colour pairs, one per edge. -/
private theorem colours_complete (hw : WellFormed (n, E, k)) (hb : (Graph (n, E, k)).IsBipartite) :
    ∃ C, coloursOk n E C = true ∧ C.length = E.length ∧ ∀ q ∈ C, q.1 < 2 ∧ q.2 < 2 := by
  obtain ⟨f⟩ := hb
  let g (x : ℕ) := if h : x < n then (f ⟨x, h⟩).val else 0
  have hg (x : ℕ) : g x < 2 := by
    unfold g
    split
    · exact (f _).isLt
    · decide
  let C := E.map fun e => (g e.1, g e.2)
  have hz : E.zip C = E.map fun e => (e, g e.1, g e.2) := by
    apply List.ext_getElem (by simp [C])
    intro i hi hj
    simp [C]
  have read (x : ℕ) (e : ℕ × ℕ) (he : e ∈ E) (hx : e.1 = x ∨ e.2 = x) :
      colour E C x = g x := by
    unfold colour
    split <;> rename_i h <;>
      simp only [hz, List.any_eq_true, List.mem_map, Bool.or_eq_true, Bool.and_eq_true,
        decide_eq_true_eq] at h
    · obtain ⟨_, ⟨a, _, rfl⟩, h⟩ := h
      rcases h with ⟨rfl, ha⟩ | ⟨rfl, ha⟩ <;> exact ha.symm
    · have hne : g x ≠ 1 := by
        intro h1
        apply h
        refine ⟨_, ⟨e, he, rfl⟩, ?_⟩
        rcases hx with rfl | rfl
        · exact Or.inl ⟨rfl, h1⟩
        · exact Or.inr ⟨rfl, h1⟩
      have := hg x
      omega
  refine ⟨C, ?_, List.length_map _, ?_⟩
  · simp only [coloursOk, Bool.and_eq_true, decide_eq_true_eq, List.dedup_eq_self, List.all_eq_true]
    refine ⟨⟨hw.1, List.map_congr_left fun e he => ?_⟩, fun e he => ?_⟩
    · rw [read _ e he (.inl rfl), read _ e he (.inr rfl)]
    · obtain ⟨hu, hv, hne, hrev⟩ := hw.2 e he
      refine ⟨hu, hv, hne, hrev, ?_⟩
      rw [read _ e he (.inl rfl), read _ e he (.inr rfl)]
      simp only [g, hu, hv, ↓reduceDIte]
      refine Fin.val_ne_of_ne (f.valid ?_)
      rw [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
      exact ⟨fun h => hne (congrArg Fin.val h), Or.inl he⟩
  · intro q hq
    obtain ⟨e, _, rfl⟩ := List.mem_map.1 hq
    exact ⟨hg _, hg _⟩

/-- **Completeness.** A well-formed perfect elimination bipartite instance of treewidth at most
`k` has a passing certificate with one pair of colours below `2` per edge, at most `|E|` entries
and at most `2 |E|` rows. Positions and vertex numbers are below `n`, ranks are at most `n`, and
each row lists at most `2 |E|` earlier vertices. -/
private theorem check_complete (hw : PerfectEliminationBipartiteWellFormed (n, E, k))
    (htw : TreewidthFeasible (n, E, k)) :
    ∃ c : Cert, check (n, E, k) c = true ∧
      (c.1.length = E.length ∧ ∀ q ∈ c.1, q.1 < 2 ∧ q.2 < 2) ∧
      (c.2.1.length ≤ E.length ∧ ∀ s ∈ c.2.1, s.1 < n ∧ s.2.1 < n ∧ s.2.2 < n) ∧
      c.2.2.length ≤ 2 * E.length ∧ ∀ r ∈ c.2.2, r.1 < n ∧ r.2.1 ≤ n ∧
        r.2.2.length ≤ 2 * E.length ∧ ∀ a ∈ r.2.2, a < n := by
  classical
  obtain ⟨hwf, hbip, es, hes⟩ := hw
  obtain ⟨C, hC, hClen, hCcol⟩ := colours_complete hwf hbip
  obtain ⟨d, B, hd, hB, he, hp⟩ := htw.rankedBags
  obtain ⟨hEs, hent, hcov⟩ := entries_ok hwf hes (rowsOf n E d B)
  obtain ⟨hR, hedge, hrow⟩ := rows_ok hwf hB he hp
  obtain ⟨-, hlen⟩ := length_le_of_peeo hes
  refine ⟨(C, entriesOf es, rowsOf n E d B), ?_, ⟨hClen, hCcol⟩, ⟨?_, fun s hs => ?_⟩, ?_,
    fun r hr => ?_⟩
  · simp only [check, Bool.and_eq_true, List.all_eq_true]
    refine ⟨⟨⟨⟨⟨hC, hEs⟩, hR⟩, hent⟩, fun e he' => ?_⟩, hrow⟩
    have h₁ := hcov e he'
    have h₂ := hedge e he'
    simp only [Bool.and_eq_true] at h₂
    simp only [edgeOk, Bool.and_eq_true]
    exact ⟨⟨⟨h₁, h₂.1.1⟩, h₂.1.2⟩, h₂.2⟩
  · simpa [entriesOf] using hlen
  · obtain ⟨h₁, h₂, h₃⟩ := lt_of_mem_entriesOf hs
    have : es.length ≤ n := by have := (length_le_of_peeo hes).1; omega
    exact ⟨by omega, h₂, h₃⟩
  · simpa [rowsOf] using length_onEdge_le (n := n) (E := E)
  · obtain ⟨v, hv, rfl⟩ := mem_rowsOf.1 hr
    refine ⟨v.isLt, hd v, ?_, fun a ha => ?_⟩
    · rw [List.length_map, Finset.length_toList]
      exact (Finset.card_le_card Finset.inter_subset_right).trans card_onEdge_le
    · obtain ⟨w, -, rfl⟩ := List.mem_map.1 ha
      exact w.isLt

/-! ### The size of the certificate -/

open Cslib.Complexity.PolyTimeKit

/-- A well-formed perfect elimination bipartite instance with a decomposition of width at most
`k` has a passing certificate of at most `200 (L + 1)³` bits, where `L` is the length of the
instance's canonical encoding. -/
private theorem exists_short_cert (hw : PerfectEliminationBipartiteWellFormed (n, E, k))
    (htw : TreewidthFeasible (n, E, k)) :
    ∃ c : Cert, check (n, E, k) c = true ∧
      (bitEncode c).length ≤ 200 * ((bitEncode (n, E, k)).length + 1) ^ 3 := by
  obtain ⟨⟨C, Es, R⟩, hc, ⟨hClen, hCcol⟩, ⟨hEslen, hEsb⟩, hRlen, hRb⟩ := check_complete hw htw
  refine ⟨(C, Es, R), hc, ?_⟩
  simp only at hClen hCcol hEslen hEsb hRlen hRb
  have hlen : E.length ≤ (bitEncode (n, E, k)).length ∧ n.size ≤ (bitEncode (n, E, k)).length := by
    simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
    have := length_le_length_bitEncode E
    omega
  generalize (bitEncode (n, E, k)).length = L at hlen ⊢
  have hlt : ∀ v, v < n → v.size ≤ L := fun _ hv => (Nat.size_le_size hv.le).trans hlen.2
  have hC : (bitEncode C).length ≤ C.length * (2 * 4 + 1) := by
    apply length_bitEncode_list_le
    intro q hq
    simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
    obtain ⟨h₁, h₂⟩ := hCcol q hq
    have := size_le_self q.1
    have := size_le_self q.2
    omega
  have hEs : (bitEncode Es).length ≤ Es.length * (2 * (5 * L + 2) + 1) := by
    apply length_bitEncode_list_le
    intro s hs
    obtain ⟨h₀, h₁, h₂⟩ := hEsb s hs
    simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
    have := hlt _ h₀
    have := hlt _ h₁
    have := hlt _ h₂
    omega
  have hR : (bitEncode R).length ≤ R.length * (2 * (4 * L + 2 + 2 * L * (2 * L + 1)) + 1) := by
    apply length_bitEncode_list_le
    intro r hr
    obtain ⟨h₀, h₁, h₂, h₃⟩ := hRb r hr
    simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
    have hB := list_nat_encode_length_le r.2.2 L fun a ha => hlt a (h₃ a ha)
    have hBL : r.2.2.length * (2 * L + 1) ≤ 2 * L * (2 * L + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    have := hlt _ h₀
    have := (Nat.size_le_size h₁).trans hlen.2
    omega
  simp only [length_bitEncode_prod]
  have hEs' : Es.length * (2 * (5 * L + 2) + 1) ≤ L * (2 * (5 * L + 2) + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  have hR' : R.length * (2 * (4 * L + 2 + 2 * L * (2 * L + 1)) + 1) ≤
      2 * L * (2 * (4 * L + 2 + 2 * L * (2 * L + 1)) + 1) := Nat.mul_le_mul_right _ (by omega)
  have hpoly : 2 * (L * 9) + 2 * (L * (2 * (5 * L + 2) + 1)) + 2 +
      2 * L * (2 * (4 * L + 2 + 2 * L * (2 * L + 1)) + 1) ≤ 200 * (L + 1) ^ 3 := by
    ring_nf
    nlinarith [sq_nonneg L]
  omega

/-! ### Running time -/

/-- With bitstring encodings of the input and payload types, a raw polynomial-time list of
key-value pairs and a raw polynomial-time bound admit a raw polynomial-time test for strictly
increasing keys below that bound. -/
@[local fun_prop]
private theorem polyOrdered {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {l : α → List (ℕ × β)} {b : α → ℕ} (hl : PolyRaw l) (hb : PolyRaw b) :
    PolyRaw (fun a => ordered (l a) (b a)) := by
  unfold ordered
  refine PolyRaw.and_comp ?_ (by fun_prop)
  refine (PolyRaw.listPairwise (h := fun a => (l a).map Prod.fst)
    (R := fun _ x y => decide (x < y)) (by fun_prop) (by fun_prop)).congr fun a => ?_
  simp

attribute [local fun_prop] PolyRaw.zip in
/-- The decoded instance and certificate check is raw polynomial-time. -/
private theorem polyCheck : PolyRaw fun z : TreewidthInstance × Cert => check z.1 z.2 := by
  unfold check coloursOk colour entryOk pairOk edgeOk covered hasRow inBag
    rowOk parentOk earlier joins
  simp only [List.contains_eq_mem, ne_eq, decide_not, Bool.decide_and]
  fun_prop

/-- **TREEWIDTH OF PERFECT ELIMINATION BIPARTITE GRAPHS belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem treewidthPerfectEliminationBipartite_mem_NP :
    treewidthPerfectEliminationBipartiteDec ∈ Cslib.Complexity.NP := by
  classical
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  have cp := polyCanonical_prod cn cn
  have dp := polyDecodable_prod dn dn
  have ci : PolyCanonical TreewidthInstance :=
    polyCanonical_prod cn (polyCanonical_prod (polyCanonical_list cp) cn)
  have di : PolyDecodable TreewidthInstance :=
    polyDecodable_prod dn (polyDecodable_prod (polyDecodable_list dp) dn)
  have cc : PolyCanonical Cert :=
    polyCanonical_prod (polyCanonical_list cp) (polyCanonical_prod
      (polyCanonical_list (polyCanonical_prod cn cp))
      (polyCanonical_list (polyCanonical_prod cn (polyCanonical_prod cn (polyCanonical_list cn)))))
  have dc : PolyDecodable Cert :=
    polyDecodable_prod (polyDecodable_list dp) (polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod dn dp))
      (polyDecodable_list (polyDecodable_prod dn (polyDecodable_prod dn (polyDecodable_list dn)))))
  refine mem_NP_of_polyRaw
    (P := fun i => PerfectEliminationBipartiteWellFormed i ∧ TreewidthFeasible i) ci di cc dc
    (fun x => ?_) polyCheck (fun _ _ => check_sound) (Polynomial.C 200 * (Polynomial.X + 1) ^ 3) ?_
  · unfold treewidthPerfectEliminationBipartiteDec
    cases bitDecode (α := TreewidthInstance) x <;> simp
  · rintro i ⟨hw, hf⟩
    obtain ⟨c, hc, hsize⟩ := exists_short_cert hw hf
    exact ⟨c, hc, by simpa using hsize⟩

end MetaMathlibExt.Complexity.NPComplete.TreewidthPerfectEliminationBipartite
