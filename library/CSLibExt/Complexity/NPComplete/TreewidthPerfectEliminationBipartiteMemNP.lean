/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TreewidthPerfectEliminationBipartiteSatDecPolyManyOneRedTreewidthPerfectEliminationBipartite
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.BanksWinnerMemNP
import CSLibExt.Complexity.NPComplete.ClosureCertificatesRaw
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Complexity.NPComplete.ResourceConstrainedSchedulingMemNP
import CSLibExt.Complexity.NPComplete.TreewidthRankedBags
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts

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
open MaximumLeafSpanningTree (ascending ascending_iff)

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

/-- The check of a certificate `(C, Es, R)` against an instance `(n, E, k)`. -/
private def check (i : TreewidthInstance) (c : Cert) : Bool :=
  GraphColoring.Verification.ok i.1 2 i.2.1 c.1 &&
    (c.2.1.isEmpty || ascending Prod.fst c.2.1 (i.1, 0, 0)) &&
    (c.2.2.isEmpty || ascending Prod.fst c.2.2 (i.1, 0, [])) &&
    c.2.1.all (entryOk i.2.1 c.2.1 c.2.2) && i.2.1.all (edgeOk c.2.1 c.2.2) &&
    c.2.2.all (rowOk i.2.2 c.2.2)

variable {n k : ℕ} {E : List (ℕ × ℕ)}

private theorem adj_iff_joins (u v : Fin n) :
    (Graph (n, E, k)).Adj u v ↔ joins E u v = true := by
  rw [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  simp only [joins, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    Bool.or_eq_true, List.contains_iff_mem, ne_eq, Fin.ext_iff]

/-- Keys that increase strictly order the positions. -/
private theorem lt_iff_of_pairwise {Es : List Entry} (h : (Es.map Prod.fst).Pairwise (· < ·))
    {i j : ℕ} (hi : i < Es.length) (hj : j < Es.length) : Es[j].1 < Es[i].1 ↔ j < i := by
  have hp : ∀ a b (ha : a < Es.length) (hb : b < Es.length), a < b → Es[a].1 < Es[b].1 := by
    intro a b ha hb hab
    have := List.pairwise_iff_getElem.1 h a b (by simpa using ha) (by simpa using hb) hab
    simpa using this
  constructor
  · intro hlt
    by_contra hge
    rcases Nat.lt_or_ge i j with h' | h'
    · exact absurd (hp i j hi hj h') (by omega)
    · obtain rfl : i = j := by omega
      omega
  · exact hp j i hj hi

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
  simp only [check, Bool.and_eq_true, Bool.or_eq_true, List.isEmpty_iff, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hgc, hEs⟩, hR⟩, hent⟩, hedge⟩, hrow⟩ := h
  obtain ⟨hwf, hcol⟩ := GraphColoring.Verification.sound hgc
  have hw : WellFormed (n, E, k) := hwf
  have ordEs : (Es.map Prod.fst).Pairwise (· < ·) := by
    rcases hEs with h0 | ha
    · simp [h0]
    · exact (ascending_iff.1 ha).2.1
  have ordR : (R.map Prod.fst).Pairwise (· < ·) ∧ ∀ r ∈ R, r.1 < n := by
    rcases hR with h0 | ha
    · simp [h0]
    · exact (ascending_iff.1 ha).2
  refine ⟨⟨hw, hcol, peeo_of_entries hw ordEs hent hedge⟩, ?_⟩
  exact treewidth_of_rows ordR.1 ordR.2 hedge hrow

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

/-- The entries of a perfect edge elimination ordering pass the entry checks, against any rows. -/
private theorem entries_ok (hw : WellFormed (n, E, k)) {es : List (Fin n × Fin n)}
    (h : IsPerfectEdgeEliminationOrdering (Graph (n, E, k)) es) (R : List Row) :
    ((entriesOf es).isEmpty || ascending Prod.fst (entriesOf es) (n, 0, 0)) = true ∧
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
  · by_cases hnil : es = []
    · simp [hEs, entriesOf, hnil]
    · simp only [Bool.or_eq_true]
      right
      refine ascending_iff.2 ⟨by simpa [hEs, entriesOf] using hnil, hord, fun a ha => ?_⟩
      have := (lt_of_mem_entriesOf ha).1
      have : es.length ≠ 0 := fun h0 => hnil (List.length_eq_zero_iff.1 h0)
      simp only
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

/-- Ranked bags give rows that pass the row and edge checks. -/
private theorem rows_ok (hw : WellFormed (n, E, k)) {d : Fin n → ℕ} {B : Fin n → Finset (Fin n)}
    (hB : ∀ u, (B u).card ≤ k) (he : ∀ u v, (Graph (n, E, k)).Adj u v → v ∈ B u ∨ u ∈ B v)
    (hp : ∀ u, B u = ∅ ∨ ∃ p, d p < d u ∧ B u ⊆ insert p (B p)) :
    ((rowsOf n E d B).isEmpty || ascending Prod.fst (rowsOf n E d B) (n, 0, [])) = true ∧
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
  · by_cases hnil : R = []
    · simp [hnil]
    · simp only [Bool.or_eq_true]
      right
      refine ascending_iff.2 ⟨hnil, ?_, fun a ha => ?_⟩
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

/-- **Completeness.** A well-formed instance whose graph has treewidth at most `k` has a passing
certificate, with the bounds that make it short. -/
private theorem check_complete (hw : PerfectEliminationBipartiteWellFormed (n, E, k))
    (htw : TreewidthFeasible (n, E, k)) :
    ∃ c : Cert, check (n, E, k) c = true ∧
      (c.1.length = E.length ∧ ∀ q ∈ c.1, q.1 < 2 * E.length ∧ q.2 < 2 * E.length) ∧
      (c.2.1.length ≤ E.length ∧ ∀ s ∈ c.2.1, s.1 < n ∧ s.2.1 < n ∧ s.2.2 < n) ∧
      c.2.2.length ≤ 2 * E.length ∧ ∀ r ∈ c.2.2, r.1 < n ∧ r.2.1 ≤ n ∧
        r.2.2.length ≤ 2 * E.length ∧ ∀ a ∈ r.2.2, a < n := by
  classical
  obtain ⟨hwf, hbip, es, hes⟩ := hw
  obtain ⟨C, hC, hClen, hCcol⟩ := GraphColoring.Verification.complete (n := n) (K := 2) hwf hbip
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

/-! ### The check on encodings -/

open BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open BanksWinner (natEqRaw arcRaw)
open ClosureCertificatesRaw (natMemRaw natMemRaw_eq polyNatMemRaw)
open MaximumLeafSpanningTree (keyLtRaw decode_shift)

/-- The encoding `w` without its first `j` frames. -/
private def dropFrames (j : ℕ) (w : List Bool) : List Bool := Nat.iterate afterFrame j w

@[simp] private theorem dropFrames_zero (w : List Bool) : dropFrames 0 w = w := rfl

@[simp] private theorem dropFrames_delimit (j : ℕ) (p r : List Bool) :
    dropFrames (j + 1) (delimit p ++ r) = dropFrames j r :=
  congrArg (dropFrames j) (afterFrame_delimit p r)

/-- The three fields of an encoded triple. -/
private theorem triple_fields {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β]
    [BitstringEncoding γ] {w : List Bool} {a : α} {b : β} {c : γ}
    (h : bitDecode (α := α × β × γ) w = some (a, b, c)) :
    bitDecode (α := α) (firstFrame w) = some a ∧
      bitDecode (α := β) (firstFrame (dropFrames 1 w)) = some b ∧
      bitDecode (α := γ) (dropFrames 2 w) = some c := by
  obtain ⟨h₀, h⟩ := decode_pair_fields h
  obtain ⟨h₁, h₂⟩ := decode_pair_fields h
  exact ⟨h₀, h₁, h₂⟩

/-- `joins` on a raw edge list and raw numbers. -/
private def joinsR (E u v : List Bool) : Bool :=
  !natEqRaw u v && (arcRaw E u v || arcRaw E v u)

private theorem joinsR_eq {Ew : List Bool} (hE : bitDecode Ew = some E) (u v : List Bool) :
    joinsR Ew u v = joins E (decodeNat u) (decodeNat v) := by
  rw [joinsR, joins, BanksWinner.arcRaw_eq hE, BanksWinner.arcRaw_eq hE, natEqRaw]
  by_cases h : decodeNat u = decodeNat v
  · simp [h]
  · simp [h, Ne.symm h]

/-- `earlier` on raw entries, read on `delimit t ++ x`. -/
private def earlierR (Es t x : List Bool) : Bool :=
  anyF (fun c s => decide (decodeNat (firstFrame s) < decodeNat (firstFrame c)) &&
      (natEqRaw (dropFrames 1 c) (firstFrame (dropFrames 1 s)) ||
        natEqRaw (dropFrames 1 c) (dropFrames 2 s)))
    (delimit t ++ x) Es

private theorem earlierR_eq {Esw : List Bool} {Es : List Entry} (hEs : bitDecode Esw = some Es)
    (t x : List Bool) : earlierR Esw t x = earlier Es (decodeNat t) (decodeNat x) := by
  rw [earlierR, earlier, anyF_decode (Q := fun s => decide (s.1 < decodeNat t) &&
    (decide (s.2.1 = decodeNat x) || decide (s.2.2 = decodeNat x))) hEs]
  intro w s hs
  obtain ⟨h₀, h₁, h₂⟩ := triple_fields hs
  simp only [natEqRaw, firstFrame_delimit, dropFrames_delimit, dropFrames_zero,
    Option.some.inj h₀, Option.some.inj h₁, Option.some.inj h₂]

/-- `covered` on raw entries and a raw number. -/
private def coveredR (Es x : List Bool) : Bool :=
  anyF (fun c s => natEqRaw c (firstFrame (dropFrames 1 s)) || natEqRaw c (dropFrames 2 s)) x Es

private theorem coveredR_eq {Esw : List Bool} {Es : List Entry} (hEs : bitDecode Esw = some Es)
    (x : List Bool) : coveredR Esw x = covered Es (decodeNat x) := by
  rw [coveredR, covered, anyF_decode (Q := fun s =>
    decide (s.2.1 = decodeNat x) || decide (s.2.2 = decodeNat x)) hEs]
  intro w s hs
  obtain ⟨-, h₁, h₂⟩ := triple_fields hs
  simp only [natEqRaw, Option.some.inj h₁, Option.some.inj h₂]

/-- `pairOk` read on `delimit x ++ (delimit s ++ (delimit E ++ (delimit Es ++ R)))` and a raw
row: the vertex `x` of an earlier row, the entry `s`, the edges, the entries and the rows. -/
private def pairR (c r : List Bool) : Bool :=
  !joinsR (firstFrame (dropFrames 2 c)) (firstFrame (dropFrames 1 (firstFrame (dropFrames 1 c))))
      (firstFrame c) ||
    !joinsR (firstFrame (dropFrames 2 c)) (dropFrames 2 (firstFrame (dropFrames 1 c)))
      (firstFrame r) ||
    earlierR (firstFrame (dropFrames 3 c)) (firstFrame (firstFrame (dropFrames 1 c)))
      (firstFrame c) ||
    earlierR (firstFrame (dropFrames 3 c)) (firstFrame (firstFrame (dropFrames 1 c)))
      (firstFrame r) ||
    joinsR (firstFrame (dropFrames 2 c)) (firstFrame c) (firstFrame r)

/-- `entryOk` read on `delimit E ++ (delimit Es ++ R)` and a raw entry. -/
private def entryR (c s : List Bool) : Bool :=
  joinsR (firstFrame c) (firstFrame (dropFrames 1 s)) (dropFrames 2 s) &&
    !earlierR (firstFrame (dropFrames 1 c)) (firstFrame s) (firstFrame (dropFrames 1 s)) &&
    !earlierR (firstFrame (dropFrames 1 c)) (firstFrame s) (dropFrames 2 s) &&
    allF (fun c r => allF pairR (delimit (firstFrame r) ++ c) (dropFrames 3 c)) (delimit s ++ c)
      (dropFrames 2 c)

private theorem entryR_eq {Ew Esw Rw sw : List Bool} {Es : List Entry} {R : List Row} {s : Entry}
    (hE : bitDecode Ew = some E) (hEs : bitDecode Esw = some Es) (hR : bitDecode Rw = some R)
    (hs : bitDecode sw = some s) :
    entryR (delimit Ew ++ (delimit Esw ++ Rw)) sw = entryOk E Es R s := by
  obtain ⟨s₀, s₁, s₂⟩ := triple_fields hs
  have hrow : ∀ (rw : List Bool) (r : Row), bitDecode rw = some r →
      decodeNat (firstFrame rw) = r.1 :=
    fun rw r h => Option.some.inj (decode_pair_fields h).1
  have inner (rw : List Bool) (r : Row) (h : bitDecode rw = some r) :
      allF pairR (delimit (firstFrame rw) ++ (delimit sw ++ (delimit Ew ++ (delimit Esw ++ Rw))))
        (dropFrames 3 (delimit sw ++ (delimit Ew ++ (delimit Esw ++ Rw)))) =
        R.all fun r' => pairOk E Es s r.1 r'.1 := by
    simp only [dropFrames_delimit, dropFrames_zero]
    refine allF_decode hR fun rw' r' h' => ?_
    simp only [pairR, pairOk, firstFrame_delimit, dropFrames_delimit, dropFrames_zero,
      joinsR_eq hE, earlierR_eq hEs, Option.some.inj s₀, Option.some.inj s₁,
      Option.some.inj s₂, hrow _ _ h, hrow _ _ h']
  simp only [entryR, entryOk, firstFrame_delimit, dropFrames_delimit, dropFrames_zero,
    joinsR_eq hE, earlierR_eq hEs, Option.some.inj s₀, Option.some.inj s₁, Option.some.inj s₂,
    allF_decode (P := fun c r => allF pairR (delimit (firstFrame r) ++ c) (dropFrames 3 c))
      (c := delimit sw ++ (delimit Ew ++ (delimit Esw ++ Rw)))
      (Q := fun r => R.all fun r' => pairOk E Es s r.1 r'.1) hR inner]

/-- `hasRow` on raw rows and a raw number. -/
private def hasRowR (R x : List Bool) : Bool := anyF (fun c r => natEqRaw c (firstFrame r)) x R

/-- `inBag` on raw rows, read on `delimit u ++ v`. -/
private def inBagR (R u v : List Bool) : Bool :=
  anyF (fun c r => natEqRaw (firstFrame c) (firstFrame r) &&
    natMemRaw (dropFrames 2 r) (dropFrames 1 c)) (delimit u ++ v) R

/-- `edgeOk` read on `delimit Es ++ R` and a raw edge. -/
private def edgeR (c e : List Bool) : Bool :=
  (coveredR (firstFrame c) (firstFrame e) || coveredR (firstFrame c) (dropFrames 1 e)) &&
    hasRowR (dropFrames 1 c) (firstFrame e) && hasRowR (dropFrames 1 c) (dropFrames 1 e) &&
    (inBagR (dropFrames 1 c) (firstFrame e) (dropFrames 1 e) ||
      inBagR (dropFrames 1 c) (dropFrames 1 e) (firstFrame e))

private theorem edgeR_eq {Esw Rw ew : List Bool} {Es : List Entry} {R : List Row}
    {e : ℕ × ℕ} (hEs : bitDecode Esw = some Es) (hR : bitDecode Rw = some R)
    (he : bitDecode ew = some e) : edgeR (delimit Esw ++ Rw) ew = edgeOk Es R e := by
  obtain ⟨e₁, e₂⟩ := decode_pair_fields he
  have hu : decodeNat (firstFrame ew) = e.1 := Option.some.inj e₁
  have hv : decodeNat (dropFrames 1 ew) = e.2 := Option.some.inj e₂
  have hhas (x : List Bool) : hasRowR Rw x = hasRow R (decodeNat x) := by
    rw [hasRowR, hasRow, anyF_decode (Q := fun r => decide (r.1 = decodeNat x)) hR]
    intro w r hr
    simp only [natEqRaw, Option.some.inj (decode_pair_fields hr).1]
  have hbag (u v : List Bool) : inBagR Rw u v = inBag R (decodeNat u) (decodeNat v) := by
    rw [inBagR, inBag, anyF_decode (Q := fun r =>
      decide (r.1 = decodeNat u) && r.2.2.contains (decodeNat v)) hR]
    intro w r hr
    obtain ⟨r₀, -, r₂⟩ := triple_fields hr
    simp only [natEqRaw, firstFrame_delimit, dropFrames_delimit, dropFrames_zero,
      natMemRaw_eq r₂, Option.some.inj r₀]
  simp only [edgeR, edgeOk, firstFrame_delimit, dropFrames_delimit, dropFrames_zero,
    coveredR_eq hEs, hhas, hbag, hu, hv]

/-- `parentOk` on two raw rows. -/
private def parentR (r p : List Bool) : Bool :=
  decide (decodeNat (firstFrame (dropFrames 1 p)) < decodeNat (firstFrame (dropFrames 1 r))) &&
    allF (fun p a => natMemRaw (delimit (firstFrame p) ++ dropFrames 2 p) a) p (dropFrames 2 r)

/-- `rowOk` read on `delimit k ++ R` and a raw row. -/
private def rowR (c r : List Bool) : Bool :=
  !frameLt (firstFrame c) (dropFrames 2 r) &&
    ((dropFrames 2 r).isEmpty || anyF parentR r (dropFrames 1 c))

private theorem isEmpty_of_decode {α : Type} [BitstringEncoding α] {w : List Bool} {l : List α}
    (h : bitDecode (α := List α) w = some l) : w.isEmpty = l.isEmpty := by
  obtain ⟨bs, rfl, hf⟩ := ResourceConstrainedScheduling.blocks_of_decode h
  cases hf with
  | nil => rfl
  | @cons b a bs l hb _ =>
    have hne : delimit b ++ (bs.map delimit).flatten ≠ [] := by
      intro h0
      have := congrArg List.length h0
      simp [length_delimit] at this
    rw [List.map_cons, List.flatten_cons, List.isEmpty_cons, Bool.eq_false_iff]
    exact fun h' => hne (List.isEmpty_iff.1 h')

private theorem rowR_eq {kw Rw rw : List Bool} {R : List Row} {r : Row}
    (hR : bitDecode Rw = some R) (hr : bitDecode rw = some r) :
    rowR (delimit kw ++ Rw) rw = rowOk (decodeNat kw) R r := by
  obtain ⟨-, r₁, r₂⟩ := triple_fields hr
  have hpar : ∀ (pw : List Bool) (p : Row), bitDecode pw = some p →
      parentR rw pw = parentOk r p := by
    intro pw p hp
    obtain ⟨p₀, p₁, p₂⟩ := triple_fields hp
    have hcons : bitDecode (α := List ℕ) (delimit (firstFrame pw) ++ dropFrames 2 pw) =
        some (p.1 :: p.2.2) := by
      rw [decode_list_delimit, p₀, p₂]
      rfl
    rw [parentR, parentOk, Option.some.inj p₁, Option.some.inj r₁,
      allF_decode (Q := fun a => (p.1 :: p.2.2).contains a) r₂]
    intro aw a ha
    rw [natMemRaw_eq hcons, (Option.some.inj ha : decodeNat aw = a)]
  simp only [rowR, rowOk, firstFrame_delimit, dropFrames_delimit, dropFrames_zero,
    frameLt_decode r₂, isEmpty_of_decode r₂, anyF_decode (Q := parentOk r) hR hpar]

/-- Keys of a raw list increase strictly up to the key of the raw sentinel `S`, or the list is
empty. -/
private def ascR (X S : List Bool) : Bool :=
  X.isEmpty || all2 keyLtRaw [] X (afterFrame X ++ delimit S)

private theorem ascR_eq {α : Type} [BitstringEncoding α] {X S : List Bool} {l : List (ℕ × α)}
    {s : ℕ × α}
    (hX : bitDecode (α := List (ℕ × α)) X = some l) (hS : bitDecode (α := ℕ × α) S = some s) :
    ascR X S = (l.isEmpty || ascending Prod.fst l s) := by
  rw [ascR, isEmpty_of_decode hX, ascending,
    all2_decode (P := keyLtRaw) (c := []) (Q := fun a b : ℕ × α => decide (a.1 < b.1)) hX
      (decode_shift hX hS) fun ρ σ a b hρ hσ => by
        simp only [keyLtRaw, Option.some.inj (decode_pair_fields hρ).1,
          Option.some.inj (decode_pair_fields hσ).1]]

/-- The check on a raw instance `x` and a raw certificate `w`. -/
private def checkR (x w : List Bool) : Bool :=
  GraphColoring.Verification.gcCheck
      (delimit (firstFrame x) ++ (delimit (firstFrame (dropFrames 1 x)) ++ encodeNat 2))
      (firstFrame w) &&
    ascR (firstFrame (dropFrames 1 w)) (delimit (firstFrame x) ++ delimit []) &&
    ascR (dropFrames 2 w) (delimit (firstFrame x) ++ delimit []) &&
    allF entryR (delimit (firstFrame (dropFrames 1 x)) ++
      (delimit (firstFrame (dropFrames 1 w)) ++ dropFrames 2 w)) (firstFrame (dropFrames 1 w)) &&
    allF edgeR (delimit (firstFrame (dropFrames 1 w)) ++ dropFrames 2 w)
      (firstFrame (dropFrames 1 x)) &&
    allF rowR (delimit (dropFrames 2 x) ++ dropFrames 2 w) (dropFrames 2 w)

private theorem checkR_eq {x w : List Bool} {i : TreewidthInstance} {c : Cert}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) : checkR x w = check i c := by
  obtain ⟨n, E, k⟩ := i
  obtain ⟨C, Es, R⟩ := c
  obtain ⟨hn, hE, hk⟩ := triple_fields hx
  obtain ⟨hC, hEs, hR⟩ := triple_fields hw
  have hn' : decodeNat (firstFrame x) = n := Option.some.inj hn
  have hk' : decodeNat (dropFrames 2 x) = k := Option.some.inj hk
  have hgc : bitDecode (α := GraphColoring.GraphColoringInstance)
      (delimit (firstFrame x) ++ (delimit (firstFrame (dropFrames 1 x)) ++ encodeNat 2)) =
        some (n, E, 2) := by
    rw [GraphColoring.Verification.Top.decode_delimit_append, hn, Option.bind_some,
      GraphColoring.Verification.Top.decode_delimit_append, hE, Option.bind_some]
    simp [GraphColoring.Verification.Top.decode_nat, Computability.decode_encodeNat]
  have hSE : bitDecode (α := Entry) (delimit (firstFrame x) ++ delimit []) = some (n, 0, 0) := by
    rw [GraphColoring.Verification.Top.decode_delimit_append, hn, Option.bind_some,
      ← List.append_nil (delimit []), GraphColoring.Verification.Top.decode_delimit_append]
    rfl
  have hSR : bitDecode (α := Row) (delimit (firstFrame x) ++ delimit []) = some (n, 0, []) := by
    rw [GraphColoring.Verification.Top.decode_delimit_append, hn, Option.bind_some,
      ← List.append_nil (delimit []), GraphColoring.Verification.Top.decode_delimit_append]
    rfl
  rw [checkR, check, GraphColoring.Verification.gcCheck, hgc, hC, ascR_eq hEs hSE, ascR_eq hR hSR,
    allF_decode (Q := entryOk E Es R) hEs fun sw s hs => entryR_eq hE hEs hR hs,
    allF_decode (Q := edgeOk Es R) hE fun ew e he => edgeR_eq hEs hR he,
    allF_decode (Q := rowOk k R) hR fun rw r hr => by rw [rowR_eq hR hr, hk']]

/-- The verifier: the check on encodings, for an instance and a certificate that decode. -/
private def verify (q : List Bool × List Bool) : Bool :=
  checkR q.1 q.2 && (bitDecode (α := TreewidthInstance × Cert) (delimit q.1 ++ q.2)).isSome

/-! ### Running time -/

open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

section Poly

variable {a b c : List Bool → List Bool}

private theorem polyDropFrames : ∀ (j : ℕ) {a : List Bool → List Bool}, IsPolyTime a →
    IsPolyTime fun s => dropFrames j (a s)
  | 0, _, ha => ha
  | j + 1, _, ha => polyDropFrames j (ha.comp polyAfterFrame)

private theorem polyField (j : ℕ) (ha : IsPolyTime a) :
    IsPolyTime fun s => firstFrame (dropFrames j (a s)) :=
  (polyDropFrames j ha).comp polyFirstFrame

private theorem polyJoinsR (ha : IsPolyTime a) (hb : IsPolyTime b) (hc : IsPolyTime c) :
    IsPolyTime fun s => joinsR (a s) (b s) (c s) :=
  combine Bool.and (polyNotB (polyNatEq hc hb))
    (combine Bool.or (BanksWinner.polyArcRaw ha hb hc) (BanksWinner.polyArcRaw ha hc hb))

private theorem polyEarlierR (ha : IsPolyTime a) (hb : IsPolyTime b) (hc : IsPolyTime c) :
    IsPolyTime fun s => earlierR (a s) (b s) (c s) := by
  have hq : IsPolyTime fun s => (decide (decodeNat (firstFrame (afterFrame s)) <
      decodeNat (firstFrame (firstFrame s))) &&
      (natEqRaw (dropFrames 1 (firstFrame s)) (firstFrame (dropFrames 1 (afterFrame s))) ||
        natEqRaw (dropFrames 1 (firstFrame s)) (dropFrames 2 (afterFrame s)))) := by
    have hS := polyAfterFrame
    have hC := polyFirstFrame
    exact combine Bool.and (polyNatLt (hS.comp polyFirstFrame) (hC.comp polyFirstFrame))
      (combine Bool.or (polyNatEq (polyField 1 hS) (polyDropFrames 1 hC))
        (polyNatEq (polyDropFrames 2 hS) (polyDropFrames 1 hC)))
  exact polyAnyF hq (polyPack hb hc) ha

private theorem polyPairR : IsPolyTime fun s => pairR (firstFrame s) (afterFrame s) := by
  have hC := polyFirstFrame
  have hR := polyAfterFrame
  have x := hC.comp polyFirstFrame
  have sE := polyField 1 hC
  have E := polyField 2 hC
  have Es := polyField 3 hC
  have y := hR.comp polyFirstFrame
  exact combine Bool.or (combine Bool.or (combine Bool.or (combine Bool.or
    (polyNotB (polyJoinsR E (polyField 1 sE) x)) (polyNotB (polyJoinsR E (polyDropFrames 2 sE) y)))
      (polyEarlierR Es (sE.comp polyFirstFrame) x)) (polyEarlierR Es (sE.comp polyFirstFrame) y))
    (polyJoinsR E x y)

private theorem polyEntryR : IsPolyTime fun s => entryR (firstFrame s) (afterFrame s) := by
  have hC := polyFirstFrame
  have hS := polyAfterFrame
  have inner : IsPolyTime fun s =>
      allF pairR (delimit (firstFrame (afterFrame s)) ++ firstFrame s)
        (dropFrames 3 (firstFrame s)) :=
    polyAllF polyPairR (polyPack (hS.comp polyFirstFrame) hC) (polyDropFrames 3 hC)
  exact combine Bool.and (combine Bool.and (combine Bool.and
    (polyJoinsR (hC.comp polyFirstFrame) (polyField 1 hS) (polyDropFrames 2 hS))
    (polyNotB (polyEarlierR (polyField 1 hC) (hS.comp polyFirstFrame) (polyField 1 hS))))
    (polyNotB (polyEarlierR (polyField 1 hC) (hS.comp polyFirstFrame) (polyDropFrames 2 hS))))
    (polyAllF inner (polyPack hS hC) (polyDropFrames 2 hC))

private theorem polyInBagR (ha : IsPolyTime a) (hb : IsPolyTime b) (hc : IsPolyTime c) :
    IsPolyTime fun s => inBagR (a s) (b s) (c s) := by
  have row := polyAfterFrame
  have ctx := polyFirstFrame
  have hit := combine Bool.and (polyNatEq (row.comp polyFirstFrame) (ctx.comp polyFirstFrame))
    (polyNatMemRaw (polyDropFrames 2 row) (polyDropFrames 1 ctx))
  exact polyAnyF hit (polyPack hb hc) ha

private theorem polyEdgeR : IsPolyTime fun s => edgeR (firstFrame s) (afterFrame s) := by
  have hC := polyFirstFrame
  have hE := polyAfterFrame
  have Es := hC.comp polyFirstFrame
  have R := polyDropFrames 1 hC
  have u := hE.comp polyFirstFrame
  have v := polyDropFrames 1 hE
  have cov : ∀ {x : List Bool → List Bool}, IsPolyTime x →
      IsPolyTime fun s => coveredR (firstFrame (firstFrame s)) (x s) := fun hx =>
    polyAnyF (combine Bool.or (polyNatEq (polyField 1 polyAfterFrame) polyFirstFrame)
      (polyNatEq (polyDropFrames 2 polyAfterFrame) polyFirstFrame)) hx Es
  have has : ∀ {x : List Bool → List Bool}, IsPolyTime x →
      IsPolyTime fun s => hasRowR (dropFrames 1 (firstFrame s)) (x s) := fun hx =>
    polyAnyF (polyNatEq (polyAfterFrame.comp polyFirstFrame) polyFirstFrame) hx R
  exact combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.or (cov u) (cov v)) (has u)) (has v))
    (combine Bool.or (polyInBagR R u v) (polyInBagR R v u))

private theorem polyParentR : IsPolyTime fun s => parentR (firstFrame s) (afterFrame s) := by
  have hR := polyFirstFrame
  have hP := polyAfterFrame
  have mem : IsPolyTime fun s => natMemRaw (delimit (firstFrame (firstFrame s)) ++
      dropFrames 2 (firstFrame s)) (afterFrame s) :=
    polyNatMemRaw (polyPack (hR.comp polyFirstFrame) (polyDropFrames 2 hR)) hP
  exact combine Bool.and (polyNatLt (polyField 1 hP) (polyField 1 hR))
    (polyAllF mem hP (polyDropFrames 2 hR))

private theorem polyRowR : IsPolyTime fun s => rowR (firstFrame s) (afterFrame s) := by
  have hC := polyFirstFrame
  have hR := polyAfterFrame
  exact combine Bool.and (polyNotB (polyFrameLt (hC.comp polyFirstFrame) (polyDropFrames 2 hR)))
    (combine Bool.or ((polyDropFrames 2 hR).comp polyIsEmpty)
      (polyAnyF polyParentR hR (polyDropFrames 1 hC)))

private theorem polyAscR (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => ascR (a s) (b s) := by
  have hkey : IsPolyTime fun s =>
      keyLtRaw (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    polyNatLt ((polyAfterFrame.comp polyFirstFrame).comp polyFirstFrame)
      ((polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame)
  exact combine Bool.or (ha.comp polyIsEmpty) (polyAll2 hkey (polyConst [])
    ha (StreamScan.polyAppend (ha.comp polyAfterFrame) (hb.comp StreamScan.polyDelimit)))

private theorem polyCheckR (hx : IsPolyTime a) (hw : IsPolyTime b) :
    IsPolyTime fun s => checkR (a s) (b s) := by
  have n := hx.comp polyFirstFrame
  have E := polyField 1 hx
  have k := polyDropFrames 2 hx
  have C := hw.comp polyFirstFrame
  have Es := polyField 1 hw
  have R := polyDropFrames 2 hw
  have S := polyPack n (polyConst (delimit []))
  have hgc := (StreamScan.polyPair (polyPack n (polyPack E (polyConst (encodeNat 2)))) C).comp
    GraphColoring.Verification.isPolyTime_gcCheck
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    hgc (polyAscR Es S)) (polyAscR R S))
      (polyAllF polyEntryR (polyPack E (polyPack Es R)) Es))
      (polyAllF polyEdgeR (polyPack Es R) E))
    (polyAllF polyRowR (polyPack k R) R)

private theorem polyVerify : IsPolyTime verify := by
  have n := polyDecodable_nat
  have e := polyDecodable_list (polyDecodable_prod n n)
  have both : PolyDecodable (TreewidthInstance × Cert) :=
    polyDecodable_prod (polyDecodable_prod n (polyDecodable_prod e n))
      (polyDecodable_prod e (polyDecodable_prod
        (polyDecodable_list (polyDecodable_prod n (polyDecodable_prod n n)))
        (polyDecodable_list (polyDecodable_prod n (polyDecodable_prod n (polyDecodable_list n))))))
  have bits : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  refine polyFromRaw
    (combine Bool.and (polyCheckR (polyFirstFrame.comp bits) (polyAfterFrame.comp bits))
      (both _ (polyPack (polyFirstFrame.comp bits) (polyAfterFrame.comp bits)))) fun ⟨p, q⟩ => ?_
  rw [show bitEncode (p, q) = delimit (bitEncode p) ++ bitEncode q from rfl]
  simp [StreamScan.unframeBits_encode, verify]

end Poly

/-! ### The size of the certificate -/

/-- An encoded triple: its first two fields delimited, then the third. -/
private theorem length_encode_triple {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β]
    [BitstringEncoding γ] (a : α) (b : β) (c : γ) :
    (bitEncode (a, b, c)).length =
      2 * (bitEncode a).length + 2 * (bitEncode b).length + 2 + (bitEncode c).length := by
  change (delimit (bitEncode a) ++ (delimit (bitEncode b) ++ bitEncode c)).length = _
  simp only [List.length_append, length_delimit]
  omega

private theorem length_field_le (j : ℕ) (w : List Bool) :
    (firstFrame (dropFrames j w)).length ≤ w.length := by
  have hd : ∀ i (v : List Bool), (dropFrames i v).length ≤ v.length := by
    intro i
    induction i with
    | zero => exact fun v => le_rfl
    | succ i ih => exact fun v => (ih (afterFrame v)).trans (length_afterFrame_le v)
  have := length_frames (dropFrames j w)
  have := hd j w
  omega

/-- A well-formed instance with a decomposition of width at most `k` has a passing certificate of
at most `200 (|x| + 1)³` bits. -/
private theorem exists_short_cert {x : List Bool}
    (hx : bitDecode (α := TreewidthInstance) x = some (n, E, k))
    (hw : PerfectEliminationBipartiteWellFormed (n, E, k)) (htw : TreewidthFeasible (n, E, k)) :
    ∃ c : Cert, check (n, E, k) c = true ∧ (bitEncode c).length ≤ 200 * (x.length + 1) ^ 3 := by
  obtain ⟨⟨C, Es, R⟩, hc, ⟨hClen, hCcol⟩, ⟨hEslen, hEsb⟩, hRlen, hRb⟩ := check_complete hw htw
  refine ⟨(C, Es, R), hc, ?_⟩
  simp only at hClen hCcol hEslen hEsb hRlen hRb
  obtain ⟨hn, hE, -⟩ := triple_fields hx
  have hEL : E.length ≤ x.length := (decoded_list_length_le hE).trans (length_field_le 1 x)
  have hnL : n.size ≤ x.length + 1 := by
    rw [← (Option.some.inj hn : decodeNat _ = n)]
    exact (MinimumEquivalentDigraph.size_decodeNat_le _).trans
      (by have := length_field_le 0 x; simp only [dropFrames_zero] at this; omega)
  generalize x.length = L at hEL hnL ⊢
  obtain ⟨D, hD⟩ : ∃ D, D = 2 * L + 2 := ⟨_, rfl⟩
  have size_le : ∀ {v m : ℕ}, v ≤ m → v.size ≤ m := fun h =>
    Nat.size_le.2 (h.trans_lt Nat.lt_two_pow_self)
  have hlt : ∀ v, v < n → v.size ≤ D := fun v hv => (Nat.size_le_size hv.le).trans (by omega)
  have hle : ∀ v, v ≤ n → v.size ≤ D := fun v hv => (Nat.size_le_size hv).trans (by omega)
  have hC : (bitEncode C).length ≤ C.length * (6 * D + 3) :=
    ResourceConstrainedScheduling.length_encode_loads_le C D fun q hq =>
      ⟨size_le (by have := (hCcol q hq).1; omega), size_le (by have := (hCcol q hq).2; omega)⟩
  have hEs : (bitEncode Es).length ≤ Es.length * (2 * (5 * D + 2) + 1) :=
    MinimumEquivalentDigraph.length_encode_list_le Es _ fun s hs => by
      obtain ⟨t, a, b⟩ := s
      obtain ⟨h₀, h₁, h₂⟩ := hEsb _ hs
      rw [length_encode_triple]
      simp only [BinaryNatEncoding.length_bitEncode]
      have := hlt t h₀
      have := hlt a h₁
      have := hlt b h₂
      omega
  have hR : (bitEncode R).length ≤ R.length * (2 * (4 * D + 2 + 2 * L * (2 * D + 1)) + 1) :=
    MinimumEquivalentDigraph.length_encode_list_le R _ fun r hr => by
      obtain ⟨u, d, B⟩ := r
      obtain ⟨h₀, h₁, h₂, h₃⟩ := hRb _ hr
      rw [length_encode_triple]
      simp only [BinaryNatEncoding.length_bitEncode]
      have hB := Cslib.Complexity.PolynomialEncoding.list_nat_encode_length_le B D
        fun a ha => hlt a (h₃ a ha)
      have hBL : B.length * (2 * D + 1) ≤ 2 * L * (2 * D + 1) :=
        Nat.mul_le_mul_right _ (by simp only at h₂; omega)
      have := hlt u h₀
      have := hle d h₁
      omega
  rw [length_encode_triple]
  have hC' : C.length * (6 * D + 3) ≤ L * (6 * D + 3) := Nat.mul_le_mul_right _ (by omega)
  have hEs' : Es.length * (2 * (5 * D + 2) + 1) ≤ L * (2 * (5 * D + 2) + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  have hR' : R.length * (2 * (4 * D + 2 + 2 * L * (2 * D + 1)) + 1) ≤
      2 * L * (2 * (4 * D + 2 + 2 * L * (2 * D + 1)) + 1) := Nat.mul_le_mul_right _ (by omega)
  have hpoly : 2 * (L * (6 * D + 3)) + 2 * (L * (2 * (5 * D + 2) + 1)) + 2 +
      2 * L * (2 * (4 * D + 2 + 2 * L * (2 * D + 1)) + 1) ≤ 200 * (L + 1) ^ 3 := by
    subst hD
    ring_nf
    nlinarith [sq_nonneg L]
  omega

/-- **TREEWIDTH OF PERFECT ELIMINATION BIPARTITE GRAPHS belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem treewidthPerfectEliminationBipartite_mem_NP :
    treewidthPerfectEliminationBipartiteDec ∈ Cslib.Complexity.NP := by
  classical
  have hboth (p r : List Bool) :
      (bitDecode (α := TreewidthInstance × Cert) (delimit p ++ r)).isSome =
        ((bitDecode (α := TreewidthInstance) p).isSome && (bitDecode (α := Cert) r).isSome) := by
    rw [GraphColoring.Verification.Top.decode_delimit_append]
    cases bitDecode (α := TreewidthInstance) p <;> cases bitDecode (α := Cert) r <;> rfl
  open Polynomial in
    refine ⟨C 200 * (X + 1) ^ 3, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := TreewidthInstance) x with
  | none => simp [treewidthPerfectEliminationBipartiteDec, hx, verify, hboth]
  | some i =>
    obtain ⟨n, E, k⟩ := i
    simp only [treewidthPerfectEliminationBipartiteDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, hc, hsize⟩ := exists_short_cert hx hw hf
      refine ⟨bitEncode c, by simpa using hsize, ?_⟩
      simp [verify, hboth, hx, checkR_eq hx (bitDecode_bitEncode c), hc]
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Cert) w with
      | none => simp [verify, hboth, hw] at hv
      | some c =>
        have hc : check (n, E, k) c = true := by
          simpa [verify, hboth, hx, hw, checkR_eq hx hw] using hv
        exact check_sound hc

end MetaMathlibExt.Complexity.NPComplete.TreewidthPerfectEliminationBipartite
