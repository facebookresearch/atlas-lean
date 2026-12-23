/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TreewidthCoBipartiteDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
import CSLibExt.Complexity.NPComplete.TreewidthRankedBags
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# TREEWIDTH OF CO-BIPARTITE GRAPHS belongs to NP

Proves `treewidthCoBipartite_mem_NP`. Membership is derived here.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TreewidthCoBipartite

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyConst polyFromRaw)
open Computability (decodeNat encodeNat)
open MetaMathlibExt.Complexity.NPComplete.Treewidth
open MetaMathlibExt.Complexity.NPComplete.MaximumLeafSpanningTree (ascending ascending_iff)
open MetaMathlibExt.Complexity.NPComplete.GraphColoring.Verification.Top (decode_nat)

/-! ### The check on decoded data -/

-- A certificate is a GRAPH COLORING certificate for the edge list with as many colors as vertices,
-- and one row `(v, r, s, B)` per vertex `v`, listed in increasing order of `v`: a rank `r`, a
-- side `s` and a list `B` of vertices.
private abbrev Row := ℕ × ℕ × ℕ × List ℕ

private def dflt : Row := (0, 0, 0, [])

-- The list `B` of the row at position `v`; empty past the end.
private def bag (R : List Row) (v : ℕ) : List ℕ := (R.getD v dflt).2.2.2

private def adj (es : List (ℕ × ℕ)) (u v : ℕ) : Prop := (u, v) ∈ es ∨ (v, u) ∈ es

private def Good (n : ℕ) (es : List (ℕ × ℕ)) (k : ℕ) (cs : List (ℕ × ℕ)) (R : List Row) :
    Prop :=
  GraphColoring.Verification.ok n n es cs = true ∧ R.length = n ∧
    (R = [] ∨ ascending (·.1) R (n, 0, 0, []) = true) ∧
    (∀ r ∈ R, r.2.2.1 < 2 ∧ r.2.2.2.length ≤ k ∧ (r.2.2.2 = [] ∨
      ∃ p ∈ R, p.2.1 < r.2.1 ∧ ∀ w ∈ r.2.2.2, w = p.1 ∨ w ∈ p.2.2.2)) ∧
    (∀ e ∈ es, e.2 ∈ bag R e.1 ∨ e.1 ∈ bag R e.2) ∧
    ∀ r ∈ R, ∀ s ∈ R, r.1 ≠ s.1 → r.2.2.1 = s.2.2.1 → adj es r.1 s.1

-- `m` strictly increasing numbers below `m` are `0, …, m - 1`.
private theorem eq_range {l : List ℕ} {m : ℕ} (hp : l.Pairwise (· < ·)) (hb : ∀ a ∈ l, a < m)
    (hl : l.length = m) : l = List.range m := by
  have hperm := (List.subperm_of_subset (hp.imp ne_of_lt) fun a ha =>
    List.mem_range.2 (hb a ha)).perm_of_length_le (by simp [hl])
  exact hperm.eq_of_pairwise (fun a b _ _ h₁ h₂ => absurd (h₁.trans h₂) (lt_irrefl a)) hp
    List.pairwise_lt_range

private theorem key_getElem {R : List Row} {n : ℕ} (hl : R.length = n)
    (ha : R = [] ∨ ascending (·.1) R (n, 0, 0, []) = true) {v : ℕ} (hv : v < R.length) :
    R[v].1 = v := by
  have hkeys : R.map (·.1) = List.range n := by
    rcases ha with hR | ha
    · subst hR
      simp only [List.length_nil] at hl
      simp [← hl]
    obtain ⟨-, hp, hb⟩ := ascending_iff.mp ha
    exact eq_range hp (by simpa using hb) (by simp [hl])
  have h := congrArg (·[v]?) hkeys
  simp only [List.getElem?_map, List.getElem?_eq_getElem hv, List.getElem?_range (hl ▸ hv),
    Option.map_some, Option.some.injEq] at h
  exact h

private theorem graph_adj {n K : ℕ} {es : List (ℕ × ℕ)} (u v : Fin n) :
    (Graph (n, es, K)).Adj u v ↔ u ≠ v ∧ adj es u v :=
  Iff.rfl

private theorem good_sound {n k : ℕ} {es cs : List (ℕ × ℕ)} {R : List Row}
    (h : Good n es k cs R) : CoBipartiteWellFormed (n, es, k) ∧ TreewidthFeasible (n, es, k) := by
  classical
  obtain ⟨hok, hlen, hasc, hrow, hedge, hcob⟩ := h
  have hwf : WellFormed (n, es, k) := (GraphColoring.Verification.sound hok).1
  have hR : ∀ v (hv : v < n), R.getD v dflt = R[v]'(hlen ▸ hv) := fun v hv =>
    List.getD_eq_getElem _ _ _
  have hkey : ∀ v (hv : v < n), (R[v]'(hlen ▸ hv)).1 = v := fun v hv =>
    key_getElem hlen hasc (hlen ▸ hv)
  have hmem : ∀ v (hv : v < n), R[v]'(hlen ▸ hv) ∈ R := fun v hv => List.getElem_mem _
  refine ⟨⟨hwf, ?_⟩, ?_⟩
  · -- Color each vertex by the side of its row.
    refine ⟨SimpleGraph.Coloring.mk (fun v => if (R[v.val]'(hlen ▸ v.2)).2.2.1 = 0 then 0 else 1)
      fun {u v} huv => ?_⟩
    rw [SimpleGraph.compl_adj, graph_adj] at huv
    intro hc
    have hu := (hrow _ (hmem u u.2)).1
    have hv := (hrow _ (hmem v v.2)).1
    have hs : (R[u.val]'(hlen ▸ u.2)).2.2.1 = (R[v.val]'(hlen ▸ v.2)).2.2.1 := by
      split_ifs at hc with h1 h2 h2 <;> omega
    have hne : (R[u.val]'(hlen ▸ u.2)).1 ≠ (R[v.val]'(hlen ▸ v.2)).1 := by
      rw [hkey u u.2, hkey v v.2]
      exact fun e => huv.1 (Fin.ext e)
    have := hcob _ (hmem u u.2) _ (hmem v v.2) hne hs
    rw [hkey u u.2, hkey v v.2] at this
    exact huv.2 ⟨huv.1, this⟩
  · let d : Fin n → ℕ := fun u => (R[u.val]'(hlen ▸ u.2)).2.1
    let B : Fin n → Finset (Fin n) := fun u =>
      Finset.univ.filter fun w => w.val ∈ (R[u.val]'(hlen ▸ u.2)).2.2.2
    have hB : ∀ u w, w ∈ B u ↔ w.val ∈ (R[u.val]'(hlen ▸ u.2)).2.2.2 := fun u w => by simp [B]
    refine treewidthAtMost_of_rankedBags d B (fun u => ?_) (fun u v huv => ?_) (fun u => ?_)
    · refine le_trans ?_ ((List.toFinset_card_le _).trans (hrow _ (hmem u u.2)).2.1)
      exact Finset.card_le_card_of_injOn Fin.val
        (fun w hw => List.mem_toFinset.2 ((hB u w).1 hw)) (fun _ _ _ _ h => Fin.ext h)
    · rw [graph_adj] at huv
      have hb : ∀ a b : Fin n, (a.val, b.val) ∈ es → b ∈ B a ∨ a ∈ B b := by
        intro a b hab
        have := hedge _ hab
        simp only [bag, hR a a.2, hR b b.2] at this
        rcases this with h | h
        · exact Or.inl ((hB a b).2 h)
        · exact Or.inr ((hB b a).2 h)
      rcases huv.2 with h | h
      · exact hb u v h
      · exact (hb v u h).symm
    · obtain ⟨-, -, h | ⟨p, hp, hlt, hsub⟩⟩ := hrow _ (hmem u u.2)
      · left
        ext w
        simp [hB, h]
      · right
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
        have hjn : j < n := hlen ▸ hj
        refine ⟨⟨j, hjn⟩, hlt, fun w hw => ?_⟩
        rcases hsub _ ((hB u w).1 hw) with h | h
        · rw [Finset.mem_insert]
          left
          apply Fin.ext
          rw [h]
          exact hkey j hjn
        · exact Finset.mem_insert_of_mem ((hB _ w).2 h)

-- The endpoints of the edges, with repetitions.
private def ends (es : List (ℕ × ℕ)) : List ℕ := es.flatMap fun e => [e.1, e.2]

private theorem length_ends (es : List (ℕ × ℕ)) : (ends es).length = 2 * es.length := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [ends] at ih ⊢; omega

-- All vertices but at most one per side of the complement lie on an edge.
private theorem vertices_le {n K : ℕ} {es : List (ℕ × ℕ)}
    (C : (Graph (n, es, K))ᶜ.Coloring (Fin 2)) : n ≤ 2 * es.length + 2 := by
  classical
  let V := (ends es).toFinset
  let S := (Finset.univ : Finset (Fin n)).filter fun v => v.val ∉ V
  have hinj : Set.InjOn C S := by
    intro u hu v hv h
    by_contra hne
    have hu' : u.val ∉ V := (Finset.mem_filter.mp hu).2
    refine C.valid ((SimpleGraph.compl_adj _ _ _).mpr ⟨hne, fun ha => hu' ?_⟩) h
    rw [graph_adj] at ha
    rcases ha.2 with h' | h'
    · exact List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨_, h', by simp⟩)
    · exact List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨_, h', by simp⟩)
  have hS : S.card ≤ 2 := by
    rw [← Finset.card_image_of_injOn hinj]
    simpa using Finset.card_le_univ (S.image C)
  have hT : ((Finset.univ : Finset (Fin n)).filter fun v => v.val ∈ V).card ≤ 2 * es.length := by
    refine (Finset.card_le_card_of_injOn Fin.val (fun v hv => (Finset.mem_filter.mp hv).2)
      (fun _ _ _ _ h => Fin.ext h)).trans ?_
    exact (List.toFinset_card_le _).trans (length_ends es).le
  have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (fun v => v.val ∈ V)
  rw [show ((Finset.univ : Finset (Fin n)).filter fun v => ¬v.val ∈ V) = S from rfl,
    Finset.card_univ, Fintype.card_fin] at this
  omega

private theorem good_complete {n k : ℕ} {es : List (ℕ × ℕ)} (hw : CoBipartiteWellFormed (n, es, k))
    (hf : TreewidthFeasible (n, es, k)) :
    ∃ cs R, Good n es k cs R ∧ n ≤ 2 * es.length + 2 ∧ cs.length = es.length ∧
      (∀ c ∈ cs, c.1 < 2 * es.length ∧ c.2 < 2 * es.length) ∧ R.length = n ∧
      ∀ r ∈ R, r.1 < n ∧ r.2.1 ≤ n ∧ r.2.2.1 < 2 ∧ r.2.2.2.length ≤ n ∧ ∀ w ∈ r.2.2.2, w < n := by
  classical
  obtain ⟨hwf, ⟨C⟩⟩ := hw
  obtain ⟨d, B, hd, hBk, hBe, hBp⟩ := TreewidthAtMost.rankedBags hf
  have hgc : GraphColoring.WellFormed (n, es, n) := hwf
  have hcol : GraphColoring.GraphColoringFeasible (n, es, n) := by
    have := (Cslib.Complexity.Karp.edgeGraph n es).selfColoring.colorable
    rwa [Fintype.card_fin] at this
  obtain ⟨cs, hok, hcsl, hcsb⟩ := GraphColoring.Verification.complete hgc hcol
  let row : Fin n → Row := fun v => (v.val, d v, (C v).val, (B v).toList.map Fin.val)
  let R : List Row := List.ofFn row
  have hRl : R.length = n := List.length_ofFn
  have hmemR : ∀ r ∈ R, ∃ v, r = row v := fun r hr => by
    obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hr
    exact ⟨v, rfl⟩
  have hbag : ∀ v : Fin n, bag R v.val = (B v).toList.map Fin.val := fun v => by
    rw [bag, List.getD_eq_getElem _ _ (by simp [R]), List.getElem_ofFn]
  have hmemB : ∀ v w : Fin n, w.val ∈ (B v).toList.map Fin.val ↔ w ∈ B v := fun v w => by
    simp only [List.mem_map, Finset.mem_toList]
    exact ⟨fun ⟨a, ha, he⟩ => Fin.ext he ▸ ha, fun h => ⟨w, h, rfl⟩⟩
  refine ⟨cs, R, ⟨hok, hRl, ?_, ?_, ?_, ?_⟩, vertices_le C, hcsl, hcsb, hRl, ?_⟩
  · by_cases hn : n = 0
    · left
      exact List.eq_nil_of_length_eq_zero (hRl.trans hn)
    right
    refine ascending_iff.mpr ⟨?_, ?_, ?_⟩
    · intro h
      have := congrArg List.length h
      simp only [hRl, List.length_nil] at this
      exact hn this
    · have : R.map (·.1) = List.range n := by
        apply List.ext_getElem (by simp [hRl])
        intro i h₁ h₂
        simp [R, row]
      rw [this]
      exact List.pairwise_lt_range
    · intro r hr
      obtain ⟨v, rfl⟩ := hmemR r hr
      exact v.2
  · intro r hr
    obtain ⟨v, rfl⟩ := hmemR r hr
    refine ⟨(C v).isLt, by simpa [row] using hBk v, ?_⟩
    rcases hBp v with h | ⟨p, hp, hsub⟩
    · left
      simp [row, h]
    · right
      refine ⟨row p, List.mem_ofFn.mpr ⟨p, rfl⟩, hp, fun w hw => ?_⟩
      obtain ⟨w', hw', rfl⟩ := List.mem_map.mp hw
      rcases Finset.mem_insert.mp (hsub (Finset.mem_toList.mp hw')) with h | h
      · left; rw [h]
      · right; exact (hmemB p w').2 h
  · intro e he
    obtain ⟨h1, h2, hne, -⟩ := hwf.2 e he
    have hadj : (Graph (n, es, k)).Adj ⟨e.1, h1⟩ ⟨e.2, h2⟩ :=
      ⟨fun h => hne (congrArg Fin.val h), Or.inl he⟩
    rw [hbag ⟨e.1, h1⟩, hbag ⟨e.2, h2⟩]
    rcases hBe _ _ hadj with h | h
    · exact Or.inl ((hmemB _ ⟨e.2, h2⟩).2 h)
    · exact Or.inr ((hmemB _ ⟨e.1, h1⟩).2 h)
  · intro r hr s hs hne hside
    obtain ⟨u, rfl⟩ := hmemR r hr
    obtain ⟨v, rfl⟩ := hmemR s hs
    by_contra hn
    have huv : u ≠ v := fun h => hne (by rw [h])
    exact C.valid ((SimpleGraph.compl_adj _ _ _).mpr ⟨huv, fun h => hn ((graph_adj u v).mp h).2⟩)
      (Fin.ext hside)
  · intro r hr
    obtain ⟨v, rfl⟩ := hmemR r hr
    refine ⟨v.2, hd v, (C v).isLt, ?_, ?_⟩
    · simpa [row] using Finset.card_le_univ (B v)
    · intro w hw
      obtain ⟨w', -, rfl⟩ := List.mem_map.mp hw
      exact w'.2

/-! ### The check on raw bit strings

Vertex numbers are compared after decoding, so noncanonical payloads are read correctly. In each
loop the first argument is the context and the second the current frame. -/

private def eqN (a b : Bits) : Bool := decide (decodeNat a = decodeNat b)

private def ltN (a b : Bits) : Bool := decide (decodeNat a < decodeNat b)

-- The four fields of a raw row `(v, r, s, B)`.
private def fV (ρ : Bits) : Bits := firstFrame ρ
private def fR (ρ : Bits) : Bits := firstFrame (afterFrame ρ)
private def fS (ρ : Bits) : Bits := firstFrame (afterFrame (afterFrame ρ))
private def fB (ρ : Bits) : Bits := afterFrame (afterFrame (afterFrame ρ))

private def memR (v S : Bits) : Bool := anyF eqN v S

-- The context is `delimit u ++ v`.
private def adjEdge (c e : Bits) : Bool :=
  eqN (firstFrame e) (firstFrame c) && eqN (afterFrame e) (afterFrame c) ||
    eqN (firstFrame e) (afterFrame c) && eqN (afterFrame e) (firstFrame c)

private def adjR (E u v : Bits) : Bool := anyF adjEdge (delimit u ++ v) E

-- The context is the row `p`.
private def inParR (p w : Bits) : Bool := eqN w (fV p) || memR w (fB p)

-- The context is the row `ρ`.
private def parR (ρ p : Bits) : Bool := ltN (fR p) (fR ρ) && allF inParR p (fB ρ)

-- The context is `delimit K ++ R`.
private def rowR (c ρ : Bits) : Bool :=
  ltN (fS ρ) (bitEncode (2 : ℕ)) && !frameLt (firstFrame c) (fB ρ) &&
    (!frameLt [] (fB ρ) || anyF parR ρ (afterFrame c))

-- The context is `R`.
private def edgeR (R e : Bits) : Bool :=
  memR (afterFrame e) (fB (frameAt (firstFrame e) R)) ||
    memR (firstFrame e) (fB (frameAt (afterFrame e) R))

-- The context is `delimit ρ ++ E`.
private def cobR₂ (c σ : Bits) : Bool :=
  eqN (fV (firstFrame c)) (fV σ) || !eqN (fS (firstFrame c)) (fS σ) ||
    adjR (afterFrame c) (fV (firstFrame c)) (fV σ)

-- The context is `delimit E ++ R`.
private def cobR₁ (c ρ : Bits) : Bool := allF cobR₂ (delimit ρ ++ firstFrame c) (afterFrame c)

-- The raw row `(n, 0, 0, [])` of a raw `n`, placed after the last row.
private def sentinel (N : Bits) : Bits := delimit N ++ bitEncode ((0, 0, []) : ℕ × ℕ × List ℕ)

private def check (N E K C R : Bits) : Bool :=
  (bitDecode (α := List (ℕ × ℕ)) C).isSome && (bitDecode (α := List Row) R).isSome &&
    GraphColoring.Verification.gcCheck (MaximumLeafSpanningTree.gcInst N E) C &&
    frameCountEq N R &&
    (!frameLt [] R ||
      all2 MaximumLeafSpanningTree.keyLtRaw [] R (afterFrame R ++ delimit (sentinel N))) &&
    allF rowR (delimit K ++ R) R && allF edgeR R E && allF cobR₁ (delimit E ++ R) R

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := TreewidthInstance) q.1).isSome &&
    check (firstFrame q.1) (firstFrame (afterFrame q.1)) (afterFrame (afterFrame q.1))
      (firstFrame q.2) (afterFrame q.2)

/-! ### The raw check reads the decoded data -/

private theorem nat_of_decode {b : Bits} {a : ℕ} (h : bitDecode b = some a) : decodeNat b = a :=
  Option.some.inj h

private theorem pair_fields {e : Bits} {p : ℕ × ℕ} (h : bitDecode e = some p) :
    decodeNat (firstFrame e) = p.1 ∧ decodeNat (afterFrame e) = p.2 :=
  ⟨nat_of_decode (decode_pair_fields h).1, nat_of_decode (decode_pair_fields h).2⟩

private theorem row_fields {ρ : Bits} {x : Row} (h : bitDecode ρ = some x) :
    decodeNat (fV ρ) = x.1 ∧ decodeNat (fR ρ) = x.2.1 ∧ decodeNat (fS ρ) = x.2.2.1 ∧
      bitDecode (fB ρ) = some x.2.2.2 := by
  obtain ⟨h1, h2⟩ := decode_pair_fields h
  obtain ⟨h21, h22⟩ := decode_pair_fields h2
  obtain ⟨h221, h222⟩ := decode_pair_fields h22
  exact ⟨nat_of_decode h1, nat_of_decode h21, nat_of_decode h221, h222⟩

private theorem bag_frameAt {R : Bits} {rs : List Row} (hR : bitDecode R = some rs) (j : Bits) :
    bitDecode (fB (frameAt j R)) = some (bag rs (decodeNat j)) := by
  by_cases hj : decodeNat j < rs.length
  · rw [bag, List.getD_eq_getElem _ _ hj]
    exact (row_fields (frameAt_decode hR hj)).2.2.2
  · have hnil : frameAt j R = [] := by
      change (bitDecode (α := List Row) R) = some rs at hR
      obtain ⟨L, hL, hm⟩ := Option.bind_eq_some_iff.mp hR
      simp only [frameAt, hL]
      exact List.getD_eq_default _ _
        ((List.mapM_eq_some_iff_forall₂.mp hm).length_eq ▸ not_lt.mp hj)
    rw [hnil, bag, List.getD_eq_default _ _ (not_lt.mp hj)]
    rfl

private theorem memR_eq {S : Bits} {ss : List ℕ} (hS : bitDecode S = some ss) (v : Bits) :
    memR v S = decide (decodeNat v ∈ ss) := by
  rw [memR, anyF_decode (Q := fun a => decide (decodeNat v = a)) hS fun b a hb => by
    rw [eqN, nat_of_decode hb]]
  rw [Bool.eq_iff_iff]
  simp

open Classical in
private theorem adjR_eq {E : Bits} {es : List (ℕ × ℕ)} (hE : bitDecode E = some es) (u v : Bits) :
    adjR E u v = decide (adj es (decodeNat u) (decodeNat v)) := by
  rw [adjR, anyF_decode (Q := fun p => decide (p = (decodeNat u, decodeNat v) ∨
      p = (decodeNat v, decodeNat u))) hE fun e p he => by
    rw [Bool.eq_iff_iff]
    simp [adjEdge, eqN, (pair_fields he).1, (pair_fields he).2, Prod.ext_iff]]
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  simp only [List.any_eq_true, decide_eq_true_eq, adj]
  constructor
  · rintro ⟨p, hp, rfl | rfl⟩
    · exact Or.inl hp
    · exact Or.inr hp
  · rintro (h | h)
    · exact ⟨_, h, Or.inl rfl⟩
    · exact ⟨_, h, Or.inr rfl⟩

open Classical in
private theorem parR_eq {ρ p : Bits} {x y : Row} (hρ : bitDecode ρ = some x)
    (hp : bitDecode p = some y) :
    parR ρ p = decide (y.2.1 < x.2.1 ∧ ∀ w ∈ x.2.2.2, w = y.1 ∨ w ∈ y.2.2.2) := by
  obtain ⟨-, hx2, -, hx4⟩ := row_fields hρ
  obtain ⟨hy1, hy2, -, hy4⟩ := row_fields hp
  rw [parR, allF_decode (Q := fun a => decide (a = y.1 ∨ a ∈ y.2.2.2)) hx4 fun b a hb => by
    rw [Bool.eq_iff_iff]
    simp [inParR, eqN, memR_eq hy4, nat_of_decode hb, hy1]]
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  simp [ltN, hx2, hy2]

open Classical in
private theorem rowR_eq {K R ρ : Bits} {rs : List Row} {x : Row} (hR : bitDecode R = some rs)
    (hρ : bitDecode ρ = some x) :
    rowR (delimit K ++ R) ρ = decide (x.2.2.1 < 2 ∧ x.2.2.2.length ≤ decodeNat K ∧
      (x.2.2.2 = [] ∨ ∃ p ∈ rs, p.2.1 < x.2.1 ∧ ∀ w ∈ x.2.2.2, w = p.1 ∨ w ∈ p.2.2.2)) := by
  obtain ⟨-, -, hx3, hx4⟩ := row_fields hρ
  simp only [rowR, firstFrame_delimit, afterFrame_delimit]
  rw [frameLt_decode hx4, frameLt_decode hx4,
    anyF_decode (Q := fun y => decide (y.2.1 < x.2.1 ∧ ∀ w ∈ x.2.2.2, w = y.1 ∨ w ∈ y.2.2.2))
      hR fun p y hp => parR_eq hρ hp]
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  have h2 : decodeNat (bitEncode (2 : ℕ)) = 2 := Computability.decode_encodeNat 2
  have h0 : decodeNat ([] : Bits) = 0 := rfl
  simp only [ltN, hx3, h2, h0, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq, List.any_eq_true, not_lt,
    Nat.le_zero, List.length_eq_zero_iff]
  tauto

private theorem edgeR_eq {R e : Bits} {rs : List Row} {p : ℕ × ℕ} (hR : bitDecode R = some rs)
    (he : bitDecode e = some p) :
    edgeR R e = decide (p.2 ∈ bag rs p.1 ∨ p.1 ∈ bag rs p.2) := by
  rw [Bool.eq_iff_iff]
  simp [edgeR, memR_eq (bag_frameAt hR _), (pair_fields he).1, (pair_fields he).2]

open Classical in
private theorem cobR₂_eq {E ρ σ : Bits} {es : List (ℕ × ℕ)} {x y : Row}
    (hE : bitDecode E = some es) (hρ : bitDecode ρ = some x) (hσ : bitDecode σ = some y) :
    cobR₂ (delimit ρ ++ E) σ = decide (x.1 = y.1 ∨ x.2.2.1 ≠ y.2.2.1 ∨ adj es x.1 y.1) := by
  obtain ⟨hx1, -, hx3, -⟩ := row_fields hρ
  obtain ⟨hy1, -, hy3, -⟩ := row_fields hσ
  simp only [cobR₂, firstFrame_delimit, afterFrame_delimit, adjR_eq hE, eqN, hx1, hx3, hy1, hy3]
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq,
    or_assoc]

open Classical in
private theorem cobR₁_eq {E R ρ : Bits} {es : List (ℕ × ℕ)} {rs : List Row} {x : Row}
    (hE : bitDecode E = some es) (hR : bitDecode R = some rs) (hρ : bitDecode ρ = some x) :
    cobR₁ (delimit E ++ R) ρ =
      decide (∀ y ∈ rs, x.1 ≠ y.1 → x.2.2.1 = y.2.2.1 → adj es x.1 y.1) := by
  simp only [cobR₁, firstFrame_delimit, afterFrame_delimit]
  rw [allF_decode hR fun σ y hσ => cobR₂_eq hE hρ hσ]
  rw [Bool.eq_iff_iff, decide_eq_true_iff, List.all_eq_true]
  refine forall₂_congr fun y _ => ?_
  rw [decide_eq_true_iff]
  constructor
  · rintro (h | h | h) h1 h2
    · exact absurd h h1
    · exact absurd h2 h
    · exact h
  · intro h
    by_cases h1 : x.1 = y.1
    · exact Or.inl h1
    by_cases h2 : x.2.2.1 = y.2.2.1
    · exact Or.inr (Or.inr (h h1 h2))
    · exact Or.inr (Or.inl h2)

private theorem decode_sentinel (N : Bits) :
    bitDecode (α := Row) (sentinel N) = some (decodeNat N, 0, 0, []) := by
  simp only [sentinel, Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq,
    undelimit_delimit, Option.bind_some, decode_nat]
  rfl

private theorem keyLt_eq {ρ σ : Bits} {x y : Row} (hρ : bitDecode ρ = some x)
    (hσ : bitDecode σ = some y) :
    MaximumLeafSpanningTree.keyLtRaw [] ρ σ = decide (x.1 < y.1) := by
  simp only [MaximumLeafSpanningTree.keyLtRaw, ← (row_fields hρ).1, ← (row_fields hσ).1, fV]

private theorem check_iff {N E K C R : Bits} {es cs : List (ℕ × ℕ)} {rs : List Row}
    (hE : bitDecode E = some es) (hC : bitDecode C = some cs) (hR : bitDecode R = some rs) :
    check N E K C R = true ↔ Good (decodeNat N) es (decodeNat K) cs rs := by
  classical
  have h1 := MaximumLeafSpanningTree.gcCheck_eq (decode_nat N) hE hC
  have h3 := frameCountEq_decode hR N
  have h4 : (!frameLt [] R ||
      all2 MaximumLeafSpanningTree.keyLtRaw [] R (afterFrame R ++ delimit (sentinel N))) = true ↔
      rs = [] ∨ ascending (·.1) rs (decodeNat N, 0, 0, []) = true := by
    rw [frameLt_decode hR, all2_decode hR (MaximumLeafSpanningTree.decode_shift hR
      (decode_sentinel N)) fun _ _ _ _ ha hb => keyLt_eq ha hb]
    have h0 : decodeNat ([] : Bits) = 0 := rfl
    simp only [h0, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt,
      Nat.le_zero, List.length_eq_zero_iff]
    rfl
  have h5 : allF rowR (delimit K ++ R) R = true ↔ ∀ r ∈ rs, r.2.2.1 < 2 ∧
      r.2.2.2.length ≤ decodeNat K ∧ (r.2.2.2 = [] ∨
        ∃ p ∈ rs, p.2.1 < r.2.1 ∧ ∀ w ∈ r.2.2.2, w = p.1 ∨ w ∈ p.2.2.2) := by
    rw [allF_decode hR fun ρ x hρ => rowR_eq (K := K) hR hρ]
    simp
  have h6 : allF edgeR R E = true ↔ ∀ e ∈ es, e.2 ∈ bag rs e.1 ∨ e.1 ∈ bag rs e.2 := by
    rw [allF_decode hE fun e p he => edgeR_eq hR he]
    simp
  have h7 : allF cobR₁ (delimit E ++ R) R = true ↔
      ∀ r ∈ rs, ∀ s ∈ rs, r.1 ≠ s.1 → r.2.2.1 = s.2.2.1 → adj es r.1 s.1 := by
    rw [allF_decode hR fun ρ x hρ => cobR₁_eq hE hR hρ]
    simp
  unfold check
  rw [hC, hR, h1, h3]
  simp only [Option.isSome_some, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq, h4, h5, h6,
    h7]
  unfold Good
  simp only [and_assoc]

/-! ### The verifier is polynomial-time -/

section Poly

variable {X Y Z : Bits → Bits}

private theorem polyRow (hX : IsPolyTime X) :
    IsPolyTime (fun s => fV (X s)) ∧ IsPolyTime (fun s => fR (X s)) ∧
      IsPolyTime (fun s => fS (X s)) ∧ IsPolyTime (fun s => fB (X s)) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  exact ⟨hX.comp f, (hX.comp a).comp f, ((hX.comp a).comp a).comp f, ((hX.comp a).comp a).comp a⟩

private theorem polyMemR (hX : IsPolyTime X) (hY : IsPolyTime Y) :
    IsPolyTime fun s => memR (X s) (Y s) :=
  polyAnyF (polyNatEq polyFirstFrame polyAfterFrame) hX hY

private theorem polyAdjR (hX : IsPolyTime X) (hY : IsPolyTime Y) (hZ : IsPolyTime Z) :
    IsPolyTime fun s => adjR (X s) (Y s) (Z s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have he : IsPolyTime fun s => adjEdge (firstFrame s) (afterFrame s) :=
    combine Bool.or
      (combine Bool.and (polyNatEq (a.comp f) (f.comp f)) (polyNatEq (a.comp a) (f.comp a)))
      (combine Bool.and (polyNatEq (a.comp f) (f.comp a)) (polyNatEq (a.comp a) (f.comp f)))
  exact polyAnyF he (polyAppend (hY.comp polyDelimit) hZ) hX

private theorem polyRowR : IsPolyTime fun s => rowR (firstFrame s) (afterFrame s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  obtain ⟨-, hr, hs, hb⟩ := polyRow a
  have hin : IsPolyTime fun s => inParR (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNatEq a (polyRow f).1) (polyMemR a (polyRow f).2.2.2)
  have hpar : IsPolyTime fun s => parR (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatLt (polyRow a).2.1 (polyRow f).2.1)
      (polyAllF hin a (polyRow f).2.2.2)
  exact combine Bool.and (combine Bool.and (polyNatLt hs (polyConst (bitEncode (2 : ℕ))))
    (polyNotB (polyFrameLt (f.comp f) hb)))
    (combine Bool.or (polyNotB (polyFrameLt (polyConst []) hb)) (polyAnyF hpar a (f.comp a)))

private theorem polyEdgeR : IsPolyTime fun s => edgeR (firstFrame s) (afterFrame s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  exact combine Bool.or (polyMemR (a.comp a) (polyRow (polyFrameAt (a.comp f) f)).2.2.2)
    (polyMemR (a.comp f) (polyRow (polyFrameAt (a.comp a) f)).2.2.2)

private theorem polyCobR₁ : IsPolyTime fun s => cobR₁ (firstFrame s) (afterFrame s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have h₂ : IsPolyTime fun s => cobR₂ (firstFrame s) (afterFrame s) :=
    combine Bool.or (combine Bool.or (polyNatEq (polyRow (f.comp f)).1 (polyRow a).1)
      (polyNotB (polyNatEq (polyRow (f.comp f)).2.2.1 (polyRow a).2.2.1)))
      (polyAdjR (f.comp a) (polyRow (f.comp f)).1 (polyRow a).1)
  exact polyAllF h₂ (polyAppend (a.comp polyDelimit) (f.comp f)) (f.comp a)

private theorem polyCheck {N E K C R : Bits → Bits} (hN : IsPolyTime N) (hE : IsPolyTime E)
    (hK : IsPolyTime K) (hC : IsPolyTime C) (hR : IsPolyTime R) :
    IsPolyTime fun s => check (N s) (E s) (K s) (C s) (R s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have hn := polyDecodable_nat
  have hd := combine Bool.and (polyDecodable_list (polyDecodable_prod hn hn) _ hC)
    (polyDecodable_list (polyDecodable_prod hn (polyDecodable_prod hn
      (polyDecodable_prod hn (polyDecodable_list hn)))) _ hR)
  have hgc := (polyPair (polyAppend (polyAppend (hN.comp polyDelimit) (hE.comp polyDelimit)) hN)
    hC).comp GraphColoring.Verification.isPolyTime_gcCheck
  have hkey : IsPolyTime fun s => MaximumLeafSpanningTree.keyLtRaw (firstFrame s)
      (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    polyNatLt ((a.comp f).comp f) ((a.comp a).comp f)
  have hasc := combine Bool.or (polyNotB (polyFrameLt (polyConst []) hR))
    (polyAll2 hkey (polyConst []) hR (polyAppend (hR.comp a)
      ((polyAppend (hN.comp polyDelimit)
        (polyConst (bitEncode ((0, 0, []) : ℕ × ℕ × List ℕ)))).comp polyDelimit)))
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and hd hgc) (polyFrameCountEq hN hR)) hasc)
    (polyAllF polyRowR (polyAppend (hK.comp polyDelimit) hR) hR))
    (polyAllF polyEdgeR hR hE))
    (polyAllF polyCobR₁ (polyAppend (hE.comp polyDelimit) hR) hR)

private theorem polyVerify : IsPolyTime verify := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have x := f.comp hu
  have w := a.comp hu
  have hn := polyDecodable_nat
  have hd : PolyDecodable TreewidthInstance :=
    polyDecodable_prod hn (polyDecodable_prod (polyDecodable_list (polyDecodable_prod hn hn)) hn)
  have h := combine Bool.and (hd _ x) (polyCheck (x.comp f) ((x.comp a).comp f)
    ((x.comp a).comp a) (w.comp f) (w.comp a))
  apply polyFromRaw h
  rintro ⟨x, w⟩
  simp only [Function.comp_apply, show bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w
    from rfl, firstFrame_delimit, afterFrame_delimit, unframeBits_encode, verify]

end Poly

/-! ### The certificate bound and membership -/

private noncomputable def bound : Polynomial ℕ := Polynomial.C 500 * (Polynomial.X + 1) ^ 3

private theorem length_bitEncode_nat_le (a : ℕ) : (bitEncode a).length ≤ a := by
  rw [BinaryNatEncoding.length_bitEncode]
  exact Nat.size_le.mpr Nat.lt_two_pow_self

private theorem cert_size {L n : ℕ} {es cs : List (ℕ × ℕ)} {R : List Row}
    (hL : es.length ≤ L) (hn : n ≤ 2 * es.length + 2) (hcsl : cs.length = es.length)
    (hcsb : ∀ c ∈ cs, c.1 < 2 * es.length ∧ c.2 < 2 * es.length) (hRl : R.length = n)
    (hRb : ∀ r ∈ R, r.1 < n ∧ r.2.1 ≤ n ∧ r.2.2.1 < 2 ∧ r.2.2.2.length ≤ n ∧ ∀ w ∈ r.2.2.2, w < n) :
    (delimit (bitEncode cs) ++ bitEncode R).length ≤ bound.eval L := by
  have hC := GraphColoring.Verification.witness_length_le cs (2 * es.length) hcsb
  have hrow : ∀ r ∈ R, (bitEncode r).length ≤ 7 * (n + 1) ^ 2 := by
    intro r hr
    obtain ⟨h1, h2, h3, h4, h5⟩ := hRb r hr
    have hB := MaximumLeafSpanningTree.length_encode_list_le r.2.2.2 (B := n) fun w hw =>
      (length_bitEncode_nat_le w).trans (h5 w hw).le
    change (delimit (bitEncode r.1) ++ (delimit (bitEncode r.2.1) ++
      (delimit (bitEncode r.2.2.1) ++ bitEncode r.2.2.2))).length ≤ _
    simp only [List.length_append, length_delimit]
    have := length_bitEncode_nat_le r.1
    have := length_bitEncode_nat_le r.2.1
    have := length_bitEncode_nat_le r.2.2.1
    have : r.2.2.2.length * (2 * n + 1) ≤ n * (2 * n + 1) := Nat.mul_le_mul_right _ h4
    nlinarith
  have hR := MaximumLeafSpanningTree.length_encode_list_le R hrow
  rw [hRl] at hR
  rw [hcsl] at hC
  simp only [List.length_append, length_delimit, bound, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
  have hn' : n + 1 ≤ 3 * (L + 1) := by omega
  have h1 : es.length * (6 * (2 * es.length) + 3) ≤ 15 * (L + 1) ^ 2 := by nlinarith
  have h2 : n * (2 * (7 * (n + 1) ^ 2) + 1) ≤ 15 * (n + 1) ^ 3 := by nlinarith
  have h3 : (n + 1) ^ 3 ≤ 27 * (L + 1) ^ 3 := by
    calc (n + 1) ^ 3 ≤ (3 * (L + 1)) ^ 3 := Nat.pow_le_pow_left hn' 3
      _ = 27 * (L + 1) ^ 3 := by ring
  nlinarith [Nat.zero_le ((L + 1) ^ 3), Nat.one_le_pow 2 (L + 1) (by omega),
    Nat.one_le_pow 3 (L + 1) (by omega)]

private theorem check_decodes {N E K C R : Bits} (h : check N E K C R = true) :
    (bitDecode (α := List (ℕ × ℕ)) C).isSome ∧ (bitDecode (α := List Row) R).isSome := by
  unfold check at h
  simp only [Bool.and_eq_true] at h
  tauto

/-- **TREEWIDTH OF CO-BIPARTITE GRAPHS belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem treewidthCoBipartite_mem_NP :
    treewidthCoBipartiteDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨bound, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := TreewidthInstance) x with
  | none => simp [treewidthCoBipartiteDec, verify, hx]
  | some i =>
    obtain ⟨n, es, k⟩ := i
    obtain ⟨N, t, rfl, hN, ht⟩ := decoded_pair_parts hx
    obtain ⟨E, K, rfl, hE, hK⟩ := decoded_pair_parts ht
    obtain rfl : decodeNat N = n := nat_of_decode hN
    obtain rfl : decodeNat K = k := nat_of_decode hK
    simp only [treewidthCoBipartiteDec, verify, hx, Option.isSome_some, Bool.true_and,
      firstFrame_delimit, afterFrame_delimit, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨cs, R, hgood, hn, hcsl, hcsb, hRl, hRb⟩ := good_complete hw hf
      refine ⟨delimit (bitEncode cs) ++ bitEncode R, cert_size ?_ hn hcsl hcsb hRl hRb, ?_⟩
      · have := decoded_list_length_le hE
        simp only [List.length_append, length_delimit]
        omega
      · simpa only [firstFrame_delimit, afterFrame_delimit] using
          (check_iff (N := N) (K := K) hE (bitDecode_bitEncode cs) (bitDecode_bitEncode R)).mpr
            hgood
    · rintro ⟨w, -, hc⟩
      obtain ⟨hC, hR⟩ := check_decodes hc
      obtain ⟨cs, hC⟩ := Option.isSome_iff_exists.mp hC
      obtain ⟨rs, hR⟩ := Option.isSome_iff_exists.mp hR
      exact good_sound ((check_iff hE hC hR).mp hc)

end MetaMathlibExt.Complexity.NPComplete.TreewidthCoBipartite
