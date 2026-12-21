/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.TreewidthDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.Complexity.Karp.Color
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Fintype.Basic
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
import CSLibExt.Complexity.NPComplete.TreewidthRankedBags
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PairProjection
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# TREEWIDTH belongs to NP

This module proves `MetaMathlibExt.Complexity.NPComplete.Treewidth.treewidth_mem_NP`.

The certificate is a colouring witness, which lets the graph colouring verifier check that the
edge list is well formed, and one row per vertex that touches an edge. A row records the vertex,
a rank and the earlier vertices of its bag in a ranked-bag description of a tree decomposition
(`MetaMathlibExt.Complexity.NPComplete.Treewidth.treewidthAtMost_of_rankedBags`). Rows with
the same vertex must agree, so they describe a function. Vertices that touch no edge get no
row and an empty set of earlier vertices. In a given decomposition, vertices touching no edge
are deleted from the ranked bags, and a parent touching no edge is replaced by one of its own
ancestors that touches an edge. Hence the certificate is polynomial in the number of edges and
the bit length of the vertex count, although the vertex count is written in binary.

The verifier only loops over the supplied lists, never up to the vertex count or the bound.

That TREEWIDTH lies in NP is standard: a tree decomposition of width at most the bound is a
certificate that can be checked in polynomial time. The ranked-bag certificate above is a
compact form of such a decomposition.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.Treewidth

open Classical in
/-- TREEWIDTH as a decision problem over bitstrings. -/
noncomputable def treewidthDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := TreewidthInstance) x with
  | some i => decide (WellFormed i ∧ TreewidthFeasible i)
  | none => false

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MaximumLeafSpanningTree (length_encode_list_le)
open GraphColoring.Verification (ok)

section Helpers

/-- A row: a vertex, its rank and the earlier vertices of its bag. -/
private abbrev Row := ℕ × ℕ × List ℕ

/-- A certificate: a colouring witness for the edge list, and the rows. -/
private abbrev Cert := List (ℕ × ℕ) × List Row

/-- The tests on one row `r` of the row list `R`. -/
private def RowOK (n k : ℕ) (R : List Row) (r : Row) : Prop :=
  r.1 < n ∧ r.2.2.length ≤ k ∧
    (∀ s ∈ R, r.1 = s.1 → r.2.1 = s.2.1 ∧ ∀ a ∈ r.2.2, a ∈ s.2.2) ∧
    (r.2.2.length ≤ 0 ∨ ∃ p ∈ R, p.2.1 < r.2.1 ∧ ∀ a ∈ r.2.2, a = p.1 ∨ a ∈ p.2.2)

/-- The edge `e` is recorded in the row of one of its endpoints. -/
private def Covered (R : List Row) (e : ℕ × ℕ) : Prop :=
  ∃ r ∈ R, (r.1 = e.1 ∧ e.2 ∈ r.2.2) ∨ (r.1 = e.2 ∧ e.1 ∈ r.2.2)

private def Accept (i : TreewidthInstance) (c : Cert) : Prop :=
  ok i.1 i.1 i.2.1 c.1 = true ∧ (∀ r ∈ c.2, RowOK i.1 i.2.2 c.2 r) ∧
    ∀ e ∈ i.2.1, Covered c.2 e

private theorem edge_adj {n : ℕ} {E : List (ℕ × ℕ)} {u v : Fin n} :
    (Cslib.Complexity.Karp.edgeGraph n E).Adj u v ↔
      u ≠ v ∧ ((u.val, v.val) ∈ E ∨ (v.val, u.val) ∈ E) :=
  SimpleGraph.fromRel_adj _ _ _

/-! ### Soundness -/

private theorem accept_sound {n k : ℕ} {E : List (ℕ × ℕ)} {c : Cert}
    (h : Accept (n, E, k) c) : WellFormed (n, E, k) ∧ TreewidthFeasible (n, E, k) := by
  classical
  obtain ⟨C, R⟩ := c
  obtain ⟨hgc, hrows, hcov⟩ := h
  dsimp only at hgc hrows hcov
  refine ⟨(GraphColoring.Verification.sound hgc).1, ?_⟩
  let owns (v : Fin n) (r : Row) : Prop := r ∈ R ∧ r.1 = v.val
  let d (v : Fin n) : ℕ := if h : ∃ r, owns v r then (Classical.choose h).2.1 else 0
  let B (v : Fin n) : Finset (Fin n) :=
    Finset.univ.filter fun w => ∃ r, owns v r ∧ w.val ∈ r.2.2
  have agree {v : Fin n} {r s : Row} (hr : owns v r) (hs : owns v s) :=
    (hrows s hs.1).2.2.1 r hr.1 (hs.2.trans hr.2.symm)
  have hd {v : Fin n} {r : Row} (hr : owns v r) : d v = r.2.1 := by
    have h : ∃ r, owns v r := ⟨r, hr⟩
    simp only [d, h, ↓reduceDIte]
    exact (agree hr (Classical.choose_spec h)).1
  have hB {v : Fin n} {r : Row} (hr : owns v r) {w : Fin n} (hw : w ∈ B v) : w.val ∈ r.2.2 := by
    obtain ⟨s, hs, hws⟩ := (Finset.mem_filter.mp hw).2
    exact (agree hr hs).2 _ hws
  have mem {v w : Fin n} {r : Row} (hr : r ∈ R) (hv : r.1 = v.val) (hw : w.val ∈ r.2.2) :
      w ∈ B v :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, r, ⟨hr, hv⟩, hw⟩
  refine treewidthAtMost_of_rankedBags d B ?_ ?_ ?_
  · intro v
    by_cases h : ∃ r, owns v r
    · obtain ⟨r, hr⟩ := h
      have hs : (B v).map Fin.valEmbedding ⊆ r.2.2.toFinset := by
        intro a ha
        obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp ha
        exact List.mem_toFinset.mpr (hB hr hw)
      have hcard := Finset.card_le_card hs
      rw [Finset.card_map] at hcard
      exact hcard.trans ((List.toFinset_card_le _).trans (hrows r hr.1).2.1)
    · have h0 : B v = ∅ := by
        refine Finset.eq_empty_of_forall_notMem fun w hw => ?_
        obtain ⟨r, hr, -⟩ := (Finset.mem_filter.mp hw).2
        exact h ⟨r, hr⟩
      simp [h0]
  · intro u v huv
    rcases (edge_adj.mp huv).2 with he | he
    · obtain ⟨r, hr, h | h⟩ := hcov _ he
      · exact Or.inl (mem hr h.1 h.2)
      · exact Or.inr (mem hr h.1 h.2)
    · obtain ⟨r, hr, h | h⟩ := hcov _ he
      · exact Or.inr (mem hr h.1 h.2)
      · exact Or.inl (mem hr h.1 h.2)
  · intro v
    rcases (B v).eq_empty_or_nonempty with h0 | ⟨w, hw⟩
    · exact Or.inl h0
    obtain ⟨r, hr, hwr⟩ := (Finset.mem_filter.mp hw).2
    rcases (hrows r hr.1).2.2.2 with h0 | ⟨p, hp, hlt, hsub⟩
    · have := List.length_pos_of_mem hwr
      omega
    let q : Fin n := ⟨p.1, (hrows p hp).1⟩
    refine Or.inr ⟨q, ?_, fun x hx => ?_⟩
    · rw [hd (r := p) ⟨hp, rfl⟩, hd hr]
      exact hlt
    · rcases hsub _ (hB hr hx) with e | e
      · exact Finset.mem_insert.mpr (Or.inl (Fin.ext e))
      · exact Finset.mem_insert_of_mem (mem hp rfl e)

/-! ### Completeness -/

/-- In ranked bags, a set of marked vertices covered by a vertex and its set is also covered by
a marked vertex of no larger rank and its set. -/
private theorem descend {n : ℕ} (d : Fin n → ℕ) (B : Fin n → Finset (Fin n))
    (hp : ∀ u, B u = ∅ ∨ ∃ p, d p < d u ∧ B u ⊆ insert p (B p)) (S X : Finset (Fin n))
    (hX : X.Nonempty) (hXS : X ⊆ S) :
    ∀ w, X ⊆ insert w (B w) → ∃ p ∈ S, d p ≤ d w ∧ X ⊆ insert p (B p) := by
  suffices h : ∀ m w, d w = m → X ⊆ insert w (B w) →
      ∃ p ∈ S, d p ≤ d w ∧ X ⊆ insert p (B p) from fun w => h _ w rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro w hm hw
    by_cases hwS : w ∈ S
    · exact ⟨w, hwS, le_rfl, hw⟩
    have hsub : X ⊆ B w := fun x hx =>
      (Finset.mem_insert.mp (hw hx)).resolve_left fun e => hwS (e ▸ hXS hx)
    rcases hp w with h0 | ⟨q, hq, hwq⟩
    · obtain ⟨x, hx⟩ := hX
      have := hsub hx
      simp [h0] at this
    obtain ⟨p, hpS, hpq, hXp⟩ := ih (d q) (hm ▸ hq) q rfl (hsub.trans hwq)
    exact ⟨p, hpS, hpq.trans hq.le, hXp⟩

private theorem certificate {n k : ℕ} {E : List (ℕ × ℕ)} (hw : WellFormed (n, E, k))
    (hf : TreewidthFeasible (n, E, k)) :
    ∃ C : List (ℕ × ℕ), ∃ R : List Row, Accept (n, E, k) (C, R) ∧ C.length = E.length ∧
      (∀ e ∈ C, e.1 < 2 * E.length ∧ e.2 < 2 * E.length) ∧ R.length ≤ 2 * E.length ∧
      ∀ r ∈ R, r.1 < n ∧ r.2.1 ≤ n ∧ r.2.2.length ≤ 2 * E.length ∧ ∀ a ∈ r.2.2, a < n := by
  classical
  have hg : GraphColoring.GraphColoringFeasible (n, E, n) := by
    simpa [GraphColoring.GraphColoringFeasible, GraphColoring.Graph] using
      (Cslib.Complexity.Karp.edgeGraph n E).colorable_of_fintype
  obtain ⟨C, hgc, hC, hb⟩ := GraphColoring.Verification.complete (K := n) hw hg
  obtain ⟨d, B, hd, hk, hedge, hpar⟩ := TreewidthAtMost.rankedBags hf
  let S : Finset (Fin n) := Finset.univ.filter fun v => ∃ e ∈ E, e.1 = v.val ∨ e.2 = v.val
  let B' (u : Fin n) : Finset (Fin n) := (B u).filter (· ∈ S)
  have hBS (u : Fin n) : B' u ⊆ S := fun x hx => (Finset.mem_filter.mp hx).2
  have hS : S.card ≤ 2 * E.length := by
    have hsub : S.map Fin.valEmbedding ⊆ (E.map Prod.fst ++ E.map Prod.snd).toFinset := by
      intro a ha
      obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp ha
      obtain ⟨e, he, h | h⟩ := (Finset.mem_filter.mp hv).2
      · exact List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_map.mpr ⟨e, he, h⟩))
      · exact List.mem_toFinset.mpr (List.mem_append_right _ (List.mem_map.mpr ⟨e, he, h⟩))
    have h := (Finset.card_le_card hsub).trans (List.toFinset_card_le _)
    simpa [two_mul] using h
  have hpar' (u : Fin n) : B' u = ∅ ∨ ∃ p ∈ S, d p < d u ∧ B' u ⊆ insert p (B' p) := by
    rcases (B' u).eq_empty_or_nonempty with h0 | hne
    · exact Or.inl h0
    rcases hpar u with h0 | ⟨w, hwu, hsub⟩
    · obtain ⟨x, hx⟩ := hne
      simp [B', h0] at hx
    obtain ⟨p, hpS, hpw, hXp⟩ :=
      descend d B hpar S (B' u) hne (hBS u) w ((Finset.filter_subset _ _).trans hsub)
    refine Or.inr ⟨p, hpS, hpw.trans_lt hwu, fun x hx => ?_⟩
    rcases Finset.mem_insert.mp (hXp hx) with e | e
    · exact Finset.mem_insert.mpr (Or.inl e)
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨e, hBS u hx⟩)
  let L (v : Fin n) : List ℕ := (B' v).toList.map Fin.val
  have hL {v w : Fin n} (h : w ∈ B' v) : w.val ∈ L v :=
    List.mem_map.mpr ⟨w, Finset.mem_toList.mpr h, rfl⟩
  have hLlen (v : Fin n) : (L v).length = (B' v).card := by simp [L]
  let row (v : Fin n) : Row := (v.val, d v, L v)
  let R := S.toList.map row
  have hR {v : Fin n} (hv : v ∈ S) : row v ∈ R :=
    List.mem_map.mpr ⟨v, Finset.mem_toList.mpr hv, rfl⟩
  refine ⟨C, R, ⟨hgc, ?_, ?_⟩, hC, hb, by simpa [R] using hS, ?_⟩
  · intro r hr
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp hr
    refine ⟨v.isLt, ?_, ?_, ?_⟩
    · exact (hLlen v).le.trans ((Finset.card_filter_le _ _).trans (hk v))
    · intro s hs hvs
      obtain ⟨w, -, rfl⟩ := List.mem_map.mp hs
      obtain rfl : v = w := Fin.ext hvs
      exact ⟨rfl, fun a ha => ha⟩
    · rcases hpar' v with h0 | ⟨p, hpS, hlt, hsub⟩
      · left
        simp [row, hLlen, h0]
      refine Or.inr ⟨row p, hR hpS, hlt, fun a ha => ?_⟩
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
      rcases Finset.mem_insert.mp (hsub (Finset.mem_toList.mp hx)) with e | e
      · exact Or.inl (congrArg Fin.val e)
      · exact Or.inr (hL e)
  · intro e he
    obtain ⟨h₁, h₂, hne, -⟩ := hw.2 e he
    let u : Fin n := ⟨e.1, h₁⟩
    let v : Fin n := ⟨e.2, h₂⟩
    have huS : u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, he, Or.inl rfl⟩
    have hvS : v ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, he, Or.inr rfl⟩
    have hadj : (Cslib.Complexity.Karp.edgeGraph n E).Adj u v :=
      edge_adj.mpr ⟨fun h => hne (congrArg Fin.val h), Or.inl he⟩
    rcases hedge u v hadj with h | h
    · exact ⟨row u, hR huS, Or.inl ⟨rfl, hL (Finset.mem_filter.mpr ⟨h, hvS⟩)⟩⟩
    · exact ⟨row v, hR hvS, Or.inr ⟨rfl, hL (Finset.mem_filter.mpr ⟨h, huS⟩)⟩⟩
  · intro r hr
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp hr
    refine ⟨v.isLt, hd v, ?_, ?_⟩
    · exact (hLlen v).le.trans ((Finset.card_le_card (hBS v)).trans hS)
    · intro a ha
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha
      exact x.isLt

private theorem pair_len {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (a : α)
    (b : β) : (bitEncode (a, b)).length = 2 * (bitEncode a).length + 1 + (bitEncode b).length := by
  change (delimit (bitEncode a) ++ bitEncode b).length = _
  rw [List.length_append, length_delimit]

private theorem size_le_of_decode {x : List Bool} {n k : ℕ} {E : List (ℕ × ℕ)}
    (hx : bitDecode x = some (n, E, k)) : n.size ≤ x.length + 1 := by
  have hn : decodeNat (firstFrame x) = n := Option.some.inj (decode_pair_fields hx).1
  rw [← hn, ← BinaryNatEncoding.length_encodeNat,
    ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
  have h₁ := length_frames x
  have h₂ := Cslib.Complexity.FramedCNF.length_normalizeNat_le (firstFrame x)
  omega

private theorem complete {x : List Bool} {n k : ℕ} {E : List (ℕ × ℕ)}
    (hx : bitDecode x = some (n, E, k)) (hw : WellFormed (n, E, k))
    (hf : TreewidthFeasible (n, E, k)) :
    ∃ c : Cert, Accept (n, E, k) c ∧ (bitEncode c).length ≤ 100 * (x.length + 1) ^ 3 := by
  obtain ⟨C, R, hacc, hC, hb, hR, hrows⟩ := certificate hw hf
  refine ⟨(C, R), hacc, ?_⟩
  have hE : E.length ≤ x.length := decoded_middle_list_length_le hx
  have hn := size_le_of_decode hx
  set N := x.length + 1 with hN
  have small (a : ℕ) (ha : a ≤ n) : (bitEncode a).length ≤ N := by
    rw [BinaryNatEncoding.length_bitEncode]
    exact (Nat.size_le_size ha).trans hn
  have h₁ := GraphColoring.Verification.witness_length_le C (2 * E.length) hb
  rw [hC] at h₁
  have hrow (r : Row) (hr : r ∈ R) :
      (bitEncode r).length ≤ 2 * N + 1 + (2 * N + 1 + 2 * N * (2 * N + 1)) := by
    obtain ⟨hr₁, hr₂, hr₃, hr₄⟩ := hrows r hr
    have hl := length_encode_list_le r.2.2 (B := N) fun a ha => small a (hr₄ a ha).le
    have hm : r.2.2.length * (2 * N + 1) ≤ 2 * N * (2 * N + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    have ha := small _ hr₁.le
    have hb := small _ hr₂
    have e₁ : (bitEncode r).length = 2 * (bitEncode r.1).length + 1 + (bitEncode r.2).length :=
      pair_len r.1 r.2
    have e₂ : (bitEncode r.2).length =
        2 * (bitEncode r.2.1).length + 1 + (bitEncode r.2.2).length :=
      pair_len r.2.1 r.2.2
    omega
  have h₂ := length_encode_list_le R hrow
  have h₃ : R.length * (2 * (2 * N + 1 + (2 * N + 1 + 2 * N * (2 * N + 1))) + 1) ≤
      2 * N * (2 * (2 * N + 1 + (2 * N + 1 + 2 * N * (2 * N + 1))) + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  have h₄ : E.length * (6 * (2 * E.length) + 3) ≤ N * (6 * (2 * N) + 3) :=
    Nat.mul_le_mul (by omega) (by omega)
  rw [pair_len]
  have hN1 : 1 ≤ N := by omega
  nlinarith [h₁, h₂, h₃, h₄, hN1]

/-! ### Polynomial-time tests on decoded data

`Field f` computes `f` on any bit string that decodes, canonical or not, and `Test p` decides
`p` on such strings. A bounded quantifier pairs the current context with the current element,
so the body can still read every outer field. -/

private abbrev Bits := List Bool

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

private def Field (f : α → β) : Prop :=
  ∃ F : Bits → Bits, IsPolyTime F ∧ ∀ s a, bitDecode s = some a → bitDecode (F s) = some (f a)

private def Test (p : α → Prop) : Prop :=
  ∃ T : Bits → Bool, IsPolyTime T ∧ ∀ s a, bitDecode s = some a → (T s = true ↔ p a)

private theorem decode_cons {a : α} {b : β} {s t : Bits} (ha : bitDecode s = some a)
    (hb : bitDecode t = some b) : bitDecode (delimit s ++ t) = some (a, b) := by
  rw [GraphColoring.Verification.Top.decode_delimit_append, ha, hb]
  rfl

private theorem polyId : IsPolyTime (fun s : Bits => s) :=
  isPolyTime_dup.comp Cslib.Complexity.isPolyTime_fst

private theorem Field.id : Field (fun a : α => a) := ⟨_, polyId, fun _ _ h => h⟩

private theorem Field.const (b : β) : Field (fun _ : α => b) :=
  ⟨_, polyConst (bitEncode b), fun _ _ _ => bitDecode_bitEncode b⟩

private theorem Field.p1 {f : α → β × γ} (h : Field f) : Field (fun a => (f a).1) := by
  obtain ⟨F, hF, hd⟩ := h
  exact ⟨_, hF.comp polyFirstFrame, fun s a h => (decode_pair_fields (hd s a h)).1⟩

private theorem Field.p2 {f : α → β × γ} (h : Field f) : Field (fun a => (f a).2) := by
  obtain ⟨F, hF, hd⟩ := h
  exact ⟨_, hF.comp polyAfterFrame, fun s a h => (decode_pair_fields (hd s a h)).2⟩

private theorem Field.pair {f : α → β} {g : α → γ} (hf : Field f) (hg : Field g) :
    Field (fun a => (f a, g a)) := by
  obtain ⟨F, hF, h₁⟩ := hf
  obtain ⟨G, hG, h₂⟩ := hg
  exact ⟨_, polyPack hF hG, fun s a h => decode_cons (h₁ s a h) (h₂ s a h)⟩

/-- Read an outer field inside the body of a bounded quantifier. -/
private theorem Field.up {f : α → β} (h : Field f) : Field (fun z : α × γ => f z.1) := by
  obtain ⟨F, hF, hd⟩ := h
  exact ⟨_, polyFirstFrame.comp hF, fun s z h => hd _ _ (decode_pair_fields h).1⟩

private theorem Test.congr {p q : α → Prop} (h : ∀ a, p a ↔ q a) (hp : Test p) : Test q := by
  obtain ⟨T, hT, hs⟩ := hp
  exact ⟨T, hT, fun s a ha => (hs s a ha).trans (h a)⟩

private theorem Test.and {p q : α → Prop} (hp : Test p) (hq : Test q) :
    Test (fun a => p a ∧ q a) := by
  obtain ⟨P, hP, h₁⟩ := hp
  obtain ⟨Q, hQ, h₂⟩ := hq
  exact ⟨_, combine Bool.and hP hQ, fun s a h => by
    simp only [Bool.and_eq_true, h₁ s a h, h₂ s a h]⟩

private theorem Test.or {p q : α → Prop} (hp : Test p) (hq : Test q) :
    Test (fun a => p a ∨ q a) := by
  obtain ⟨P, hP, h₁⟩ := hp
  obtain ⟨Q, hQ, h₂⟩ := hq
  exact ⟨_, combine Bool.or hP hQ, fun s a h => by
    simp only [Bool.or_eq_true, h₁ s a h, h₂ s a h]⟩

private theorem Test.not {p : α → Prop} (hp : Test p) : Test (fun a => ¬ p a) := by
  obtain ⟨P, hP, h₁⟩ := hp
  refine ⟨_, polyNotB hP, fun s a h => ?_⟩
  change (!P s) = true ↔ ¬ p a
  rw [← h₁ s a h]
  simp

private theorem Test.imp {p q : α → Prop} (hp : Test p) (hq : Test q) :
    Test (fun a => p a → q a) :=
  Test.congr (fun _ => imp_iff_not_or.symm) (hp.not.or hq)

private theorem Test.all {l : α → List β} {p : α → β → Prop} (hl : Field l)
    (hp : Test (fun z : α × β => p z.1 z.2)) : Test (fun a => ∀ b ∈ l a, p a b) := by
  classical
  obtain ⟨L, hL, h₁⟩ := hl
  obtain ⟨P, hP, h₂⟩ := hp
  refine ⟨_, polyAllF (P := fun c t => P (delimit c ++ t))
    ((polyPack polyFirstFrame polyAfterFrame).comp hP) polyId hL, fun s a h => ?_⟩
  rw [allF_decode (Q := fun b => decide (p a b)) (h₁ s a h) fun t b hb =>
    Bool.eq_iff_iff.mpr ((h₂ _ _ (decode_cons h hb)).trans decide_eq_true_iff.symm)]
  simp only [List.all_eq_true, decide_eq_true_eq]

private theorem Test.any {l : α → List β} {p : α → β → Prop} (hl : Field l)
    (hp : Test (fun z : α × β => p z.1 z.2)) : Test (fun a => ∃ b ∈ l a, p a b) := by
  classical
  obtain ⟨L, hL, h₁⟩ := hl
  obtain ⟨P, hP, h₂⟩ := hp
  refine ⟨_, polyAnyF (P := fun c t => P (delimit c ++ t))
    ((polyPack polyFirstFrame polyAfterFrame).comp hP) polyId hL, fun s a h => ?_⟩
  rw [anyF_decode (Q := fun b => decide (p a b)) (h₁ s a h) fun t b hb =>
    Bool.eq_iff_iff.mpr ((h₂ _ _ (decode_cons h hb)).trans decide_eq_true_iff.symm)]
  simp only [List.any_eq_true, decide_eq_true_eq]

private theorem Test.eq {f g : α → ℕ} (hf : Field f) (hg : Field g) :
    Test (fun a => f a = g a) := by
  obtain ⟨F, hF, h₁⟩ := hf
  obtain ⟨G, hG, h₂⟩ := hg
  refine ⟨_, polyNatEq hF hG, fun s a h => ?_⟩
  rw [decide_eq_true_eq, Option.some.inj (h₁ s a h), Option.some.inj (h₂ s a h)]

private theorem Test.lt {f g : α → ℕ} (hf : Field f) (hg : Field g) :
    Test (fun a => f a < g a) := by
  obtain ⟨F, hF, h₁⟩ := hf
  obtain ⟨G, hG, h₂⟩ := hg
  refine ⟨_, polyNatLt hF hG, fun s a h => ?_⟩
  rw [decide_eq_true_eq, Option.some.inj (h₁ s a h), Option.some.inj (h₂ s a h)]

private theorem Test.lenLe {l : α → List β} {m : α → ℕ} (hl : Field l) (hm : Field m) :
    Test (fun a => (l a).length ≤ m a) := by
  obtain ⟨L, hL, h₁⟩ := hl
  obtain ⟨M, hM, h₂⟩ := hm
  refine ⟨_, polyNotB (polyFrameLt hM hL), fun s a h => ?_⟩
  rw [Bool.not_eq_true', frameLt_decode (h₁ s a h), decide_eq_false_iff_not,
    Option.some.inj (h₂ s a h), not_lt]

private theorem Test.mem {f : α → ℕ} {l : α → List ℕ} (hf : Field f) (hl : Field l) :
    Test (fun a => f a ∈ l a) :=
  Test.congr (fun _ => ⟨fun ⟨_, hb, e⟩ => e ▸ hb, fun h => ⟨_, h, rfl⟩⟩)
    (Test.any (p := fun a b => f a = b) hl (Test.eq hf.up Field.id.p2))

private theorem Test.colouring {N : α → ℕ} {E C : α → List (ℕ × ℕ)} (hn : Field N)
    (he : Field E) (hc : Field C) : Test (fun a => ok (N a) (N a) (E a) (C a) = true) := by
  obtain ⟨I, hI, h₁⟩ := hn.pair (he.pair hn)
  obtain ⟨W, hW, h₂⟩ := hc
  refine ⟨_, (StreamScan.polyPair hI hW).comp GraphColoring.Verification.isPolyTime_gcCheck,
    fun s a h => ?_⟩
  simp only [Function.comp_apply, GraphColoring.Verification.gcCheck, h₁ s a h, h₂ s a h]

private theorem Test.rowOK {N K : α → ℕ} {R : α → List Row} {r : α → Row} (hn : Field N)
    (hk : Field K) (hR : Field R) (hr : Field r) :
    Test (fun a => RowOK (N a) (K a) (R a) (r a)) := by
  unfold RowOK
  apply Test.and (Test.lt hr.p1 hn)
  apply Test.and (Test.lenLe hr.p2.p2 hk)
  apply Test.and
  · apply Test.all hR
    apply Test.imp (Test.eq hr.p1.up Field.id.p2.p1)
    exact (Test.eq hr.p2.p1.up Field.id.p2.p2.p1).and
      (Test.all hr.p2.p2.up (Test.mem Field.id.p2 Field.id.p1.p2.p2.p2))
  · apply Test.or (Test.lenLe hr.p2.p2 (Field.const 0))
    apply Test.any hR
    apply Test.and (Test.lt Field.id.p2.p2.p1 hr.p2.p1.up)
    apply Test.all hr.p2.p2.up
    exact (Test.eq Field.id.p2 Field.id.p1.p2.p1).or (Test.mem Field.id.p2 Field.id.p1.p2.p2.p2)

private theorem Test.covered {R : α → List Row} {e : α → ℕ × ℕ} (hR : Field R) (he : Field e) :
    Test (fun a => Covered (R a) (e a)) := by
  unfold Covered
  apply Test.any hR
  exact ((Test.eq Field.id.p2.p1 he.up.p1).and (Test.mem he.up.p2 Field.id.p2.p2.p2)).or
    ((Test.eq Field.id.p2.p1 he.up.p2).and (Test.mem he.up.p1 Field.id.p2.p2.p2))

private theorem acceptTest : Test (fun z : TreewidthInstance × Cert => Accept z.1 z.2) := by
  have hi : Field (fun z : TreewidthInstance × Cert => z.1) := Field.id.p1
  have hc : Field (fun z : TreewidthInstance × Cert => z.2) := Field.id.p2
  unfold Accept
  apply Test.and (Test.colouring hi.p1 hi.p2.p1 hc.p1)
  apply Test.and
  · apply Test.all hc.p2
    exact Test.rowOK hi.p1.up hi.p2.p2.up hc.p2.up Field.id.p2
  · apply Test.all hi.p2.p1
    exact Test.covered hc.p2.up Field.id.p2

/-- The verifier: both strings decode and the certificate passes the tests. -/
private def verify (T : Bits → Bool) (q : Bits × Bits) : Bool :=
  (bitDecode (α := TreewidthInstance) q.1).isSome && (bitDecode (α := Cert) q.2).isSome &&
    T (delimit q.1 ++ q.2)

private theorem polyVerify {T : Bits → Bool} (hT : IsPolyTime T) : IsPolyTime (verify T) := by
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have hn := polyDecodable_nat
  have hE := polyDecodable_list (polyDecodable_prod hn hn)
  have hi : PolyDecodable TreewidthInstance := polyDecodable_prod hn (polyDecodable_prod hE hn)
  have hr : PolyDecodable Row :=
    polyDecodable_prod hn (polyDecodable_prod hn (polyDecodable_list hn))
  have hc : PolyDecodable Cert := polyDecodable_prod hE (polyDecodable_list hr)
  have h := combine Bool.and (combine Bool.and (hi _ hx) (hc _ hw)) ((polyPack hx hw).comp hT)
  refine polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verify]

end Helpers

/-- **TREEWIDTH belongs to NP.** A yes-instance has a polynomially bounded certificate checkable
in polynomial time. -/
public theorem treewidth_mem_NP :
    treewidthDec ∈ Cslib.Complexity.NP
    := by
  classical
  obtain ⟨T, hT, hspec⟩ := acceptTest
  refine ⟨Polynomial.C 100 * (Polynomial.X + 1) ^ 3, verify T, polyVerify hT, fun x => ?_⟩
  cases hx : bitDecode (α := TreewidthInstance) x with
  | none => simp [treewidthDec, hx, verify]
  | some i =>
    obtain ⟨n, E, k⟩ := i
    simp only [treewidthDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, hc, hlen⟩ := complete hx hw hf
      refine ⟨bitEncode c, by simpa using hlen, ?_⟩
      simp only [verify, hx, bitDecode_bitEncode, Option.isSome_some, Bool.true_and]
      exact (hspec _ _ (decode_cons hx (bitDecode_bitEncode c))).mpr hc
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Cert) w with
      | none => simp [verify, hw] at hv
      | some c =>
        simp only [verify, hx, hw, Option.isSome_some, Bool.true_and] at hv
        exact accept_sound ((hspec _ _ (decode_cons hx hw)).mp hv)

end MetaMathlibExt.Complexity.NPComplete.Treewidth
