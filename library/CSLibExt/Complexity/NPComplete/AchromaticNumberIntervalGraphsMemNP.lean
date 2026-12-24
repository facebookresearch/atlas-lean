/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.AchromaticNumberIntervalGraphsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.NPComplete.BanksWinnerMemNP
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Order.Interval.Set.Basic

/-!
# ACHROMATIC NUMBER OF INTERVAL GRAPHS belongs to NP

Proves `achromaticNumberIntervalGraphs_mem_NP`. Membership is derived here.
-/

namespace MetaMathlibExt.Complexity.NPComplete.AchromaticNumberIntervalGraphs

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open AchromaticNumber (AchromaticNumberInstance AchromaticNumberFeasible)
open IntervalGraphCompletion (IsIntervalGraph)
open GraphColoring.Verification (Rec recs single pairOk allPairs ok colorOf)
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

-- A certificate for an instance `(n, E, K)` is a triple `(C, P, L)`: for each edge of `E`, in
-- order, the colors of its two endpoints (`C`, in the format of the GRAPH COLORING certificate
-- `GraphColoring.Verification.ok`); a list `P` of distinct colors; and, for edge endpoints, rows
-- `(v, a, b)` giving vertex `v` the closed interval `[a, b]` with natural endpoints (`L`).
-- Isolated vertices get no row and no color in the certificate.

private abbrev Pair := ℕ × ℕ

-- A vertex and the two endpoints of its interval.
private abbrev Row := ℕ × ℕ × ℕ

-- Endpoint colors per edge, distinct colors, and vertex rows.
private abbrev Cert := List Pair × List ℕ × List Row

/-! ### The decoded check -/

-- `p` joins `u` and `v`, in either order.
private def joins (u v : ℕ) (p : Pair) : Bool :=
  (decide (p.1 = u) && decide (p.2 = v)) || (decide (p.1 = v) && decide (p.2 = u))

private theorem joins_iff (u v : ℕ) (p : Pair) : joins u v p = true ↔ p = (u, v) ∨ p = (v, u) := by
  obtain ⟨a, b⟩ := p
  simp [joins]

private def Listed (E : List Pair) (u v : ℕ) : Prop := (u, v) ∈ E ∨ (v, u) ∈ E

private theorem any_joins (E : List Pair) (u v : ℕ) : E.any (joins u v) = true ↔ Listed E u v := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨p, hp, h⟩
    rcases (joins_iff u v p).1 h with rfl | rfl
    · exact Or.inl hp
    · exact Or.inr hp
  · rintro (h | h)
    · exact ⟨_, h, (joins_iff u v _).2 (Or.inl rfl)⟩
    · exact ⟨_, h, (joins_iff u v _).2 (Or.inr rfl)⟩

-- Two colors are equal or the colors of the two ends of some edge.
private def joined (C : List Pair) (a b : ℕ) : Bool := decide (a = b) || C.any (joins a b)

-- Every color of `c` is joined to every color of `d`.
private def linked (C : List Pair) (c d : Pair) : Bool :=
  joined C c.1 d.1 && joined C c.1 d.2 && joined C c.2 d.1 && joined C c.2 d.2

private def uses (C : List Pair) (p : ℕ) : Bool :=
  C.any fun c => decide (c.1 = p) || decide (c.2 = p)

private def meets (x y : Row) : Bool := !decide (y.2.2 < x.2.1) && !decide (x.2.2 < y.2.1)

private def rowOk (E : List Pair) (L : List Row) (x : Row) : Bool :=
  !decide (x.2.2 < x.2.1) &&
    L.all fun y => decide (x.1 = y.1) || (meets x y == E.any (joins x.1 y.1))

private def covers (L : List Row) (e : Pair) : Bool :=
  L.any (fun x => decide (x.1 = e.1)) && L.any (fun x => decide (x.1 = e.2))

private def check (n K : ℕ) (E C : List Pair) (P : List ℕ) (L : List Row) : Bool :=
  ok n n E C && !decide (K = 0) &&
    (decide (K < P.length + 1) || decide (K = 1) && !decide (n = 0)) &&
    decide P.Nodup && P.all (uses C) && C.all (fun c => C.all (linked C c)) &&
    E.all (covers L) && L.all (rowOk E L)

private theorem check_iff (n K : ℕ) (E C : List Pair) (P : List ℕ) (L : List Row) :
    check n K E C P L = true ↔ ok n n E C = true ∧ 0 < K ∧ (K ≤ P.length ∨ K = 1 ∧ 0 < n) ∧
      P.Nodup ∧ (∀ p ∈ P, uses C p = true) ∧ (∀ c ∈ C, ∀ d ∈ C, linked C c d = true) ∧
      (∀ e ∈ E, covers L e = true) ∧ ∀ x ∈ L, rowOk E L x = true := by
  simp only [check, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    Nat.pos_iff_ne_zero, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true, and_assoc,
    Nat.lt_succ_iff]

/-! ### Soundness: an interval model -/

private theorem icc_meet {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    (Set.Icc a b ∩ Set.Icc c d).Nonempty ↔ a ≤ d ∧ c ≤ b := by
  rw [Set.Icc_inter_Icc, Set.nonempty_Icc, max_le_iff, le_min_iff, le_min_iff]
  constructor
  · rintro ⟨⟨-, h₁⟩, h₂, -⟩
    exact ⟨h₁, h₂⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨⟨hab, h₁⟩, h₂, hcd⟩

private theorem edgeGraph_adj {n : ℕ} {E : List Pair} {u v : Fin n} (huv : u ≠ v) :
    (Cslib.Complexity.Karp.edgeGraph n E).Adj u v ↔ Listed E u v := by
  simp only [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, ne_eq, huv,
    not_false_eq_true, true_and, Listed]

-- Every row has its right end below `top L`.
private def top (L : List Row) : ℕ := (L.map fun x => x.2.2).sum + 1

private theorem lt_top {L : List Row} {x : Row} (hx : x ∈ L) : x.2.2 < top L := by
  have := List.le_sum_of_mem (List.mem_map_of_mem (f := fun x : Row => x.2.2) hx)
  unfold top
  omega

-- A listed vertex takes the interval of its first row; any other vertex a point beyond them.
private def ends (L : List Row) (v : ℕ) : ℕ × ℕ :=
  match L.find? fun x => decide (x.1 = v) with
  | some x => (x.2.1, x.2.2)
  | none => (top L + v, top L + v)

private theorem ends_of_find {L : List Row} {v : ℕ} {x : Row}
    (h : L.find? (fun x => decide (x.1 = v)) = some x) :
    x ∈ L ∧ x.1 = v ∧ ends L v = (x.2.1, x.2.2) := by
  refine ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h, ?_⟩
  simp [ends, h]

private theorem interval_of_rows {n : ℕ} {E : List Pair} {L : List Row}
    (hc : ∀ e ∈ E, covers L e = true) (hr : ∀ x ∈ L, rowOk E L x = true) :
    IsIntervalGraph (Cslib.Complexity.Karp.edgeGraph n E) := by
  have hrow (x : Row) (hx : x ∈ L) : x.2.1 ≤ x.2.2 ∧ ∀ y ∈ L, x.1 ≠ y.1 →
      ((x.2.1 ≤ y.2.2 ∧ y.2.1 ≤ x.2.2) ↔ Listed E x.1 y.1) := by
    have h := hr x hx
    simp only [rowOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
      beq_iff_eq, Bool.not_eq_true', decide_eq_false_iff_not, not_lt] at h
    refine ⟨h.1, fun y hy hxy => ?_⟩
    rcases h.2 y hy with h' | h'
    · exact absurd h' hxy
    · rw [← any_joins, ← h']
      simp [meets]
  -- A vertex without a row is no endpoint.
  have hiso (v : ℕ) (hv : L.find? (fun x => decide (x.1 = v)) = none) (w : ℕ) :
      ¬ Listed E v w := by
    rintro (h | h)
    · have := hc _ h
      simp only [covers, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at this
      obtain ⟨x, hx, hxv⟩ := this.1
      exact (List.find?_eq_none.mp hv x hx) (by simpa using hxv)
    · have := hc _ h
      simp only [covers, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at this
      obtain ⟨x, hx, hxv⟩ := this.2
      exact (List.find?_eq_none.mp hv x hx) (by simpa using hxv)
  have hle (v : ℕ) : (ends L v).1 ≤ (ends L v).2 := by
    cases hf : L.find? (fun x => decide (x.1 = v)) with
    | none => simp [ends, hf]
    | some x =>
      obtain ⟨hx, -, he⟩ := ends_of_find hf
      rw [he]
      exact (hrow x hx).1
  refine ⟨fun v => ((ends L v).1 : ℝ), fun v => ((ends L v).2 : ℝ),
    fun v => Nat.cast_le.mpr (hle v), fun u v huv => ?_⟩
  rw [edgeGraph_adj huv, icc_meet (Nat.cast_le.mpr (hle u)) (Nat.cast_le.mpr (hle v)),
    Nat.cast_le, Nat.cast_le]
  have hne : (u : ℕ) ≠ v := fun h => huv (Fin.ext h)
  cases hu : L.find? (fun x => decide (x.1 = (u : ℕ))) with
  | none =>
    refine iff_of_false (hiso u hu v) ?_
    have heu : ends L u = (top L + u, top L + u) := by simp [ends, hu]
    rw [heu]
    cases hv : L.find? (fun x => decide (x.1 = (v : ℕ))) with
    | none =>
      have hev : ends L v = (top L + v, top L + v) := by simp [ends, hv]
      rw [hev]
      dsimp only
      omega
    | some y =>
      obtain ⟨hy, -, hey⟩ := ends_of_find hv
      have := lt_top hy
      rw [hey]
      dsimp only
      omega
  | some x =>
    obtain ⟨hx, hxu, hex⟩ := ends_of_find hu
    cases hv : L.find? (fun x => decide (x.1 = (v : ℕ))) with
    | none =>
      refine iff_of_false (fun h => hiso v hv u h.symm) ?_
      have hev : ends L v = (top L + v, top L + v) := by simp [ends, hv]
      have := lt_top hx
      rw [hex, hev]
      dsimp only
      omega
    | some y =>
      obtain ⟨hy, hyv, hey⟩ := ends_of_find hv
      rw [hex, hey]
      have := (hrow x hx).2 y hy (by rw [hxu, hyv]; exact hne)
      rw [hxu, hyv] at this
      exact this.symm

/-! ### Soundness: a complete coloring -/

private theorem recs_colors {E C : List Pair} (h : E.length = C.length) :
    (recs E C).map (fun r => (r.2.2.1, r.2.2.2)) = C := by
  induction E generalizing C with
  | nil => cases C <;> simp_all [recs]
  | cons e E ih =>
    cases C with
    | nil => simp at h
    | cons c C =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simpa [recs, List.zipWith_cons_cons] using ih h

-- The used colors, ranked: `rank` maps them bijectively onto `0, …, S.card - 1`.
private noncomputable def rank (S : Finset ℕ) (c : ℕ) : ℕ :=
  if h : c ∈ S then ((S.orderIsoOfFin rfl).symm ⟨c, h⟩ : ℕ) else 0

private theorem rank_lt {S : Finset ℕ} {c : ℕ} (h : c ∈ S) : rank S c < S.card := by
  simp only [rank, h, dite_true]
  exact Fin.isLt _

private theorem rank_inj {S : Finset ℕ} {c d : ℕ} (hc : c ∈ S) (hd : d ∈ S)
    (h : rank S c = rank S d) : c = d := by
  simp only [rank, hc, hd, dite_true] at h
  have := (S.orderIsoOfFin rfl).symm.injective (Fin.ext h)
  simpa using this

private theorem rank_surj {S : Finset ℕ} {a : ℕ} (ha : a < S.card) :
    ∃ c ∈ S, rank S c = a := by
  refine ⟨(S.orderIsoOfFin rfl ⟨a, ha⟩ : ℕ), Subtype.prop _, ?_⟩
  have h := (S.orderIsoOfFin rfl).symm_apply_apply ⟨a, ha⟩
  unfold rank
  split
  · simp only [Subtype.coe_eta, h]
  · exact absurd (Subtype.prop _) ‹_›

private theorem rank_not_mem {S : Finset ℕ} {c : ℕ} (h : c ∉ S) : rank S c = 0 := by
  simp [rank, h]

private theorem color_sound {n K : ℕ} {E C : List Pair} {P : List ℕ}
    (hok : ok n n E C = true) (hK : 0 < K) (hP : K ≤ P.length ∨ K = 1 ∧ 0 < n)
    (hnd : P.Nodup) (hu : ∀ p ∈ P, uses C p = true)
    (hl : ∀ c ∈ C, ∀ d ∈ C, linked C c d = true) : AchromaticNumberFeasible (n, E, K) := by
  have hok' := hok
  simp only [ok, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hok'
  obtain ⟨⟨⟨hlen, -⟩, hs⟩, hp⟩ := hok'
  set rs := recs E C with hrs
  set S : Finset ℕ := (C.flatMap fun c => [c.1, c.2]).toFinset with hS
  have memS {a : ℕ} : a ∈ S ↔ ∃ c ∈ C, c.1 = a ∨ c.2 = a := by
    simp only [hS, List.mem_toFinset, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
      or_false]
    constructor
    · rintro ⟨c, hc, h | h⟩ <;> exact ⟨c, hc, by tauto⟩
    · rintro ⟨c, hc, h | h⟩ <;> exact ⟨c, hc, by tauto⟩
  have hcol {c : Pair} (hc : c ∈ C) : ∃ r ∈ rs, r.2.2.1 = c.1 ∧ r.2.2.2 = c.2 := by
    rw [← recs_colors hlen] at hc
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hc
    exact ⟨r, hr, rfl, rfl⟩
  have hrecC {r : Rec} (hr : r ∈ rs) : (r.2.2.1, r.2.2.2) ∈ C := by
    rw [← recs_colors hlen]
    exact List.mem_map_of_mem hr
  have hsingle {r : Rec} (hr : r ∈ rs) :=
    (GraphColoring.Verification.single_iff n n r).1 (hs r hr)
  have hof {r : Rec} (hr : r ∈ rs) := GraphColoring.Verification.colorOf_rec hs hp hr
  let col : ℕ → ℕ := fun v => rank S (colorOf rs v)
  let q := max S.card 1
  -- A vertex colored by a record, and its color.
  have hvert {a : ℕ} (ha : a ∈ S) : ∃ v < n, colorOf rs v = a := by
    obtain ⟨c, hc, h⟩ := memS.mp ha
    obtain ⟨r, hr, h₁, h₂⟩ := hcol hc
    rcases h with h | h
    · exact ⟨r.1, (hsingle hr).1, by rw [(hof hr).1, h₁, h]⟩
    · exact ⟨r.2.1, (hsingle hr).2.1, by rw [(hof hr).2, h₂, h]⟩
  have hPS : P.length ≤ S.card := by
    rw [← List.toFinset_card_of_nodup hnd]
    refine Finset.card_le_card fun p hp => ?_
    have := hu p (List.mem_toFinset.mp hp)
    simp only [uses, List.any_eq_true, Bool.or_eq_true, decide_eq_true_eq] at this
    exact memS.mpr this
  have hget (v : ℕ) (hv : v < n) : ((List.range n).map col).getD v 0 = col v := by
    simp [List.getD_eq_getElem?_getD, hv]
  refine ⟨q, ?_, (List.range n).map col, by simp, ?_, ?_, ?_, ?_⟩
  · change K ≤ max S.card 1
    rcases hP with h | ⟨h, -⟩ <;> omega
  · intro v hv
    rw [hget v hv]
    by_cases h : colorOf rs v ∈ S
    · exact lt_of_lt_of_le (rank_lt h) (le_max_left _ _)
    · simp only [col, rank_not_mem h]
      omega
  · intro c hc
    by_cases h0 : S.card = 0
    · have hn : 0 < n := by
        rcases hP with h | h
        · omega
        · exact h.2
      refine ⟨0, hn, ?_⟩
      have hc0 : c = 0 := by omega
      rw [hget 0 hn, hc0]
      have : colorOf rs 0 ∉ S := by
        rw [Finset.card_eq_zero] at h0
        simp [h0]
      exact rank_not_mem this
    · obtain ⟨a, ha, rfl⟩ := rank_surj (show c < S.card by omega)
      obtain ⟨v, hv, hva⟩ := hvert ha
      exact ⟨v, hv, by rw [hget v hv]; simp only [col, hva]⟩
  · intro e he
    obtain ⟨r, hr, h₁, h₂⟩ := GraphColoring.Verification.mem_es hlen he
    have hn₁ := (hsingle hr).1
    have hn₂ := (hsingle hr).2.1
    rw [← h₁, ← h₂, hget _ hn₁, hget _ hn₂]
    simp only [col, (hof hr).1, (hof hr).2]
    intro heq
    have hin₁ : r.2.2.1 ∈ S := memS.mpr ⟨_, hrecC hr, Or.inl rfl⟩
    have hin₂ : r.2.2.2 ∈ S := memS.mpr ⟨_, hrecC hr, Or.inr rfl⟩
    exact (hsingle hr).2.2.2.2.2 (rank_inj hin₁ hin₂ heq)
  · intro a ha b hb hab
    have h0 : S.card ≠ 0 := by
      intro h0
      simp only [q, h0] at ha hb
      omega
    obtain ⟨s, hs', rfl⟩ := rank_surj (show a < S.card by omega)
    obtain ⟨t, ht', rfl⟩ := rank_surj (show b < S.card by omega)
    have hst : s ≠ t := fun h => hab (by rw [h])
    obtain ⟨c, hc, hcs⟩ := memS.mp hs'
    obtain ⟨d, hd, hdt⟩ := memS.mp ht'
    have hlink := hl c hc d hd
    have hjoin : joined C s t = true := by
      simp only [linked, Bool.and_eq_true] at hlink
      rcases hcs with rfl | rfl <;> rcases hdt with rfl | rfl <;> tauto
    simp only [joined, Bool.or_eq_true, decide_eq_true_eq, hst, false_or,
      List.any_eq_true] at hjoin
    obtain ⟨f, hf, hfo⟩ := hjoin
    obtain ⟨r, hr, h₁, h₂⟩ := hcol hf
    have heE : (r.1, r.2.1) ∈ E := by
      rw [← GraphColoring.Verification.map_recs E C hlen]
      exact List.mem_map_of_mem hr
    refine ⟨_, heE, ?_⟩
    rw [hget _ (hsingle hr).1, hget _ (hsingle hr).2.1]
    simp only [col, (hof hr).1, (hof hr).2, h₁, h₂]
    simp only [joins, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hfo
    rcases hfo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩

private theorem sound {n K : ℕ} {E C : List Pair} {P : List ℕ} {L : List Row}
    (h : check n K E C P L = true) :
    WellFormed (n, E, K) ∧ AchromaticNumberFeasible (n, E, K) := by
  obtain ⟨hok, hK, hP, hnd, hu, hl, hc, hr⟩ := (check_iff n K E C P L).1 h
  have hw := (GraphColoring.Verification.sound hok).1
  refine ⟨⟨hw, interval_of_rows hc hr, hK⟩,
    color_sound hok hK hP hnd hu hl⟩

/-! ### Completeness -/

-- Ranking the endpoints of the listed intervals keeps their order and ties.
private theorem rk_le {V : Finset ℝ} {x y : ℝ} (h : x ≤ y) :
    (V.filter (· < x)).card ≤ (V.filter (· < y)).card :=
  Finset.card_le_card fun z hz => by
    simp only [Finset.mem_filter] at hz ⊢
    exact ⟨hz.1, lt_of_lt_of_le hz.2 h⟩

private theorem rk_lt {V : Finset ℝ} {x y : ℝ} (hx : x ∈ V) (h : x < y) :
    (V.filter (· < x)).card < (V.filter (· < y)).card := by
  refine Finset.card_lt_card ⟨fun z hz => ?_, fun hs => ?_⟩
  · simp only [Finset.mem_filter] at hz ⊢
    exact ⟨hz.1, hz.2.trans h⟩
  · have := hs (Finset.mem_filter.mpr ⟨hx, h⟩)
    simp at this

private theorem rk_iff {V : Finset ℝ} {x y : ℝ} (hy : y ∈ V) :
    (V.filter (· < x)).card ≤ (V.filter (· < y)).card ↔ x ≤ y := by
  refine ⟨fun h => ?_, rk_le⟩
  by_contra hxy
  exact absurd h (not_le.mpr (rk_lt hy (lt_of_not_ge hxy)))

private theorem length_ends (E : List Pair) :
    (E.flatMap fun e => [e.1, e.2]).length = 2 * E.length := by
  induction E with
  | nil => rfl
  | cons e E ih => simp only [List.flatMap_cons, List.length_append, ih]; simp; omega

private theorem complete_math {n K : ℕ} {E : List Pair} (hw : WellFormed (n, E, K))
    (hf : AchromaticNumberFeasible (n, E, K)) :
    ∃ (C : List Pair) (P : List ℕ) (L : List Row), check n K E C P L = true ∧
      C.length = E.length ∧ (∀ c ∈ C, c.1 < 2 * E.length + 1 ∧ c.2 < 2 * E.length + 1) ∧
      P.length ≤ 2 * E.length + 1 ∧ (∀ p ∈ P, p < 2 * E.length + 1) ∧
      L.length = 2 * E.length ∧
      ∀ z ∈ L, z.1 < n ∧ z.2.1 < 4 * E.length + 1 ∧ z.2.2 < 4 * E.length + 1 := by
  classical
  obtain ⟨⟨hnd, hE⟩, ⟨l, r, hlr, hadj⟩, hK⟩ := hw
  obtain ⟨q, hKq, coloring, -, hlt, hused, hprop, hcomp⟩ := hf
  dsimp only at hK hKq hlt hused hprop hcomp hE hnd
  let col : ℕ → ℕ := fun v => coloring.getD v 0
  -- Every color is used, so there are at most `n` of them.
  have hqn : q ≤ n := by
    have : Finset.range q ⊆ (Finset.range n).image col := by
      intro c hc
      obtain ⟨v, hv, hvc⟩ := hused c (Finset.mem_range.mp hc)
      exact Finset.mem_image.mpr ⟨v, Finset.mem_range.mpr hv, hvc⟩
    simpa using (Finset.card_le_card this).trans Finset.card_image_le
  -- With two colors or more, every color is on an edge.
  have hon {a : ℕ} (ha : a < q) (h2 : 2 ≤ q) :
      ∃ e ∈ E, col e.1 = a ∨ col e.2 = a := by
    obtain ⟨e, he, h | h⟩ := hcomp a ha (if a = 0 then 1 else 0) (by split_ifs <;> omega)
      (by split_ifs <;> omega)
    · exact ⟨e, he, Or.inl h.1⟩
    · exact ⟨e, he, Or.inr h.2⟩
  let C : List Pair := E.map fun e => (col e.1, col e.2)
  let P : List ℕ := if 2 ≤ q then List.range q else []
  let ends : List ℕ := E.flatMap fun e => [e.1, e.2]
  have hends {u : ℕ} (hu : u ∈ ends) : u < n := by
    simp only [ends, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hu
    obtain ⟨e, he, rfl | rfl⟩ := hu
    · exact (hE e he).1
    · exact (hE e he).2.1
  let lv : ℕ → ℝ := fun u => if h : u < n then l ⟨u, h⟩ else 0
  let rv : ℕ → ℝ := fun u => if h : u < n then r ⟨u, h⟩ else 0
  let V : Finset ℝ := (ends.map lv).toFinset ∪ (ends.map rv).toFinset
  let rk : ℝ → ℕ := fun t => (V.filter (· < t)).card
  have hlV {u : ℕ} (hu : u ∈ ends) : lv u ∈ V :=
    Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map_of_mem hu))
  have hrV {u : ℕ} (hu : u ∈ ends) : rv u ∈ V :=
    Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map_of_mem hu))
  have hVcard : V.card ≤ 4 * E.length := by
    have h₁ := Finset.card_union_le (ends.map lv).toFinset (ends.map rv).toFinset
    have h₂ := List.toFinset_card_le (ends.map lv)
    have h₃ := List.toFinset_card_le (ends.map rv)
    have h₄ : ends.length = 2 * E.length := length_ends E
    simp only [List.length_map] at h₂ h₃
    change ((ends.map lv).toFinset ∪ (ends.map rv).toFinset).card ≤ _
    omega
  let row : ℕ → Row := fun u => (u, rk (lv u), rk (rv u))
  let L : List Row := ends.map row
  have hcolq {v : ℕ} (hv : v < n) : col v < q := hlt v hv
  -- With two colors or more, every color sits on an edge end, so there are at most `2 |E|`.
  have hq2 (h2 : 2 ≤ q) : q ≤ 2 * E.length := by
    have : Finset.range q ⊆ (ends.map col).toFinset := by
      intro a ha
      obtain ⟨e, he, h⟩ := hon (Finset.mem_range.mp ha) h2
      simp only [List.mem_toFinset, List.mem_map]
      rcases h with h | h
      · exact ⟨e.1, List.mem_flatMap.mpr ⟨e, he, by simp⟩, h⟩
      · exact ⟨e.2, List.mem_flatMap.mpr ⟨e, he, by simp⟩, h⟩
    have h₁ := (Finset.card_le_card this).trans (List.toFinset_card_le _)
    simp only [Finset.card_range, List.length_map] at h₁
    exact h₁.trans (length_ends E).le
  have hsmall {v : ℕ} (hv : v < n) : col v < 2 * E.length + 1 := by
    have := hcolq hv
    by_cases h2 : 2 ≤ q
    · have := hq2 h2
      omega
    · omega
  refine ⟨C, P, L, ?_, by simp [C], ?_, ?_, ?_,
    by simp only [L, List.length_map]; exact length_ends E, ?_⟩
  · rw [check_iff]
    refine ⟨?_, hK, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- The edge colors form a GRAPH COLORING certificate with `n` colors.
      simp only [ok, C, List.length_map, beq_self_eq_true, Bool.true_and, Bool.and_eq_true,
        List.all_eq_true]
      refine ⟨⟨by cases n <;> simp, ?_⟩, ?_⟩
      · intro rec hrec
        rw [GraphColoring.Verification.recs_map] at hrec
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hrec
        obtain ⟨h₁, h₂, h₃, -⟩ := hE e he
        rw [GraphColoring.Verification.single_iff]
        exact ⟨h₁, h₂, (hcolq h₁).trans_le hqn, (hcolq h₂).trans_le hqn, h₃, hprop e he⟩
      · rw [GraphColoring.Verification.recs_map, GraphColoring.Verification.allPairs_iff,
          List.pairwise_map]
        refine hnd.imp_of_mem fun {e f} he hf hef => ?_
        rw [GraphColoring.Verification.pairOk_iff]
        refine ⟨fun h => hef (Prod.ext h.1 h.2), fun h => ?_, ?_, ?_, ?_, ?_⟩
        · exact (hE e he).2.2.2 (by rw [show (e.2, e.1) = f from Prod.ext h.2 h.1]; exact hf)
        all_goals intro h; dsimp only at h ⊢; rw [h]
    · by_cases h2 : 2 ≤ q
      · exact Or.inl (by simp [P, h2, hKq])
      · refine Or.inr ⟨by omega, ?_⟩
        obtain ⟨v, hv, -⟩ := hused 0 (by omega)
        omega
    · by_cases h2 : 2 ≤ q <;> simp [P, h2, List.nodup_range]
    · intro p hp
      by_cases h2 : 2 ≤ q
      · simp only [P, h2, ite_true, List.mem_range] at hp
        obtain ⟨e, he, h⟩ := hon hp h2
        simp only [uses, List.any_eq_true, Bool.or_eq_true, decide_eq_true_eq, C, List.mem_map]
        exact ⟨_, ⟨e, he, rfl⟩, h⟩
      · simp [P, h2] at hp
    · intro c hc d hd
      simp only [C, List.mem_map] at hc hd
      obtain ⟨e, he, rfl⟩ := hc
      obtain ⟨f, hf, rfl⟩ := hd
      have hj {a b : ℕ} (ha : a < n) (hb : b < n) : joined C (col a) (col b) = true := by
        simp only [joined, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true]
        by_cases hab : col a = col b
        · exact Or.inl hab
        · obtain ⟨g, hg, h⟩ := hcomp _ (hcolq ha) _ (hcolq hb) hab
          refine Or.inr ⟨_, List.mem_map.mpr ⟨g, hg, rfl⟩, ?_⟩
          simp only [joins, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
          rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
          · exact Or.inl ⟨h₁, h₂⟩
          · exact Or.inr ⟨h₁, h₂⟩
      simp only [linked, Bool.and_eq_true]
      exact ⟨⟨⟨hj (hE e he).1 (hE f hf).1, hj (hE e he).1 (hE f hf).2.1⟩,
        hj (hE e he).2.1 (hE f hf).1⟩, hj (hE e he).2.1 (hE f hf).2.1⟩
    · intro e he
      simp only [covers, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq, L, List.mem_map]
      have h₁ : e.1 ∈ ends := List.mem_flatMap.mpr ⟨e, he, by simp⟩
      have h₂ : e.2 ∈ ends := List.mem_flatMap.mpr ⟨e, he, by simp⟩
      exact ⟨⟨_, ⟨e.1, h₁, rfl⟩, rfl⟩, ⟨_, ⟨e.2, h₂, rfl⟩, rfl⟩⟩
    · intro z hz
      simp only [L, List.mem_map] at hz
      obtain ⟨u, hu, rfl⟩ := hz
      have hun := hends hu
      simp only [rowOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
        beq_iff_eq, Bool.not_eq_true', decide_eq_false_iff_not, not_lt]
      refine ⟨rk_le (V := V) (x := lv u) (y := rv u)
        (by simp only [lv, rv, hun, dite_true]; exact hlr _),
        fun y hy => ?_⟩
      simp only [L, List.mem_map] at hy
      obtain ⟨v, hv, rfl⟩ := hy
      have hvn := hends hv
      by_cases huv : u = v
      · exact Or.inl huv
      refine Or.inr ?_
      have hne : (⟨u, hun⟩ : Fin n) ≠ ⟨v, hvn⟩ := fun h => huv (Fin.mk.inj h)
      have hA := hadj _ _ hne
      rw [edgeGraph_adj hne, icc_meet (hlr _) (hlr _)] at hA
      rw [Bool.eq_iff_iff, any_joins]
      simp only [meets, row, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt,
        rk]
      rw [rk_iff (hrV hv), rk_iff (hrV hu)]
      simp only [lv, rv, hun, hvn, dite_true]
      exact hA.symm
  · intro c hc
    simp only [C, List.mem_map] at hc
    obtain ⟨e, he, rfl⟩ := hc
    exact ⟨hsmall (hE e he).1, hsmall (hE e he).2.1⟩
  · by_cases h2 : 2 ≤ q
    · simp only [P, h2, ite_true, List.length_range]
      have := hq2 h2
      omega
    · simp [P, h2]
  · intro p hp
    by_cases h2 : 2 ≤ q
    · simp only [P, h2, ite_true, List.mem_range] at hp
      have := hq2 h2
      omega
    · simp [P, h2] at hp
  · intro z hz
    simp only [L, List.mem_map] at hz
    obtain ⟨u, hu, rfl⟩ := hz
    have h₁ := Finset.card_filter_le V (· < lv u)
    have h₂ := Finset.card_filter_le V (· < rv u)
    exact ⟨hends hu, by simp only [row, rk]; omega, by simp only [row, rk]; omega⟩

/-! ### The check on bit strings -/

private abbrev Bits := List Bool

private def pairOf (b : Bits) : Pair := (decodeNat (firstFrame b), decodeNat (afterFrame b))

private def rowOf (b : Bits) : Row :=
  (decodeNat (firstFrame b), decodeNat (firstFrame (afterFrame b)),
    decodeNat (afterFrame (afterFrame b)))

-- The context is `delimit u ++ v` for two numbers `u` and `v`.
private def joinsRaw (c e : Bits) : Bool :=
  joins (decodeNat (firstFrame c)) (decodeNat (afterFrame c)) (pairOf e)

private def joinedRaw (C a b : Bits) : Bool :=
  decide (decodeNat a = decodeNat b) || anyF joinsRaw (delimit a ++ b) C

-- The context is `delimit c ++ C` for a color pair `c` and the color list `C`.
private def linkedRaw (c d : Bits) : Bool :=
  joinedRaw (afterFrame c) (firstFrame (firstFrame c)) (firstFrame d) &&
    joinedRaw (afterFrame c) (firstFrame (firstFrame c)) (afterFrame d) &&
    joinedRaw (afterFrame c) (afterFrame (firstFrame c)) (firstFrame d) &&
    joinedRaw (afterFrame c) (afterFrame (firstFrame c)) (afterFrame d)

private def linkedAllRaw (C c : Bits) : Bool := allF linkedRaw (delimit c ++ C) C

private def usesRaw (p c : Bits) : Bool :=
  decide (decodeNat (firstFrame c) = decodeNat p) || decide (decodeNat (afterFrame c) = decodeNat p)

private def usesAllRaw (C p : Bits) : Bool := anyF usesRaw p C

private def keyRaw (v x : Bits) : Bool := decide (decodeNat (firstFrame x) = decodeNat v)

private def coversRaw (L e : Bits) : Bool :=
  anyF keyRaw (firstFrame e) L && anyF keyRaw (afterFrame e) L

-- The context is `delimit E ++ x` for the edge list `E` and a row `x`.
private def pairRowsRaw (c y : Bits) : Bool :=
  decide ((rowOf (afterFrame c)).1 = (rowOf y).1) ||
    (meets (rowOf (afterFrame c)) (rowOf y) ==
      anyF joinsRaw (delimit (firstFrame (afterFrame c)) ++ firstFrame y) (firstFrame c))

-- The context is `delimit E ++ L`.
private def rowRaw (c x : Bits) : Bool :=
  !decide ((rowOf x).2.2 < (rowOf x).2.1) &&
    allF pairRowsRaw (delimit (firstFrame c) ++ x) (afterFrame c)

private def fields (N E K C P L : Bits) : Bool :=
  GraphColoring.Verification.gcCheck (delimit N ++ (delimit E ++ N)) C && !K.isEmpty &&
    (frameLt K (delimit [] ++ P) || decide (decodeNat K = decodeNat [true]) && !N.isEmpty) &&
    (bitDecode (α := List ℕ) P).any (fun l => decide l.Nodup) && allF usesAllRaw C P &&
    allF linkedAllRaw C C && allF coversRaw L E && allF rowRaw (delimit E ++ L) L

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := AchromaticNumberInstance) q.1).isSome && (bitDecode (α := Cert) q.2).isSome &&
    fields (firstFrame q.1) (firstFrame (afterFrame q.1)) (afterFrame (afterFrame q.1))
      (firstFrame q.2) (firstFrame (afterFrame q.2)) (afterFrame (afterFrame q.2))

/-! ### The check on bit strings agrees with the decoded check -/

private theorem nat_of {b : Bits} {a : ℕ} (h : bitDecode b = some a) : decodeNat b = a :=
  Option.some.inj h

private theorem pairOf_eq {b : Bits} {p : Pair} (h : bitDecode b = some p) : pairOf b = p := by
  obtain ⟨h₁, h₂⟩ := decode_pair_fields h
  exact Prod.ext (nat_of h₁) (nat_of h₂)

private theorem rowOf_eq {b : Bits} {x : Row} (h : bitDecode b = some x) : rowOf b = x := by
  obtain ⟨h₁, h₂⟩ := decode_pair_fields h
  obtain ⟨h₃, h₄⟩ := decode_pair_fields h₂
  exact Prod.ext (nat_of h₁) (Prod.ext (nat_of h₃) (nat_of h₄))

private theorem joinedRaw_eq {C a b : Bits} {cs : List Pair} (hC : bitDecode C = some cs) :
    joinedRaw C a b = joined cs (decodeNat a) (decodeNat b) := by
  unfold joinedRaw joined
  congr 1
  exact anyF_decode hC fun e p he => by
    simp only [joinsRaw, firstFrame_delimit, afterFrame_delimit, pairOf_eq he]

private theorem linkedAllRaw_eq {C c : Bits} {cs : List Pair} {cp : Pair}
    (hC : bitDecode C = some cs) (hc : bitDecode c = some cp) :
    linkedAllRaw C c = cs.all (linked cs cp) := by
  obtain ⟨h₁, h₂⟩ := decode_pair_fields hc
  refine allF_decode hC fun d dp hd => ?_
  obtain ⟨h₃, h₄⟩ := decode_pair_fields hd
  simp only [linkedRaw, firstFrame_delimit, afterFrame_delimit, joinedRaw_eq hC, nat_of h₁,
    nat_of h₂, nat_of h₃, nat_of h₄, linked]

private theorem usesAllRaw_eq {C p : Bits} {cs : List Pair} {a : ℕ}
    (hC : bitDecode C = some cs) (hp : bitDecode p = some a) : usesAllRaw C p = uses cs a := by
  refine anyF_decode hC fun c cp hc => ?_
  obtain ⟨h₁, h₂⟩ := decode_pair_fields hc
  simp only [usesRaw, nat_of h₁, nat_of h₂, nat_of hp]

private theorem coversRaw_eq {L e : Bits} {rows : List Row} {p : Pair}
    (hL : bitDecode L = some rows) (he : bitDecode e = some p) : coversRaw L e = covers rows p := by
  obtain ⟨h₁, h₂⟩ := decode_pair_fields he
  unfold coversRaw covers
  congr 1
  · exact anyF_decode hL fun x a hx => by
      simp only [keyRaw, nat_of h₁, nat_of (decode_pair_fields hx).1]
  · exact anyF_decode hL fun x a hx => by
      simp only [keyRaw, nat_of h₂, nat_of (decode_pair_fields hx).1]

private theorem rowRaw_eq {E L x : Bits} {es : List Pair} {rows : List Row} {a : Row}
    (hE : bitDecode E = some es) (hL : bitDecode L = some rows) (hx : bitDecode x = some a) :
    rowRaw (delimit E ++ L) x = rowOk es rows a := by
  simp only [rowRaw, rowOk, firstFrame_delimit, afterFrame_delimit, rowOf_eq hx]
  congr 1
  refine allF_decode hL fun y b hy => ?_
  have hj : anyF joinsRaw (delimit (firstFrame x) ++ firstFrame y) E = es.any (joins a.1 b.1) :=
    anyF_decode hE fun e p he => by
      simp only [joinsRaw, firstFrame_delimit, afterFrame_delimit, pairOf_eq he,
        nat_of (decode_pair_fields hx).1, nat_of (decode_pair_fields hy).1]
  simp only [pairRowsRaw, firstFrame_delimit, afterFrame_delimit, rowOf_eq hx, rowOf_eq hy, hj]

private theorem frameLt_cons {P : Bits} {ps : List ℕ} (hP : bitDecode P = some ps) (K : Bits) :
    frameLt K (delimit [] ++ P) = decide (decodeNat K < ps.length + 1) := by
  have h : bitDecode (α := List ℕ) (delimit [] ++ P) = some (0 :: ps) := by
    change (undelimitBlocks _).bind (List.mapM bitDecode) = _
    change (undelimitBlocks P).bind (List.mapM bitDecode) = _ at hP
    obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hP
    have hPe := blocks_decode_sound hb
    rw [hPe, show delimit [] ++ (bs.map delimit).flatten = ((([] : Bits) :: bs).map delimit).flatten
      from rfl, undelimitBlocks_flatten_delimit, Option.bind_some, List.mapM_cons, hm]
    rfl
  rw [frameLt_decode h]
  simp

private theorem verify_eq {x w : Bits} {n K : ℕ} {E C : List Pair} {P : List ℕ} {L : List Row}
    (hx : bitDecode x = some (n, E, K)) (hw : bitDecode w = some (C, P, L)) :
    verify (x, w) = check n K E C P L := by
  have hN := (decode_pair_fields hx).1
  have hE := (decode_pair_fields (decode_pair_fields hx).2).1
  have hK := (decode_pair_fields (decode_pair_fields hx).2).2
  have hC := (decode_pair_fields hw).1
  have hP := (decode_pair_fields (decode_pair_fields hw).2).1
  have hL := (decode_pair_fields (decode_pair_fields hw).2).2
  have empty_iff {b : Bits} {m : ℕ} (h : bitDecode b = some m) : b.isEmpty = decide (m = 0) := by
    rw [Bool.eq_iff_iff, List.isEmpty_iff, decide_eq_true_eq, ← nat_of h, decodeNat_eq_zero_iff]
  -- The GRAPH COLORING instance with `n` colors on the same edges.
  have hinst : bitDecode (α := GraphColoring.GraphColoringInstance)
      (delimit (firstFrame x) ++ (delimit (firstFrame (afterFrame x)) ++ firstFrame x)) =
        some (n, E, n) := by
    rw [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit,
      Option.bind_some, hN, Option.bind_some,
      Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit,
      Option.bind_some, hE, hN]
    rfl
  simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, fields, check,
    GraphColoring.Verification.gcCheck, hinst, hC, empty_iff hK, empty_iff hN, frameLt_cons hP,
    nat_of hK, show decodeNat [true] = 1 from rfl, hP, Option.any_some]
  rw [allF_decode hP fun _ _ h => usesAllRaw_eq hC h,
    allF_decode hC fun _ _ h => linkedAllRaw_eq hC h, allF_decode hE fun _ _ h => coversRaw_eq hL h,
    allF_decode hL fun _ _ h => rowRaw_eq hE hL h]

/-! ### Polynomial time -/

private theorem polyJoinsRaw : IsPolyTime fun s => joinsRaw (firstFrame s) (afterFrame s) := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  have u := f.comp f
  have v := f.comp g
  have e₁ := g.comp f
  have e₂ := g.comp g
  exact combine Bool.or (combine Bool.and (polyNatEq e₁ u) (polyNatEq e₂ v))
    (combine Bool.and (polyNatEq e₁ v) (polyNatEq e₂ u))

private theorem polyJoinedRaw {C a b : Bits → Bits} (hC : IsPolyTime C) (ha : IsPolyTime a)
    (hb : IsPolyTime b) : IsPolyTime fun s => joinedRaw (C s) (a s) (b s) :=
  combine Bool.or (polyNatEq ha hb) (polyAnyF polyJoinsRaw (polyPack ha hb) hC)

private theorem polyLinkedAllRaw :
    IsPolyTime fun s => linkedAllRaw (firstFrame s) (afterFrame s) := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  have hcs := f.comp g
  have c₁ := (f.comp f).comp f
  have c₂ := (f.comp f).comp g
  have hl : IsPolyTime fun s => linkedRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and (combine Bool.and
      (polyJoinedRaw hcs c₁ (g.comp f)) (polyJoinedRaw hcs c₁ (g.comp g)))
      (polyJoinedRaw hcs c₂ (g.comp f))) (polyJoinedRaw hcs c₂ (g.comp g))
  exact polyAllF hl (polyPack g f) f

private theorem polyUsesAllRaw : IsPolyTime fun s => usesAllRaw (firstFrame s) (afterFrame s) := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  have hu : IsPolyTime fun s => usesRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNatEq (g.comp f) f) (polyNatEq (g.comp g) f)
  exact polyAnyF hu g f

private theorem polyCoversRaw : IsPolyTime fun s => coversRaw (firstFrame s) (afterFrame s) := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  have hk : IsPolyTime fun s => keyRaw (firstFrame s) (afterFrame s) := polyNatEq (g.comp f) f
  exact combine Bool.and (polyAnyF hk (g.comp f) f) (polyAnyF hk (g.comp g) f)

private theorem polyRowRaw : IsPolyTime fun s => rowRaw (firstFrame s) (afterFrame s) := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  -- Fields of the row in the context and of the compared row.
  have x := f.comp g
  have x₁ := x.comp f
  have x₂ := (x.comp g).comp f
  have x₃ := (x.comp g).comp g
  have y₁ := g.comp f
  have y₂ := (g.comp g).comp f
  have y₃ := (g.comp g).comp g
  have hm := combine Bool.and (polyNotB (polyNatLt y₃ x₂)) (polyNotB (polyNatLt x₃ y₂))
  have hj := polyAnyF polyJoinsRaw (polyPack x₁ y₁) (f.comp f)
  have hp : IsPolyTime fun s => pairRowsRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNatEq x₁ y₁) (combine (· == ·) hm hj)
  exact combine Bool.and (polyNotB (polyNatLt y₃ y₂))
    (polyAllF hp (polyPack (f.comp f) g) (f.comp g))

private theorem polyFields {N E K C P L : Bits → Bits} (hn : IsPolyTime N) (he : IsPolyTime E)
    (hk : IsPolyTime K) (hc : IsPolyTime C) (hp : IsPolyTime P) (hl : IsPolyTime L) :
    IsPolyTime fun s => fields (N s) (E s) (K s) (C s) (P s) (L s) := by
  have graph := (StreamScan.polyPair (polyPack hn (polyPack he hn)) hc).comp
    GraphColoring.Verification.isPolyTime_gcCheck
  have bound := combine Bool.or (polyFrameLt hk (polyPack (polyConst []) hp))
    (combine Bool.and (polyNatEq hk (polyConst [true]))
      (polyNotB (hn.comp polyIsEmpty)))
  have head := combine Bool.and (combine Bool.and (combine Bool.and graph
    (polyNotB (hk.comp polyIsEmpty))) bound) (BanksWinner.polyNodupNat hp)
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and head
    (polyAllF polyUsesAllRaw hc hp)) (polyAllF polyLinkedAllRaw hc hc))
    (polyAllF polyCoversRaw hl he)) (polyAllF polyRowRaw (polyPack he hl) hl)

private theorem polyVerify : IsPolyTime verify := by
  have dN := polyDecodable_nat
  have dPairs := polyDecodable_list (polyDecodable_prod dN dN)
  have dInst : PolyDecodable AchromaticNumberInstance :=
    polyDecodable_prod dN (polyDecodable_prod dPairs dN)
  have dCert : PolyDecodable Cert := polyDecodable_prod dPairs (polyDecodable_prod
    (polyDecodable_list dN) (polyDecodable_list (polyDecodable_prod dN (polyDecodable_prod dN dN))))
  -- The pair `(x, w)` arrives framed; split it into its two bit strings.
  have hraw : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have px := polyFirstFrame.comp hraw
  have pw := polyAfterFrame.comp hraw
  have F := polyFirstFrame
  have A := polyAfterFrame
  have hcheck := polyFields (px.comp F) ((px.comp A).comp F) ((px.comp A).comp A) (pw.comp F)
    ((pw.comp A).comp F) ((pw.comp A).comp A)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw
    (combine Bool.and (combine Bool.and (dInst _ px) (dCert _ pw)) hcheck) fun ⟨u, v⟩ => ?_
  change verify (StreamScan.unframeBits (firstFrame (delimit (bitEncode u) ++ bitEncode v)),
    StreamScan.unframeBits (afterFrame (delimit (bitEncode u) ++ bitEncode v))) = _
  simp only [firstFrame_delimit, afterFrame_delimit, StreamScan.unframeBits_encode]

/-! ### The certificate is short -/

private theorem short {x : Bits} {n K : ℕ} {E : List Pair}
    (hx : bitDecode x = some (n, E, K)) {C : List Pair} {P : List ℕ} {L : List Row}
    (hc : C.length = E.length) (hc' : ∀ c ∈ C, c.1 < 2 * E.length + 1 ∧ c.2 < 2 * E.length + 1)
    (hp : P.length ≤ 2 * E.length + 1) (hp' : ∀ p ∈ P, p < 2 * E.length + 1)
    (hl : L.length = 2 * E.length)
    (hl' : ∀ z ∈ L, z.1 < n ∧ z.2.1 < 4 * E.length + 1 ∧ z.2.2 < 4 * E.length + 1) :
    (bitEncode (C, P, L)).length ≤ 512 * (x.length + 1) ^ 3 := by
  have hm := decoded_middle_list_length_le hx
  -- The vertex count has at most `|x| + 1` bits.
  have hn : n.size ≤ x.length + 1 := by
    obtain ⟨pre, rest, hxe, hpre, -⟩ := decoded_pair_parts hx
    have h₁ := Cslib.Complexity.FramedCNF.length_normalizeNat_le pre
    have h₂ : x.length = 2 * pre.length + 1 + rest.length := by
      rw [hxe, List.length_append, length_delimit]
    rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, nat_of hpre,
      BinaryNatEncoding.length_encodeNat] at h₁
    omega
  have hsize {a m : ℕ} (ha : a < m) : a.size ≤ m :=
    Nat.size_le.mpr (ha.trans Nat.lt_two_pow_self)
  have hC := GraphColoring.Verification.witness_length_le C _ hc'
  have hP := list_nat_encode_length_le P (2 * E.length + 1) fun a ha => hsize (hp' a ha)
  have hL : (bitEncode L).length ≤ L.length * (2 * (2 * (x.length + 1) + 3 * (4 * E.length + 1) + 2)
      + 1) := by
    -- One row `(v, a, b)` costs `2 (2 |v| + 1 + 2 |a| + 1 + |b|) + 1` bits.
    clear hl
    induction L with
    | nil => simp only [List.length_nil, Nat.zero_mul]; exact Nat.zero_le _
    | cons z L ih =>
      obtain ⟨hv, ha, hb⟩ := hl' z (List.mem_cons_self ..)
      have hrest := ih fun y hy => hl' y (List.mem_cons_of_mem _ hy)
      have h₁ := Nat.size_le_size hv.le
      have h₂ := hsize ha
      have h₃ := hsize hb
      change (delimit (delimit (bitEncode z.1) ++ (delimit (bitEncode z.2.1) ++ bitEncode z.2.2)) ++
        bitEncode L).length ≤ _
      simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
      rw [List.length_cons, Nat.add_mul, Nat.one_mul]
      omega
  change (delimit (bitEncode C) ++ (delimit (bitEncode P) ++ bitEncode L)).length ≤ _
  simp only [List.length_append, length_delimit]
  rw [hc] at hC
  rw [hl] at hL
  have h₁ : (bitEncode C).length ≤ x.length * (12 * x.length + 9) :=
    hC.trans (Nat.mul_le_mul hm (by omega))
  have h₂ : (bitEncode P).length ≤ (2 * x.length + 1) * (4 * x.length + 3) :=
    hP.trans (Nat.mul_le_mul (by omega) (by omega))
  have h₃ : (bitEncode L).length ≤ 2 * x.length * (28 * x.length + 19) :=
    hL.trans (Nat.mul_le_mul (by omega) (by omega))
  nlinarith [Nat.zero_le (x.length ^ 3)]

/-- **ACHROMATIC NUMBER OF INTERVAL GRAPHS belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem achromaticNumberIntervalGraphs_mem_NP :
    achromaticNumberIntervalGraphsDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 512 * (Polynomial.X + 1) ^ 3, verify, polyVerify, fun x => ?_⟩
  unfold achromaticNumberIntervalGraphsDec
  rcases hx : bitDecode (α := AchromaticNumberInstance) x with _ | ⟨n, E, K⟩
  · simp [verify, hx]
  simp only [decide_eq_true_eq]
  refine ⟨fun ⟨hwf, hfeas⟩ => ?_, fun ⟨cert, _, hcheck⟩ => ?_⟩
  · obtain ⟨C, P, L, hok, h₁, h₂, h₃, h₄, h₅, h₆⟩ := complete_math hwf hfeas
    have hlen := short hx h₁ h₂ h₃ h₄ h₅ h₆
    exact ⟨_, by simpa using hlen, (verify_eq hx (bitDecode_bitEncode (C, P, L))).trans hok⟩
  · rcases hcert : bitDecode (α := Cert) cert with _ | ⟨C, P, L⟩
    · simp [verify, hcert] at hcheck
    · exact sound ((verify_eq hx hcert).symm.trans hcheck)

end MetaMathlibExt.Complexity.NPComplete.AchromaticNumberIntervalGraphs
