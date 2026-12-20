/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SimpleMaxCutTwoIntervalDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Order.Interval.Set.Basic

/-!
# SIMPLE MAX CUT on 2-interval graphs belongs to NP

This module proves `simpleMaxCutTwoInterval_mem_NP`. The verifier and the proof are derived here.
-/

namespace MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutTwoInterval

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MaxCut (MaxCutInstance MaxCutFeasible)
open IntervalNumberAtMostK (IsMultipleIntervalGraph)
open GraphColoring.Verification (Rec recs single ok colorOf)
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

-- A certificate for an instance `(n, E, K)` is a triple `(D, C, L)`: a list `D` of crossing
-- edges of `E`, with the sides `0` or `1` of their two endpoints in `C` (in the format of the
-- GRAPH COLORING certificate `GraphColoring.Verification.ok` with two colors), and rows
-- `(v, a, b, c, d)` giving each edge endpoint `v` the two closed intervals `[a, b]` and `[c, d]`
-- with natural endpoints (`L`). Vertices that are no edge endpoint get no row.
private abbrev Edge := ℕ × ℕ

-- A vertex and its two intervals `[a, b]` and `[c, d]`.
private abbrev Row := ℕ × ℕ × ℕ × ℕ × ℕ

-- Crossing edges, their endpoint sides, vertex rows.
private abbrev Cert := List Edge × List Edge × List Row

/-! ### The decoded check -/

-- The edge `e` is `{u, v}`.
private def isEdge (u v : ℕ) (e : Edge) : Bool :=
  decide (e.1 = u) && decide (e.2 = v) || decide (e.1 = v) && decide (e.2 = u)

-- The closed intervals `[a, b]` and `[c, d]` meet.
private def hit (a b c d : ℕ) : Bool := !decide (d < a) && !decide (b < c)

private def lo (x : Row) (j : Fin 2) : ℕ := if j = 0 then x.2.1 else x.2.2.2.1

private def hi (x : Row) (j : Fin 2) : ℕ := if j = 0 then x.2.2.1 else x.2.2.2.2

-- Some interval of `x` meets some interval of `y`.
private def touch (x y : Row) : Bool :=
  hit x.2.1 x.2.2.1 y.2.1 y.2.2.1 || hit x.2.1 x.2.2.1 y.2.2.2.1 y.2.2.2.2 ||
    hit x.2.2.2.1 x.2.2.2.2 y.2.1 y.2.2.1 || hit x.2.2.2.1 x.2.2.2.2 y.2.2.2.1 y.2.2.2.2

private def rowFits (E : List Edge) (L : List Row) (x : Row) : Bool :=
  !decide (x.2.2.1 < x.2.1) && !decide (x.2.2.2.2 < x.2.2.2.1) &&
    L.all fun y => decide (y.1 = x.1) || (touch x y == E.any (isEdge x.1 y.1))

private def hasRow (L : List Row) (e : Edge) : Bool :=
  L.any (fun x => decide (x.1 = e.1)) && L.any (fun x => decide (x.1 = e.2))

private def check (n K : ℕ) (E D C : List Edge) (L : List Row) : Bool :=
  ok n n E E && ok n 2 D C &&
    D.all (fun d => E.any fun e => decide (e.1 = d.1) && decide (e.2 = d.2)) &&
    !decide (K = 0) && decide (K < D.length + 1) &&
    E.all (hasRow L) && L.all (rowFits E L)

private theorem check_iff (n K : ℕ) (E D C : List Edge) (L : List Row) :
    check n K E D C L = true ↔ ok n n E E = true ∧ ok n 2 D C = true ∧ D ⊆ E ∧ 0 < K ∧
      K ≤ D.length ∧ (∀ e ∈ E, hasRow L e = true) ∧ ∀ x ∈ L, rowFits E L x = true := by
  have hsub : (∀ d ∈ D, (E.any fun e => decide (e.1 = d.1) && decide (e.2 = d.2)) = true) ↔
      D ⊆ E := by
    simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · intro h d hd
      obtain ⟨e, he, h₁, h₂⟩ := h d hd
      rwa [← Prod.ext h₁ h₂]
    · intro h d hd
      exact ⟨d, h hd, rfl, rfl⟩
  simp only [check, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq, List.all_eq_true, Nat.lt_succ_iff, and_assoc, Nat.pos_iff_ne_zero, hsub]

private theorem isEdge_any (E : List Edge) (u v : ℕ) :
    E.any (isEdge u v) = true ↔ (u, v) ∈ E ∨ (v, u) ∈ E := by
  simp only [List.any_eq_true, isEdge, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨e, he, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩
    · exact Or.inl (by rwa [show e = (u, v) from Prod.ext h₁ h₂] at he)
    · exact Or.inr (by rwa [show e = (v, u) from Prod.ext h₁ h₂] at he)
  · rintro (h | h)
    · exact ⟨_, h, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨_, h, Or.inr ⟨rfl, rfl⟩⟩

private theorem touch_iff (x y : Row) :
    touch x y = true ↔ ∃ j k, lo x j ≤ hi y k ∧ lo y k ≤ hi x j := by
  simp only [touch, hit, Fin.exists_fin_two, lo, hi, Bool.or_eq_true, Bool.and_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, not_lt]
  simp only [Fin.isValue, ite_true, show ((1 : Fin 2) = 0) = False from by decide, ite_false]
  tauto

/-! ### Soundness -/

private theorem wellFormed_of_ok {n K : ℕ} {E : List Edge} (h : ok n n E E = true) :
    MaxCut.WellFormed (n, E, K) := by
  obtain ⟨h₁, h₂⟩ := (GraphColoring.Verification.sound h).1
  exact ⟨h₁, h₂⟩

private theorem cut_sound {n K : ℕ} {E D C : List Edge}
    (hD : ok n 2 D C = true) (hsub : D ⊆ E) (hK : K ≤ D.length) : MaxCutFeasible (n, E, K) := by
  have hD' := hD
  simp only [ok, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hD'
  obtain ⟨⟨⟨hlen, -⟩, hs⟩, hp⟩ := hD'
  have hnd : D.Nodup := (GraphColoring.Verification.sound hD).1.1
  let side : ℕ → ℕ := colorOf (recs D C)
  refine ⟨(Finset.range n).filter (fun v => side v = 1), fun v hv => ?_,
    E.filter (fun e => decide (e ∈ D)), List.filter_sublist, ?_, fun e he => ?_⟩
  · exact Finset.mem_range.mp (Finset.mem_filter.mp hv).1
  · refine hK.trans (hnd.length_le_of_subset fun d hd => ?_)
    exact List.mem_filter.mpr ⟨hsub hd, decide_eq_true hd⟩
  · have heD : e ∈ D := of_decide_eq_true (List.mem_filter.mp he).2
    obtain ⟨r, hr, h₁, h₂⟩ := GraphColoring.Verification.mem_es hlen heD
    obtain ⟨hu, hv, ha, hb, -, hab⟩ := (GraphColoring.Verification.single_iff n 2 r).1 (hs r hr)
    obtain ⟨hcu, hcv⟩ := GraphColoring.Verification.colorOf_rec hs hp hr
    simp only [Finset.mem_filter, Finset.mem_range, side, ← h₁, ← h₂, hcu, hcv, hu, hv,
      true_and]
    omega

-- Every row ends below `far L`.
private def far (L : List Row) : ℕ := (L.map fun x => x.2.2.1 + x.2.2.2.2).sum + 1

private theorem lt_far {L : List Row} {x : Row} (hx : x ∈ L) :
    x.2.2.1 < far L ∧ x.2.2.2.2 < far L := by
  have := List.le_sum_of_mem (List.mem_map_of_mem (f := fun x : Row => x.2.2.1 + x.2.2.2.2) hx)
  unfold far
  omega

-- The row of `v` if it has one, else the point `far L + v` twice.
private def model (L : List Row) (v : ℕ) : Row :=
  (L.find? fun x => decide (x.1 = v)).getD (v, far L + v, far L + v, far L + v, far L + v)

private theorem union_meet {a b c d : Fin 2 → ℝ} (hab : ∀ j, a j ≤ b j) (hcd : ∀ j, c j ≤ d j) :
    ((⋃ j, Set.Icc (a j) (b j)) ∩ (⋃ k, Set.Icc (c k) (d k))).Nonempty ↔
      ∃ j k, a j ≤ d k ∧ c k ≤ b j := by
  constructor
  · rintro ⟨x, hx, hy⟩
    simp only [Set.mem_iUnion, Set.mem_Icc] at hx hy
    obtain ⟨j, h₁, h₂⟩ := hx
    obtain ⟨k, h₃, h₄⟩ := hy
    exact ⟨j, k, h₁.trans h₄, h₃.trans h₂⟩
  · rintro ⟨j, k, h₁, h₂⟩
    refine ⟨max (a j) (c k), ?_, ?_⟩ <;> simp only [Set.mem_iUnion, Set.mem_Icc]
    · exact ⟨j, le_max_left _ _, max_le (hab j) h₂⟩
    · exact ⟨k, le_max_right _ _, max_le h₁ (hcd k)⟩

private theorem two_interval_of_rows {n : ℕ} {E : List Edge} {L : List Row}
    (hc : ∀ e ∈ E, hasRow L e = true) (hr : ∀ x ∈ L, rowFits E L x = true) :
    IsMultipleIntervalGraph 2 (Cslib.Complexity.Karp.edgeGraph n E) := by
  have hfit (x : Row) (hx : x ∈ L) : (∀ j, lo x j ≤ hi x j) ∧ ∀ y ∈ L, y.1 ≠ x.1 →
      (touch x y = true ↔ (x.1, y.1) ∈ E ∨ (y.1, x.1) ∈ E) := by
    have h := hr x hx
    simp only [rowFits, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt,
      List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨h₁, h₂⟩, h₃⟩ := h
    refine ⟨fun j => ?_, fun y hy hne => ?_⟩
    · by_cases hj : j = 0 <;> simp [lo, hi, hj, h₁, h₂]
    · rw [← isEdge_any]
      rcases h₃ y hy with h | h
      · exact absurd h hne
      · rw [h]
  -- A vertex without a row is no edge endpoint.
  have hlone (v : ℕ) (hfv : L.find? (fun x => decide (x.1 = v)) = none) (w : ℕ) :
      ¬ ((v, w) ∈ E ∨ (w, v) ∈ E) := by
    have hno (e : Edge) (he : e ∈ E) (h : e.1 = v ∨ e.2 = v) : False := by
      have := hc e he
      simp only [hasRow, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at this
      rcases h with rfl | rfl
      · obtain ⟨x, hx, hxv⟩ := this.1
        exact List.find?_eq_none.mp hfv x hx (decide_eq_true hxv)
      · obtain ⟨x, hx, hxv⟩ := this.2
        exact List.find?_eq_none.mp hfv x hx (decide_eq_true hxv)
    rintro (h | h)
    · exact hno _ h (Or.inl rfl)
    · exact hno _ h (Or.inr rfl)
  have hsome {v : ℕ} {x : Row} (h : L.find? (fun x => decide (x.1 = v)) = some x) :
      x ∈ L ∧ x.1 = v ∧ model L v = x :=
    ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h, by simp [model, h]⟩
  have hpoint {v : ℕ} (h : L.find? (fun x => decide (x.1 = v)) = none) :
      model L v = (v, far L + v, far L + v, far L + v, far L + v) := by
    simp [model, h]
  have hlohi (v : ℕ) (j : Fin 2) : lo (model L v) j ≤ hi (model L v) j := by
    cases h : L.find? (fun x => decide (x.1 = v)) with
    | none => rw [hpoint h]; by_cases hj : j = 0 <;> simp [lo, hi, hj]
    | some x => rw [(hsome h).2.2]; exact (hfit x (hsome h).1).1 j
  refine ⟨fun v j => (lo (model L v) j : ℝ), fun v j => (hi (model L v) j : ℝ),
    fun v j => Nat.cast_le.mpr (hlohi v j), fun u v huv => ?_⟩
  have hne : (u : ℕ) ≠ v := fun h => huv (Fin.ext h)
  simp only [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, ne_eq, huv,
    not_false_eq_true, true_and]
  rw [union_meet (fun j => Nat.cast_le.mpr (hlohi u j)) (fun j => Nat.cast_le.mpr (hlohi v j))]
  simp only [Nat.cast_le]
  rw [← touch_iff]
  cases hfu : L.find? (fun x => decide (x.1 = (u : ℕ))) with
  | none =>
    refine iff_of_false (hlone u hfu v) ?_
    rw [touch_iff, hpoint hfu]
    rintro ⟨j, k, h₁, h₂⟩
    cases hfv : L.find? (fun x => decide (x.1 = (v : ℕ))) with
    | none =>
      rw [hpoint hfv] at h₁ h₂
      by_cases hj : j = 0 <;> by_cases hk : k = 0 <;> simp [lo, hi, hj, hk] at h₁ h₂ <;> omega
    | some y =>
      obtain ⟨hy, -, hm⟩ := hsome hfv
      rw [hm] at h₁
      have := lt_far hy
      by_cases hj : j = 0 <;> by_cases hk : k = 0 <;> simp [lo, hi, hj, hk] at h₁ <;> omega
  | some x =>
    obtain ⟨hx, hxu, hmx⟩ := hsome hfu
    cases hfv : L.find? (fun x => decide (x.1 = (v : ℕ))) with
    | none =>
      refine iff_of_false (fun h => hlone v hfv u h.symm) ?_
      rw [touch_iff, hpoint hfv, hmx]
      rintro ⟨j, k, h₁, h₂⟩
      have := lt_far hx
      by_cases hj : j = 0 <;> by_cases hk : k = 0 <;> simp [lo, hi, hj, hk] at h₂ <;> omega
    | some y =>
      obtain ⟨hy, hyv, hmy⟩ := hsome hfv
      rw [hmx, hmy]
      have := (hfit x hx).2 y hy (by rw [hxu, hyv]; exact fun h => hne h.symm)
      rw [hxu, hyv] at this
      exact this.symm

private theorem sound {n K : ℕ} {E D C : List Edge} {L : List Row}
    (h : check n K E D C L = true) :
    WellFormed (n, E, K) ∧ SimpleMaxCutTwoIntervalFeasible (n, E, K) := by
  obtain ⟨hE, hD, hsub, hK, hKD, hc, hr⟩ := (check_iff n K E D C L).1 h
  have hw := wellFormed_of_ok (K := K) hE
  have hKE : K ≤ E.length :=
    hKD.trans ((GraphColoring.Verification.sound hD).1.1.length_le_of_subset hsub)
  exact ⟨⟨hw, two_interval_of_rows hc hr, hK, hKE⟩, cut_sound hD hsub hKD⟩

/-! ### Completeness -/

-- Coloring the endpoints of a simple edge list by a proper map gives a GRAPH COLORING
-- certificate.
private theorem ok_map {n K : ℕ} {E : List Edge} (hnd : E.Nodup)
    (hE : ∀ e ∈ E, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ E) (g : ℕ → ℕ)
    (hg : ∀ v < n, g v < K) (hp : ∀ e ∈ E, g e.1 ≠ g e.2) (hK : n = 0 ∨ K ≠ 0) :
    ok n K E (E.map fun e => (g e.1, g e.2)) = true := by
  simp only [ok, List.length_map, beq_self_eq_true, Bool.true_and, Bool.and_eq_true,
    List.all_eq_true, GraphColoring.Verification.recs_map]
  refine ⟨⟨by rcases hK with h | h <;> simp [h], fun r hr => ?_⟩, ?_⟩
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr
    obtain ⟨h₁, h₂, h₃, -⟩ := hE e he
    exact (GraphColoring.Verification.single_iff n K _).2
      ⟨h₁, h₂, hg _ h₁, hg _ h₂, h₃, hp e he⟩
  · rw [GraphColoring.Verification.allPairs_iff, List.pairwise_map]
    refine hnd.imp_of_mem fun {e f} he hf hef => ?_
    rw [GraphColoring.Verification.pairOk_iff]
    refine ⟨fun h => hef (Prod.ext h.1 h.2), fun h => (hE e he).2.2.2 ?_, ?_, ?_, ?_, ?_⟩
    · rwa [show (e.2, e.1) = f from Prod.ext h.2 h.1]
    all_goals intro h; dsimp only at h ⊢; rw [h]

private theorem flatMap_pairs_length (E : List Edge) :
    (E.flatMap fun e => [e.1, e.2]).length = 2 * E.length := by
  simp only [List.length_flatMap, List.length_cons, List.length_nil, List.map_const',
    List.sum_replicate, smul_eq_mul]
  omega

private theorem complete_math {n K : ℕ} {E : List Edge} (hw : WellFormed (n, E, K))
    (hf : SimpleMaxCutTwoIntervalFeasible (n, E, K)) :
    ∃ (D C : List Edge) (R : List Row), check n K E D C R = true ∧
      D.length ≤ E.length ∧ (∀ d ∈ D, d.1 < n ∧ d.2 < n) ∧ C.length = D.length ∧
      (∀ c ∈ C, c.1 < 2 ∧ c.2 < 2) ∧ R.length = 2 * E.length ∧
      ∀ z ∈ R, z.1 < n ∧ z.2.1 < 8 * E.length + 1 ∧ z.2.2.1 < 8 * E.length + 1 ∧
        z.2.2.2.1 < 8 * E.length + 1 ∧ z.2.2.2.2 < 8 * E.length + 1 := by
  classical
  obtain ⟨⟨hnd, hE⟩, hint, hK1, hKE⟩ := hw
  obtain ⟨l, r, hlr, hadj⟩ := hint
  obtain ⟨S, -, cut, hsub, hKc, hcross⟩ := hf
  dsimp only at hnd hE hK1 hKE hKc
  -- The side of a vertex.
  let side : ℕ → ℕ := fun v => if v ∈ S then 1 else 0
  have hcnd : cut.Nodup := hsub.nodup hnd
  have hcE : ∀ e ∈ cut, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ cut := fun e he =>
    let h := hE e (hsub.subset he)
    ⟨h.1, h.2.1, h.2.2.1, fun h' => h.2.2.2 (hsub.subset h')⟩
  -- The model, read on natural vertex numbers.
  let support : List ℕ := E.flatMap fun e => [e.1, e.2]
  have hsupp {u : ℕ} (hu : u ∈ support) : u < n := by
    obtain ⟨e, he, hue⟩ := List.mem_flatMap.mp hu
    rcases List.mem_pair.mp hue with rfl | rfl
    exacts [(hE e he).1, (hE e he).2.1]
  let lv : ℕ → Fin 2 → ℝ := fun u j => if h : u < n then l ⟨u, h⟩ j else 0
  let rv : ℕ → Fin 2 → ℝ := fun u j => if h : u < n then r ⟨u, h⟩ j else 0
  let vals : List ℝ := support.flatMap fun u => [lv u 0, rv u 0, lv u 1, rv u 1]
  let V : Finset ℝ := vals.toFinset
  let pos : ℝ → ℕ := fun t => if h : t ∈ V then ((V.orderIsoOfFin rfl).symm ⟨t, h⟩ : ℕ) else 0
  have pos_le_iff {t s : ℝ} (ht : t ∈ V) (hs : s ∈ V) : pos t ≤ pos s ↔ t ≤ s := by
    simp only [pos, ht, hs, dite_true]
    rw [← Fin.le_iff_val_le_val, OrderIso.le_iff_le, Subtype.mk_le_mk]
  have pos_lt (t : ℝ) : pos t < V.card + 1 := by
    simp only [pos]
    split
    · exact Nat.lt_succ_of_lt (Fin.isLt _)
    · omega
  have hVcard : V.card ≤ 8 * E.length := by
    have h₁ := List.toFinset_card_le vals
    have h₂ : vals.length = 4 * support.length := by
      simp only [vals, List.length_flatMap, List.length_cons, List.length_nil]
      clear * -
      induction support with
      | nil => rfl
      | cons u us ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons]; ring
    have h₃ : support.length = 2 * E.length := flatMap_pairs_length E
    change vals.toFinset.card ≤ _
    omega
  have hmem {u : ℕ} (hu : u ∈ support) (j : Fin 2) : lv u j ∈ V ∧ rv u j ∈ V := by
    have h (t : ℝ) (ht : t ∈ [lv u 0, rv u 0, lv u 1, rv u 1]) : t ∈ V :=
      List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨u, hu, ht⟩)
    fin_cases j
    · exact ⟨h _ (by simp), h _ (by simp)⟩
    · exact ⟨h _ (by simp), h _ (by simp)⟩
  let row : ℕ → Row := fun u => (u, pos (lv u 0), pos (rv u 0), pos (lv u 1), pos (rv u 1))
  have hlo (u : ℕ) (j : Fin 2) : lo (row u) j = pos (lv u j) := by fin_cases j <;> rfl
  have hhi (u : ℕ) (j : Fin 2) : hi (row u) j = pos (rv u j) := by fin_cases j <;> rfl
  let R : List Row := support.map row
  refine ⟨cut, cut.map fun e => (side e.1, side e.2), R, ?_, hsub.length_le,
    fun d hd => ⟨(hcE d hd).1, (hcE d hd).2.1⟩, by simp, ?_, ?_, ?_⟩
  · rw [check_iff]
    refine ⟨?_, ?_, hsub.subset, by omega, hKc, ?_, ?_⟩
    · have h := ok_map hnd hE id (fun v hv => hv) (fun e he => (hE e he).2.2.1)
        (by omega)
      simpa using h
    · refine ok_map hcnd hcE side (fun v _ => by simp only [side]; split <;> omega)
        (fun e he => ?_) (Or.inr (by decide))
      rcases hcross e he with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> simp [side, h₁, h₂]
    · intro e he
      simp only [hasRow, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq, R,
        List.mem_map]
      exact ⟨⟨_, ⟨e.1, List.mem_flatMap.mpr ⟨e, he, by simp⟩, rfl⟩, rfl⟩,
        ⟨_, ⟨e.2, List.mem_flatMap.mpr ⟨e, he, by simp⟩, rfl⟩, rfl⟩⟩
    · intro x hx
      simp only [R, List.mem_map] at hx
      obtain ⟨u, hu, rfl⟩ := hx
      have hun := hsupp hu
      have hord (j : Fin 2) : lo (row u) j ≤ hi (row u) j := by
        rw [hlo, hhi, pos_le_iff (hmem hu j).1 (hmem hu j).2]
        simp only [lv, rv, hun, dite_true]
        exact hlr _ _
      simp only [rowFits, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt,
        List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
      refine ⟨⟨hord 0, hord 1⟩, fun y hy => ?_⟩
      simp only [R, List.mem_map] at hy
      obtain ⟨v, hv, rfl⟩ := hy
      have hvn := hsupp hv
      by_cases huv : v = u
      · left; exact huv
      refine Or.inr ?_
      have hne : (⟨u, hun⟩ : Fin n) ≠ ⟨v, hvn⟩ := fun h => huv (Fin.mk.inj h).symm
      have hA := hadj _ _ hne
      simp only [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, ne_eq, hne,
        not_false_eq_true, true_and] at hA
      rw [union_meet (hlr _) (hlr _)] at hA
      rw [Bool.eq_iff_iff, isEdge_any, touch_iff]
      change _ ↔ (u, v) ∈ E ∨ (v, u) ∈ E
      rw [hA]
      refine exists_congr fun j => exists_congr fun k => ?_
      rw [hlo, hhi, hlo, hhi, pos_le_iff (hmem hu j).1 (hmem hv k).2,
        pos_le_iff (hmem hv k).1 (hmem hu j).2]
      simp only [lv, rv, hun, hvn, dite_true]
  · intro c hc
    simp only [List.mem_map] at hc
    obtain ⟨e, -, rfl⟩ := hc
    constructor <;> (simp only [side]; split <;> omega)
  · simp only [R, List.length_map]
    exact flatMap_pairs_length E
  · intro z hz
    simp only [R, List.mem_map] at hz
    obtain ⟨u, hu, rfl⟩ := hz
    have := pos_lt (lv u 0)
    have := pos_lt (rv u 0)
    have := pos_lt (lv u 1)
    have := pos_lt (rv u 1)
    exact ⟨hsupp hu, by simp only [row]; omega, by simp only [row]; omega,
      by simp only [row]; omega, by simp only [row]; omega⟩

/-! ### The check on bit strings -/

private abbrev Bits := List Bool

private def edgeOf (b : Bits) : Edge := (decodeNat (firstFrame b), decodeNat (afterFrame b))

-- The bit strings after the first `1`, `2` and `3` frames of a row.
private def tail₁ (b : Bits) : Bits := afterFrame b
private def tail₂ (b : Bits) : Bits := afterFrame (afterFrame b)
private def tail₃ (b : Bits) : Bits := afterFrame (afterFrame (afterFrame b))

private def rowOf (b : Bits) : Row :=
  (decodeNat (firstFrame b), decodeNat (firstFrame (tail₁ b)), decodeNat (firstFrame (tail₂ b)),
    decodeNat (firstFrame (tail₃ b)), decodeNat (afterFrame (tail₃ b)))

-- With context `d`: the edge `e` equals the edge `d`.
private def sameRaw (d e : Bits) : Bool :=
  decide ((edgeOf e).1 = (edgeOf d).1) && decide ((edgeOf e).2 = (edgeOf d).2)

-- With context `delimit u ++ v`: the edge `e` is `{u, v}`.
private def isEdgeRaw (c e : Bits) : Bool :=
  isEdge (decodeNat (firstFrame c)) (decodeNat (afterFrame c)) (edgeOf e)

-- With context `E`: the edge `d` is listed in `E`.
private def inRaw (E d : Bits) : Bool := anyF sameRaw d E

private def keyRaw (v x : Bits) : Bool := decide ((rowOf x).1 = decodeNat v)

private def hasRowRaw (L e : Bits) : Bool :=
  anyF keyRaw (firstFrame e) L && anyF keyRaw (afterFrame e) L

-- With context `delimit E ++ x`: the row `y` against the row `x`.
private def pairFitsRaw (c y : Bits) : Bool :=
  decide ((rowOf y).1 = (rowOf (afterFrame c)).1) ||
    (touch (rowOf (afterFrame c)) (rowOf y) ==
      anyF isEdgeRaw (delimit (firstFrame (afterFrame c)) ++ firstFrame y) (firstFrame c))

-- With context `delimit E ++ L`.
private def rowFitsRaw (c x : Bits) : Bool :=
  !decide ((rowOf x).2.2.1 < (rowOf x).2.1) && !decide ((rowOf x).2.2.2.2 < (rowOf x).2.2.2.1) &&
    allF pairFitsRaw (delimit (firstFrame c) ++ x) (afterFrame c)

private def checkRaw (N E K D C L : Bits) : Bool :=
  GraphColoring.Verification.gcCheck (delimit N ++ (delimit E ++ N)) E &&
    GraphColoring.Verification.gcCheck (delimit N ++ (delimit D ++ bitEncode (2 : ℕ))) C &&
    allF inRaw E D && !K.isEmpty && frameLt K (delimit [] ++ D) && allF hasRowRaw L E &&
    allF rowFitsRaw (delimit E ++ L) L

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := MaxCutInstance) q.1).isSome && (bitDecode (α := Cert) q.2).isSome &&
    checkRaw (firstFrame q.1) (firstFrame (afterFrame q.1)) (afterFrame (afterFrame q.1))
      (firstFrame q.2) (firstFrame (afterFrame q.2)) (afterFrame (afterFrame q.2))

/-! ### Reading the bit-string check on decoded data -/

private theorem decodeNat_of {b : Bits} {a : ℕ} (h : bitDecode b = some a) : decodeNat b = a :=
  Option.some.inj h

private theorem edgeOf_of {b : Bits} {e : Edge} (h : bitDecode b = some e) : edgeOf b = e :=
  Prod.ext (decodeNat_of (decode_pair_fields h).1) (decodeNat_of (decode_pair_fields h).2)

private theorem rowOf_of {b : Bits} {x : Row} (h : bitDecode b = some x) : rowOf b = x := by
  have h₁ := decode_pair_fields h
  have h₂ := decode_pair_fields h₁.2
  have h₃ := decode_pair_fields h₂.2
  have h₄ := decode_pair_fields h₃.2
  simp only [rowOf, tail₁, tail₂, tail₃, decodeNat_of h₁.1, decodeNat_of h₂.1, decodeNat_of h₃.1,
    decodeNat_of h₄.1, decodeNat_of h₄.2]

private theorem inRaw_of {E d : Bits} {es : List Edge} {de : Edge} (hE : bitDecode E = some es)
    (hd : bitDecode d = some de) :
    inRaw E d = es.any fun e => decide (e.1 = de.1) && decide (e.2 = de.2) :=
  anyF_decode hE fun e p he => by simp only [sameRaw, edgeOf_of he, edgeOf_of hd]

private theorem hasRowRaw_of {L e : Bits} {rows : List Row} {p : Edge}
    (hL : bitDecode L = some rows) (he : bitDecode e = some p) :
    hasRowRaw L e = hasRow rows p := by
  have h := decode_pair_fields he
  have h₁ : anyF keyRaw (firstFrame e) L = rows.any fun x => decide (x.1 = p.1) :=
    anyF_decode hL fun x a hx => by simp only [keyRaw, rowOf_of hx, decodeNat_of h.1]
  have h₂ : anyF keyRaw (afterFrame e) L = rows.any fun x => decide (x.1 = p.2) :=
    anyF_decode hL fun x a hx => by simp only [keyRaw, rowOf_of hx, decodeNat_of h.2]
  simp only [hasRowRaw, hasRow, h₁, h₂]

private theorem rowFitsRaw_of {E L x : Bits} {es : List Edge} {rows : List Row} {a : Row}
    (hE : bitDecode E = some es) (hL : bitDecode L = some rows) (hx : bitDecode x = some a) :
    rowFitsRaw (delimit E ++ L) x = rowFits es rows a := by
  have hk := (decode_pair_fields hx).1
  simp only [rowFitsRaw, rowFits, firstFrame_delimit, afterFrame_delimit, rowOf_of hx]
  congr 1
  refine allF_decode hL fun y b hy => ?_
  have hyk := (decode_pair_fields hy).1
  have hany : anyF isEdgeRaw (delimit (firstFrame x) ++ firstFrame y) E = es.any (isEdge a.1 b.1) :=
    anyF_decode hE fun e p he => by
      simp only [isEdgeRaw, firstFrame_delimit, afterFrame_delimit, edgeOf_of he,
        decodeNat_of hk, decodeNat_of hyk]
  simp only [pairFitsRaw, firstFrame_delimit, afterFrame_delimit, rowOf_of hx, rowOf_of hy, hany]

-- `delimit [] ++ P` decodes, as a list of numbers, to one more entry than `P` has.
private theorem frameLt_pad {α : Type} [BitstringEncoding α] {P : Bits} {ps : List α}
    (hP : bitDecode P = some ps) (K : Bits) :
    frameLt K (delimit [] ++ P) = decide (decodeNat K < ps.length + 1) := by
  change (undelimitBlocks P).bind (List.mapM bitDecode) = _ at hP
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hP
  have hlen : bs.length = ps.length := by
    clear hb hP
    induction bs generalizing ps with
    | nil => simp at hm; simp [hm]
    | cons b bs ih =>
      rw [List.mapM_cons] at hm
      obtain ⟨y, -, hm⟩ := Option.bind_eq_some_iff.mp hm
      obtain ⟨ys, hys, hm⟩ := Option.bind_eq_some_iff.mp hm
      simp only [Option.pure_def, Option.some.injEq] at hm
      subst hm
      simp [ih hys]
  have hpad : delimit [] ++ P = ((([] : Bits) :: bs).map delimit).flatten := by
    rw [blocks_decode_sound hb]
    rfl
  simp only [frameLt, hpad, undelimitBlocks_flatten_delimit, List.length_cons, hlen]

private theorem verify_eq {x w : Bits} {n K : ℕ} {E D C : List Edge} {L : List Row}
    (hx : bitDecode x = some (n, E, K)) (hw : bitDecode w = some (D, C, L)) :
    verify (x, w) = check n K E D C L := by
  obtain ⟨hN, hEK⟩ := decode_pair_fields hx
  obtain ⟨hE, hK⟩ := decode_pair_fields hEK
  obtain ⟨hD, hCL⟩ := decode_pair_fields hw
  obtain ⟨hC, hL⟩ := decode_pair_fields hCL
  -- The two GRAPH COLORING instances.
  have g₁ : bitDecode (α := GraphColoring.GraphColoringInstance)
      (delimit (firstFrame x) ++ (delimit (firstFrame (afterFrame x)) ++ firstFrame x)) =
        some (n, E, n) := by
    simp only [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit,
      hN, hE, Option.bind_some, Option.map_some]
  have g₂ : bitDecode (α := GraphColoring.GraphColoringInstance)
      (delimit (firstFrame x) ++ (delimit (firstFrame w) ++ bitEncode (2 : ℕ))) =
        some (n, D, 2) := by
    simp only [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit,
      hN, hD, bitDecode_bitEncode, Option.bind_some, Option.map_some]
  have hKe : (afterFrame (afterFrame x)).isEmpty = decide (K = 0) := by
    rw [Bool.eq_iff_iff, List.isEmpty_iff, decide_eq_true_eq, ← decodeNat_of hK,
      decodeNat_eq_zero_iff]
  simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, checkRaw, check,
    GraphColoring.Verification.gcCheck, g₁, g₂, hE, hC, hKe, frameLt_pad hD, decodeNat_of hK]
  rw [allF_decode hD fun _ _ h => inRaw_of hE h, allF_decode hE fun _ _ h => hasRowRaw_of hL h,
    allF_decode hL fun _ _ h => rowFitsRaw_of hE hL h]

/-! ### Polynomial time -/

-- The five fields of a row given by a polynomial-time map.
private theorem polyRowFields {b : Bits → Bits} (hb : IsPolyTime b) :
    IsPolyTime (fun s => firstFrame (b s)) ∧ IsPolyTime (fun s => firstFrame (tail₁ (b s))) ∧
      IsPolyTime (fun s => firstFrame (tail₂ (b s))) ∧
      IsPolyTime (fun s => firstFrame (tail₃ (b s))) ∧
      IsPolyTime (fun s => afterFrame (tail₃ (b s))) := by
  have t₁ := hb.comp polyAfterFrame
  have t₂ := t₁.comp polyAfterFrame
  have t₃ := t₂.comp polyAfterFrame
  exact ⟨hb.comp polyFirstFrame, t₁.comp polyFirstFrame, t₂.comp polyFirstFrame,
    t₃.comp polyFirstFrame, t₃.comp polyAfterFrame⟩

private theorem polyTouch {x y : Bits → Bits} (hx : IsPolyTime x) (hy : IsPolyTime y) :
    IsPolyTime fun s => touch (rowOf (x s)) (rowOf (y s)) := by
  obtain ⟨-, a₁, b₁, c₁, d₁⟩ := polyRowFields hx
  obtain ⟨-, a₂, b₂, c₂, d₂⟩ := polyRowFields hy
  have hit' {p q u v : Bits → Bits} (hp : IsPolyTime p) (hq : IsPolyTime q) (hu : IsPolyTime u)
      (hv : IsPolyTime v) : IsPolyTime fun s =>
        hit (decodeNat (p s)) (decodeNat (q s)) (decodeNat (u s)) (decodeNat (v s)) :=
    combine Bool.and (polyNotB (polyNatLt hv hp)) (polyNotB (polyNatLt hq hu))
  exact combine Bool.or (combine Bool.or (combine Bool.or (hit' a₁ b₁ a₂ b₂) (hit' a₁ b₁ c₂ d₂))
    (hit' c₁ d₁ a₂ b₂)) (hit' c₁ d₁ c₂ d₂)

private theorem polyIsEdgeRaw : IsPolyTime fun s => isEdgeRaw (firstFrame s) (afterFrame s) := by
  have fst := polyFirstFrame
  have snd := polyAfterFrame
  exact combine Bool.or
    (combine Bool.and (polyNatEq (snd.comp fst) (fst.comp fst))
      (polyNatEq (snd.comp snd) (fst.comp snd)))
    (combine Bool.and (polyNatEq (snd.comp fst) (fst.comp snd))
      (polyNatEq (snd.comp snd) (fst.comp fst)))

private theorem polyInRaw : IsPolyTime fun s => inRaw (firstFrame s) (afterFrame s) := by
  have fst := polyFirstFrame
  have snd := polyAfterFrame
  have hs : IsPolyTime fun s => sameRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatEq (snd.comp fst) (fst.comp fst))
      (polyNatEq (snd.comp snd) (fst.comp snd))
  exact polyAnyF hs snd fst

private theorem polyHasRowRaw : IsPolyTime fun s => hasRowRaw (firstFrame s) (afterFrame s) := by
  have fst := polyFirstFrame
  have snd := polyAfterFrame
  have hk : IsPolyTime fun s => keyRaw (firstFrame s) (afterFrame s) := polyNatEq (snd.comp fst) fst
  exact combine Bool.and (polyAnyF hk (snd.comp fst) fst) (polyAnyF hk (snd.comp snd) fst)

private theorem polyRowFitsRaw : IsPolyTime fun s => rowFitsRaw (firstFrame s) (afterFrame s) := by
  have fst := polyFirstFrame
  have snd := polyAfterFrame
  -- In `pairFitsRaw`, the row of the context is `x` and the compared row is `y`.
  have x := fst.comp snd
  have y := snd
  have hp : IsPolyTime fun s => pairFitsRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNatEq (polyRowFields y).1 (polyRowFields x).1)
      (combine (· == ·) (polyTouch x y)
        (polyAnyF polyIsEdgeRaw (polyPack (polyRowFields x).1 (polyRowFields y).1) (fst.comp fst)))
  obtain ⟨-, a, b, c, d⟩ := polyRowFields snd
  exact combine Bool.and (combine Bool.and (polyNotB (polyNatLt b a)) (polyNotB (polyNatLt d c)))
    (polyAllF hp (polyPack (fst.comp fst) snd) (fst.comp snd))

private theorem polyCheckRaw {N E K D C L : Bits → Bits} (hN : IsPolyTime N)
    (hE : IsPolyTime E) (hK : IsPolyTime K) (hD : IsPolyTime D) (hC : IsPolyTime C)
    (hL : IsPolyTime L) : IsPolyTime fun s => checkRaw (N s) (E s) (K s) (D s) (C s) (L s) := by
  have gc₁ := (StreamScan.polyPair (polyPack hN (polyPack hE hN)) hE).comp
    GraphColoring.Verification.isPolyTime_gcCheck
  have gc₂ := (StreamScan.polyPair (polyPack hN (polyPack hD (polyConst (bitEncode (2 : ℕ)))))
    hC).comp GraphColoring.Verification.isPolyTime_gcCheck
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and gc₁ gc₂) (polyAllF polyInRaw hE hD)) (polyNotB (hK.comp polyIsEmpty)))
    (polyFrameLt hK (polyPack (polyConst []) hD))) (polyAllF polyHasRowRaw hL hE))
    (polyAllF polyRowFitsRaw (polyPack hE hL) hL)

private theorem polyVerify : IsPolyTime verify := by
  have n₀ := polyDecodable_nat
  have edges := polyDecodable_list (polyDecodable_prod n₀ n₀)
  have dI : PolyDecodable MaxCutInstance := polyDecodable_prod n₀ (polyDecodable_prod edges n₀)
  have dR : PolyDecodable Row := polyDecodable_prod n₀ (polyDecodable_prod n₀
    (polyDecodable_prod n₀ (polyDecodable_prod n₀ n₀)))
  have dW : PolyDecodable Cert :=
    polyDecodable_prod edges (polyDecodable_prod edges (polyDecodable_list dR))
  have split : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have xs := polyFirstFrame.comp split
  have ws := polyAfterFrame.comp split
  have fst := polyFirstFrame
  have snd := polyAfterFrame
  have body := polyCheckRaw (xs.comp fst) ((xs.comp snd).comp fst) ((xs.comp snd).comp snd)
    (ws.comp fst) ((ws.comp snd).comp fst) ((ws.comp snd).comp snd)
  refine polyFromRaw (combine Bool.and (combine Bool.and (dI _ xs) (dW _ ws)) body)
    fun ⟨u, v⟩ => ?_
  have e₁ : StreamScan.unframeBits (firstFrame (bitEncode (u, v))) = u := by
    rw [show bitEncode (u, v) = delimit (bitEncode u) ++ bitEncode v from rfl, firstFrame_delimit,
      StreamScan.unframeBits_encode]
  have e₂ : StreamScan.unframeBits (afterFrame (bitEncode (u, v))) = v := by
    rw [show bitEncode (u, v) = delimit (bitEncode u) ++ bitEncode v from rfl, afterFrame_delimit,
      StreamScan.unframeBits_encode]
  simp only [Function.comp_apply, e₁, e₂]
  rfl

/-! ### The certificate is short -/

private theorem short {x : Bits} {n K : ℕ} {E : List Edge} (hx : bitDecode x = some (n, E, K))
    {D C : List Edge} {L : List Row} (hD : D.length ≤ E.length) (hD' : ∀ d ∈ D, d.1 < n ∧ d.2 < n)
    (hC : C.length = D.length) (hC' : ∀ c ∈ C, c.1 < 2 ∧ c.2 < 2) (hL : L.length = 2 * E.length)
    (hL' : ∀ ρ ∈ L, ρ.1 < n ∧ ρ.2.1 < 8 * E.length + 1 ∧ ρ.2.2.1 < 8 * E.length + 1 ∧
      ρ.2.2.2.1 < 8 * E.length + 1 ∧ ρ.2.2.2.2 < 8 * E.length + 1) :
    (bitEncode (D, C, L)).length ≤ 512 * (x.length + 1) ^ 3 := by
  have hm := decoded_middle_list_length_le hx
  -- The binary vertex count is no longer than the input.
  have hn : n.size ≤ x.length + 1 := by
    obtain ⟨u, v, rfl, hu, -⟩ := decoded_pair_parts hx
    have hlen := Cslib.Complexity.FramedCNF.length_normalizeNat_le u
    simp only [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, decodeNat_of hu,
      BinaryNatEncoding.length_encodeNat] at hlen
    simp only [List.length_append, length_delimit]
    omega
  have hsize {a m : ℕ} (ha : a < m) : a.size ≤ m := Nat.size_le.mpr (ha.trans Nat.lt_two_pow_self)
  have bD : (bitEncode D).length ≤ D.length * (6 * (x.length + 1) + 3) := by
    rw [GraphColoring.Verification.encoded_pairs_length]
    clear hD hC
    induction D with
    | nil => simp
    | cons d D ih =>
      have h₁ := Nat.size_le_size (hD' d (List.mem_cons_self ..)).1.le
      have h₂ := Nat.size_le_size (hD' d (List.mem_cons_self ..)).2.le
      have := ih fun e he => hD' e (List.mem_cons_of_mem _ he)
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
      omega
  have bC := GraphColoring.Verification.witness_length_le C 2 hC'
  have bL : (bitEncode L).length ≤
      L.length * (2 * (2 * (x.length + 1) + 7 * (8 * E.length + 1) + 4) + 1) := by
    clear hL
    induction L with
    | nil => simp only [List.length_nil, Nat.zero_mul]; exact Nat.zero_le _
    | cons ρ L ih =>
      obtain ⟨hv, h₁, h₂, h₃, h₄⟩ := hL' ρ (List.mem_cons_self ..)
      have hrest := ih fun y hy => hL' y (List.mem_cons_of_mem _ hy)
      have := Nat.size_le_size hv.le
      have := hsize h₁
      have := hsize h₂
      have := hsize h₃
      have := hsize h₄
      change (delimit (delimit (bitEncode ρ.1) ++ (delimit (bitEncode ρ.2.1) ++
        (delimit (bitEncode ρ.2.2.1) ++ (delimit (bitEncode ρ.2.2.2.1) ++
          bitEncode ρ.2.2.2.2)))) ++ bitEncode L).length ≤ _
      simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
      rw [List.length_cons, Nat.add_mul, Nat.one_mul]
      omega
  change (delimit (bitEncode D) ++ (delimit (bitEncode C) ++ bitEncode L)).length ≤ _
  simp only [List.length_append, length_delimit]
  rw [hC] at bC
  rw [hL] at bL
  have e₁ : (bitEncode D).length ≤ x.length * (6 * x.length + 9) :=
    bD.trans (Nat.mul_le_mul (hD.trans hm) (by omega))
  have e₂ : (bitEncode C).length ≤ x.length * 15 := bC.trans (Nat.mul_le_mul (hD.trans hm) le_rfl)
  have e₃ : (bitEncode L).length ≤ 2 * x.length * (116 * x.length + 27) :=
    bL.trans (Nat.mul_le_mul (by omega) (by omega))
  nlinarith [Nat.zero_le (x.length ^ 3)]

/-- **SIMPLE MAX CUT on 2-interval graphs belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem simpleMaxCutTwoInterval_mem_NP :
    simpleMaxCutTwoIntervalDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 512 * (Polynomial.X + 1) ^ 3, verify, polyVerify, fun x => ?_⟩
  dsimp only [simpleMaxCutTwoIntervalDec]
  rcases hx : bitDecode (α := MaxCutInstance) x with _ | ⟨n, E, K⟩
  · simp [verify, hx]
  rw [decide_eq_true_iff]
  constructor
  · rintro ⟨hwf, hfeas⟩
    obtain ⟨D, C, L, hok, h₁, h₂, h₃, h₄, h₅, h₆⟩ := complete_math hwf hfeas
    refine ⟨bitEncode (D, C, L), ?_, (verify_eq hx (bitDecode_bitEncode (D, C, L))).trans hok⟩
    simpa using short hx h₁ h₂ h₃ h₄ h₅ h₆
  · rintro ⟨w, -, hw⟩
    rcases hcert : bitDecode (α := Cert) w with _ | ⟨D, C, L⟩
    · simp [verify, hcert] at hw
    · exact sound ((verify_eq hx hcert).symm.trans hw)

end MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutTwoInterval
