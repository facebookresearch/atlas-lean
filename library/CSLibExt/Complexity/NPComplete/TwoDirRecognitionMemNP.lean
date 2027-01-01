/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TwoDirRecognitionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Analysis.Convex.Segment
import Mathlib.Data.Finset.Sort

/-!
# Recognition of 2-DIR graphs belongs to NP

An axis segment is the product of its closed coordinate intervals, exactly one of which
has positive length. Ranking the endpoints on each axis preserves these lengths being
positive or zero, and all intersections, including contacts and parallel overlaps.

The certificate need only cover edge endpoints. We check every pair of records, so we can
use any record for each vertex, then add missing vertices at fresh heights. Neither the
certificate nor the running time needs a term linear in the binary-encoded vertex count.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoDirRecognition

open GeometricTravelingSalesman (point toInt)
open BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open Complexity.KeyTheorems.PHCollapse (polyFromRaw)
open ComplexityTheory.IsPolyTime (combine)
open MinimumEquivalentDigraph (arcOkRaw arcOkRaw_eq arcOk polyArcOkRaw exists_polyNodupPairs)

private abbrev Bits := List Bool
private abbrev Edges := List (ℕ × ℕ)
private abbrev Box (α : Type) := (α × α) × (α × α)

private def Proper {α : Type} [LT α] (p : Box α) : Prop :=
  (p.1.1 < p.1.2 ∧ p.2.1 = p.2.2) ∨ (p.1.1 = p.1.2 ∧ p.2.1 < p.2.2)

private def Hit {α : Type} [LE α] (p q : Box α) : Prop :=
  (p.1.1 ≤ q.1.2 ∧ q.1.1 ≤ p.1.2) ∧ (p.2.1 ≤ q.2.2 ∧ q.2.1 ≤ p.2.2)

/-! ### Closed segments and coordinate intervals -/

private noncomputable def bounds (s : Seg) : Box ℝ :=
  let a := toPoint s.1
  let b := toPoint s.2
  ((min a.1 b.1, max a.1 b.1), (min a.2 b.2, max a.2 b.2))

private theorem bounds_proper {s : Seg} (hs : IsAxisSegment s) : Proper (bounds s) := by
  rcases hs with ⟨hne, hy | hx⟩
  · exact .inl ⟨min_lt_max.mpr (fun h => hne (Prod.ext h hy)), by
      simp only [bounds, hy, min_self, max_self]⟩
  · exact .inr ⟨by simp only [bounds, hx, min_self, max_self],
      min_lt_max.mpr (fun h => hne (Prod.ext hx h))⟩

private theorem points_eq {s : Seg} (hs : IsAxisSegment s) :
    segPoints s = Set.Icc (bounds s).1.1 (bounds s).1.2 ×ˢ
      Set.Icc (bounds s).2.1 (bounds s).2.2 := by
  have interval (a b z : ℝ) : z ∈ Set.Icc (min a b) (max a b) ↔
      ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ z = a + t * (b - a) := by
    rw [← segment_eq_Icc', segment_eq_image']
    simp only [Set.mem_image, Set.mem_Icc, smul_eq_mul, and_assoc, eq_comm (b := z)]
  change SimpleGraph.Segment (toPoint s.1) (toPoint s.2) = _
  ext p
  simp only [SimpleGraph.Segment, Set.mem_ofPred_eq, Set.mem_prod, bounds, interval]
  constructor
  · rintro ⟨t, h₀, h₁, hx, hy⟩
    exact ⟨⟨t, h₀, h₁, hx⟩, ⟨t, h₀, h₁, hy⟩⟩
  · rintro ⟨⟨t, ht, ht', hx⟩, ⟨u, hu, hu', hy⟩⟩
    rcases hs.2 with h | h
    · exact ⟨t, ht, ht', hx, by simpa only [h, sub_self, mul_zero] using hy⟩
    · exact ⟨u, hu, hu', by simpa only [h, sub_self, mul_zero] using hx, hy⟩

private theorem meet_iff {s t : Seg} (hs : IsAxisSegment s) (ht : IsAxisSegment t) :
    (segPoints s ∩ segPoints t).Nonempty ↔ Hit (bounds s) (bounds t) := by
  rw [points_eq hs, points_eq ht, Set.prod_inter_prod, Set.prod_nonempty_iff]
  simp only [Set.Icc_inter_Icc, Set.nonempty_Icc, sup_le_iff, le_inf_iff, Hit, bounds,
    min_le_max, true_and, and_true]
  exact and_congr and_comm and_comm

private def asSeg (p : Box ℕ) : Seg :=
  (((p.1.1, 0), (p.2.1, 0)), ((p.1.2, 0), (p.2.2, 0)))

private theorem axis_asSeg {p : Box ℕ} (hp : Proper p) : IsAxisSegment (asSeg p) := by
  simp only [IsAxisSegment, asSeg, toPoint, Function.comp_apply, Prod.map, point, toInt,
    Nat.cast_zero, sub_zero, Int.cast_natCast, ne_eq, Prod.mk.injEq, Nat.cast_inj]
  rcases hp with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · exact ⟨fun h => hx.ne h.1, .inl hy⟩
  · exact ⟨fun h => hy.ne h.2, .inr hx⟩

private theorem bounds_asSeg {p : Box ℕ} (hp : Proper p) :
    bounds (asSeg p) = (((p.1.1 : ℝ), (p.1.2 : ℝ)), ((p.2.1 : ℝ), (p.2.2 : ℝ))) := by
  have h : p.1.1 ≤ p.1.2 ∧ p.2.1 ≤ p.2.2 := by
    rcases hp with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> exact ⟨hx.le, hy.le⟩
  simp [bounds, toPoint, asSeg, Prod.map, point, toInt, ← Nat.cast_min, ← Nat.cast_max,
    min_eq_left h.1, min_eq_left h.2, max_eq_right h.1, max_eq_right h.2]

/-- A graph on `Fin n` is 2-DIR if its vertices have nondegenerate horizontal or vertical
segments with ordered natural endpoints and two distinct vertices are adjacent exactly when
their segments have a common lattice point. -/
public theorem isTwoDir_of_gridSegments {n : ℕ} {G : SimpleGraph (Fin n)}
    (P : Fin n → (ℕ × ℕ) × (ℕ × ℕ))
    (proper : ∀ v, (P v).1 < (P v).2 ∧
      ((P v).1.1 = (P v).2.1 ∨ (P v).1.2 = (P v).2.2))
    (adj : ∀ u v, u ≠ v → (G.Adj u v ↔
      (Set.Icc (P u).1 (P u).2 ∩ Set.Icc (P v).1 (P v).2).Nonempty)) :
    IsTwoDir G := by
  let p (v : Fin n) : Box ℕ := (((P v).1.1, (P v).2.1), ((P v).1.2, (P v).2.2))
  have hp (v) : Proper (p v) := by
    have h := proper v
    rw [Prod.lt_iff] at h
    dsimp [Proper, p]
    omega
  refine ⟨fun v => asSeg (p v), fun v => axis_asSeg (hp v), fun u v huv => ?_⟩
  rw [adj u v huv, meet_iff (axis_asSeg (hp u)) (axis_asSeg (hp v)),
    bounds_asSeg (hp u), bounds_asSeg (hp v), Set.Icc_inter_Icc, Set.nonempty_Icc,
    sup_le_iff, le_inf_iff, le_inf_iff, and_iff_right (proper u).1.le, and_iff_left (proper v).1.le]
  simp only [Prod.le_def, Hit, p, Nat.cast_le]
  exact and_and_and_comm

/-! ### A sparse table of natural boxes -/

private def label (r : Bits) := decodeNat (firstFrame r)
private def ends (a : Bits) := (decodeNat (firstFrame a), decodeNat (afterFrame a))
private def box (r : Bits) : Box ℕ :=
  (ends (firstFrame (afterFrame r)), ends (afterFrame (afterFrame r)))

private def Valid (es : Edges) (rs : List Bits) : Prop :=
  (∀ e ∈ es, e.1 ∈ rs.map label ∧ e.2 ∈ rs.map label) ∧
  (∀ r ∈ rs, Proper (box r)) ∧
  ∀ r ∈ rs, ∀ s ∈ rs,
    (label r = label s ∨ (label r, label s) ∈ es ∨ (label s, label r) ∈ es) ↔ Hit (box r) (box s)

private theorem sound {n : ℕ} {es : Edges} {rs : List Bits} (h : Valid es rs) :
    TwoDirRecognitionFeasible (n, es) := by
  classical
  let top := rs.toFinset.sup fun r => (box r).2.2
  have high (r) (hr : r ∈ rs) : (box r).2.2 ≤ top :=
    Finset.le_sup (f := fun a => (box a).2.2) (List.mem_toFinset.mpr hr)
  let fresh (v : Fin n) : Box ℕ := ((0, 1), (top + 1 + v.val, top + 1 + v.val))
  have pick (v : Fin n) : ∃ p : Box ℕ, Proper p ∧
      ((∃ r ∈ rs, label r = v.val ∧ p = box r) ∨ (v.val ∉ rs.map label ∧ p = fresh v)) := by
    by_cases hv : v.val ∈ rs.map label
    · obtain ⟨r, hr, he⟩ := List.mem_map.mp hv
      exact ⟨_, h.2.1 r hr, .inl ⟨r, hr, he, rfl⟩⟩
    · exact ⟨fresh v, .inl ⟨Nat.zero_lt_one, rfl⟩, .inr ⟨hv, rfl⟩⟩
  choose p hp hc using pick
  have present {u v : Fin n} (hadj : (Graph (n, es)).Adj u v) :
      u.val ∈ rs.map label ∧ v.val ∈ rs.map label := by
    rcases hadj.2 with he | he
    · exact h.1 _ he
    · exact (h.1 _ he).symm
  refine ⟨fun v => asSeg (p v), fun v => axis_asSeg (hp v), fun u v huv => ?_⟩
  rw [meet_iff (axis_asSeg (hp u)) (axis_asSeg (hp v)), bounds_asSeg (hp u), bounds_asSeg (hp v)]
  have hne : u.val ≠ v.val := mt Fin.ext huv
  simp only [Hit, Nat.cast_le]
  change _ ↔ Hit (p u) (p v)
  rcases hc u with ⟨r, hr, er, eu⟩ | ⟨hu, eu⟩ <;>
    rcases hc v with ⟨s, hs, es', ev⟩ | ⟨hv, ev⟩ <;> rw [eu, ev]
  · rw [← h.2.2 r hr s hs, er, es', or_iff_right hne]
    exact ⟨fun ha => ha.2, fun ha => ⟨huv, ha⟩⟩
  · exact ⟨fun ha => (hv (present ha).2).elim, fun hh => by
      have := hh.2.2; have := high r hr; dsimp [fresh] at *; omega⟩
  · exact ⟨fun ha => (hu (present ha).1).elim, fun hh => by
      have := hh.2.1; have := high s hs; dsimp [fresh] at *; omega⟩
  · exact ⟨fun ha => (hu (present ha).1).elim, fun hh => by
      have := hh.2; dsimp [fresh] at this; omega⟩

/-! ### Compress each coordinate axis separately -/

-- Rank both ends together: the comparisons across intervals are the intersection tests.
private theorem rankAxis (vs : List ℕ) (p : ℕ → ℝ × ℝ) :
    ∃ q : ℕ → ℕ × ℕ, ∀ v ∈ vs,
      ((q v).1 ≤ 2 * vs.length ∧ (q v).2 ≤ 2 * vs.length) ∧
      ((q v).1 < (q v).2 ↔ (p v).1 < (p v).2) ∧
      ((q v).1 = (q v).2 ↔ (p v).1 = (p v).2) ∧
      ∀ u ∈ vs, (q v).1 ≤ (q u).2 ↔ (p v).1 ≤ (p u).2 := by
  let xs := vs.map (fun v => (p v).1) ++ vs.map (fun v => (p v).2)
  let S := xs.toFinset
  let f := (S.orderIsoOfFin rfl).symm
  have bound : S.card ≤ 2 * vs.length :=
    (List.toFinset_card_le xs).trans (by simp [xs, two_mul])
  have lo (v) (hv : v ∈ vs) : (p v).1 ∈ S :=
    List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_map.mpr ⟨v, hv, rfl⟩))
  have hi (v) (hv : v ∈ vs) : (p v).2 ∈ S :=
    List.mem_toFinset.mpr (List.mem_append_right _ (List.mem_map.mpr ⟨v, hv, rfl⟩))
  let q (v : ℕ) := if hv : v ∈ vs then
    ((f ⟨_, lo v hv⟩).val, (f ⟨_, hi v hv⟩).val) else (0, 0)
  refine ⟨q, fun v hv => ?_⟩
  rw [show q v = _ from dite_eq_left hv]
  refine ⟨⟨(Fin.isLt _).le.trans bound, (Fin.isLt _).le.trans bound⟩,
    f.lt_iff_lt, ?_, fun u hu => ?_⟩
  · rw [← Fin.ext_iff, f.injective.eq_iff, Subtype.mk.injEq]
  · simp only [q, dite_eq_left hu]
    exact f.le_iff_le

private def pack (v : ℕ) (p : Box ℕ) : Bits :=
  delimit (encodeNat v) ++ (delimit (delimit (encodeNat p.1.1) ++ encodeNat p.1.2) ++
    (delimit (encodeNat p.2.1) ++ encodeNat p.2.2))

private theorem short {x : Bits} {n : ℕ} {es : Edges} (hx : bitDecode x = some (n, es))
    (vs : List ℕ) (hvs : vs.length ≤ 2 * x.length) (hv : ∀ v ∈ vs, v < n)
    (p : ℕ → Box ℕ) (hp : ∀ v ∈ vs,
      ((p v).1.1 ≤ 2 * vs.length ∧ (p v).1.2 ≤ 2 * vs.length) ∧
      ((p v).2.1 ≤ 2 * vs.length ∧ (p v).2.2 ≤ 2 * vs.length)) :
    ((vs.map fun v => delimit (pack v (p v))).flatten).length ≤ 200 * (x.length + 1) ^ 2 := by
  have hn : n.size ≤ x.length + 1 := by
    have := MinimumEquivalentDigraph.size_decodeNat_le (firstFrame x)
    rw [show decodeNat (firstFrame x) = n from Option.some.inj (decode_pair_fields hx).1] at this
    have := length_frames x
    omega
  have small (a : ℕ) (ha : a ≤ 2 * vs.length) : a.size ≤ 4 * x.length :=
    Nat.size_le.mpr (lt_of_le_of_lt (by omega : a ≤ 4 * x.length) Nat.lt_two_pow_self)
  rw [List.length_flatten, List.map_map]
  refine (List.sum_le_length_nsmul _ (100 * (x.length + 1)) ?_).trans ?_
  · intro k hk
    obtain ⟨v, hm, rfl⟩ := List.mem_map.mp hk
    obtain ⟨⟨a, b⟩, c, d⟩ := hp v hm
    have hl := (Nat.size_le_size (hv v hm).le).trans hn
    have h₁ := small _ a
    have h₂ := small _ b
    have h₃ := small _ c
    have h₄ := small _ d
    simp only [Function.comp_apply, pack, List.length_append, length_delimit,
      BinaryNatEncoding.length_encodeNat]
    omega
  · rw [List.length_map, smul_eq_mul]
    exact (Nat.mul_le_mul_right _ hvs).trans (by nlinarith)

private theorem complete {x : Bits} {n : ℕ} {es : Edges} (hx : bitDecode x = some (n, es))
    (hw : WellFormed (n, es)) (hf : TwoDirRecognitionFeasible (n, es)) :
    ∃ rs, Valid es rs ∧ (rs.map delimit).flatten.length ≤ 200 * (x.length + 1) ^ 2 := by
  obtain ⟨rep, axis, adj⟩ := hf
  let vs := es.map Prod.fst ++ es.map Prod.snd
  have cov (e) (he : e ∈ es) : e.1 ∈ vs ∧ e.2 ∈ vs :=
    ⟨List.mem_append_left _ (List.mem_map_of_mem he),
      List.mem_append_right _ (List.mem_map_of_mem he)⟩
  have hv (v) (h : v ∈ vs) : v < n := by
    rcases List.mem_append.mp h with h | h <;> obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
    · exact (hw.2 e he).1
    · exact (hw.2 e he).2.1
  let b (v : ℕ) : Box ℝ := if h : v < n then bounds (rep ⟨v, h⟩) else 0
  obtain ⟨X, hX⟩ := rankAxis vs fun v => (b v).1
  obtain ⟨Y, hY⟩ := rankAxis vs fun v => (b v).2
  let p (v) : Box ℕ := (X v, Y v)
  let row (v) := pack v (p v)
  have lab (v) : label (row v) = v := by simp [label, row, pack]
  have read (v) : box (row v) = p v := by simp [box, ends, row, pack]
  refine ⟨vs.map row, ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [List.map_map, show label ∘ row = id from funext lab, List.map_id]
    exact cov
  · intro r hr
    obtain ⟨v, hm, rfl⟩ := List.mem_map.mp hr
    obtain ⟨-, xl, xe, -⟩ := hX v hm
    obtain ⟨-, yl, ye, -⟩ := hY v hm
    rw [read]
    simp only [Proper, p, xl, xe, yl, ye, b, dite_eq_left (hv v hm)]
    exact bounds_proper (axis ⟨v, hv v hm⟩)
  · intro r hr s hs
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hr
    obtain ⟨v, hv', rfl⟩ := List.mem_map.mp hs
    rw [lab, lab, read, read]
    simp only [Hit, p, (hX u hu).2.2.2 v hv', (hX v hv').2.2.2 u hu,
      (hY u hu).2.2.2 v hv', (hY v hv').2.2.2 u hu, b,
      dite_eq_left (hv u hu), dite_eq_left (hv v hv')]
    by_cases he : u = v
    · subst v
      simp [bounds]
    · let a : Fin n := ⟨u, hv u hu⟩
      let d : Fin n := ⟨v, hv v hv'⟩
      have had : a ≠ d := fun h => he (congrArg Fin.val h)
      rw [or_iff_right he]
      exact (show ((u, v) ∈ es ∨ (v, u) ∈ es) ↔ (Graph (n, es)).Adj a d from
        ⟨fun h => ⟨had, h⟩, fun h => h.2⟩).trans
          ((adj a d had).trans (meet_iff (axis a) (axis d)))
  · rw [List.map_map]
    refine short hx vs ?_ hv p (fun v h => ⟨(hX v h).1, (hY v h).1⟩)
    simpa only [vs, List.length_append, List.length_map, two_mul] using
      Nat.add_le_add (decoded_snd_list_length_le hx) (decoded_snd_list_length_le hx)

/-! ### The verifier on raw frames -/

-- On a duplicate-free edge list, prepending a pair preserves distinctness exactly when
-- the pair is absent. This lets one polynomial-time primitive handle reversed edges,
-- adjacency and non-adjacency, even for noncanonical binary numerals.
private def distinct (E : Bits) : Bool :=
  match bitDecode (α := Edges) E with
  | some es => decide es.Nodup
  | none => false

private def absent (E a b : Bits) : Bool := distinct (delimit (delimit a ++ b) ++ E)

private theorem absent_iff {E : Bits} {es : Edges} (he : bitDecode E = some es)
    (hd : es.Nodup) (a b : Bits) : absent E a b = true ↔ (decodeNat a, decodeNat b) ∉ es := by
  have hp : bitDecode (α := ℕ × ℕ) (delimit a ++ b) = some (decodeNat a, decodeNat b) := by
    rw [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit]
    rfl
  simp [absent, distinct, decode_list_delimit, hp, he, hd]

private def graphTest (N E : Bits) : Bool :=
  distinct E && allF arcOkRaw N E && allF (fun l e => absent l (afterFrame e) (firstFrame e)) E E

private theorem graphTest_iff {E : Bits} {es : Edges} (he : bitDecode E = some es) (N : Bits) :
    graphTest N E = true ↔ WellFormed (decodeNat N, es) := by
  by_cases hd : es.Nodup
  · have rev : allF (fun l e => absent l (afterFrame e) (firstFrame e)) E E =
        es.all fun e => decide ((e.2, e.1) ∉ es) := by
      refine allF_decode he fun p e hp => ?_
      obtain ⟨h₁, h₂⟩ := decode_pair_fields hp
      rw [Bool.eq_iff_iff, absent_iff he hd, Option.some.inj h₁, Option.some.inj h₂,
        decide_eq_true_eq]
    rw [graphTest, rev, allF_decode he (fun p e hp => arcOkRaw_eq N hp)]
    simp [distinct, he, hd, WellFormed, arcOk, List.all_eq_true, and_assoc, forall_and]
  · simp [graphTest, distinct, he, hd, WellFormed]

private def hasLabel (a r : Bits) : Bool := decide (label r = decodeNat a)

private def covered (w e : Bits) : Bool :=
  anyF hasLabel (firstFrame e) w && anyF hasLabel (afterFrame e) w

private def axisTest (_ r : Bits) : Bool :=
  let p := box r
  (decide (p.1.1 < p.1.2) && decide (p.2.1 = p.2.2)) ||
  (decide (p.1.1 = p.1.2) && decide (p.2.1 < p.2.2))

private def overlaps (a b : ℕ × ℕ) : Bool := !decide (b.2 < a.1) && !decide (a.2 < b.1)

private def pairTest (c s : Bits) : Bool :=
  let E := firstFrame c
  let r := afterFrame c
  let a := firstFrame r
  let b := firstFrame s
  (decide (label r = label s) || !(absent E a b && absent E b a)) ==
    (overlaps (box r).1 (box s).1 && overlaps (box r).2 (box s).2)

private def against (c r : Bits) : Bool :=
  allF pairTest (delimit (firstFrame c) ++ r) (afterFrame c)

private def drawing (E w : Bits) : Bool :=
  allF covered w E && allF axisTest w w && allF against (delimit E ++ w) w

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := TwoDirRecognitionInstance) q.1).isSome &&
    graphTest (firstFrame q.1) (afterFrame q.1) && drawing (afterFrame q.1) q.2

private theorem drawing_iff {E w : Bits} {es : Edges} {rs : List Bits}
    (he : bitDecode E = some es) (hd : es.Nodup) (hw : undelimitBlocks w = some rs) :
    drawing E w = true ↔ Valid es rs := by
  have cov : allF covered w E = es.all fun e =>
      decide (e.1 ∈ rs.map label ∧ e.2 ∈ rs.map label) := by
    refine allF_decode he fun p e hp => ?_
    obtain ⟨h₁, h₂⟩ := decode_pair_fields hp
    rw [Bool.eq_iff_iff]
    simp only [covered, anyF, hw, List.any_eq_true, hasLabel,
      Option.some.inj h₁, Option.some.inj h₂, Bool.and_eq_true, decide_eq_true_eq, List.mem_map]
  have pair (r s) : pairTest (delimit E ++ r) s = true ↔
      ((label r = label s ∨ (label r, label s) ∈ es ∨ (label s, label r) ∈ es) ↔
        Hit (box r) (box s)) := by
    rw [pairTest, beq_iff_eq, Bool.eq_iff_iff]
    simp only [firstFrame_delimit, afterFrame_delimit, Bool.or_eq_true, Bool.and_eq_true,
      Bool.not_eq_true', Bool.eq_false_iff, ne_eq, absent_iff he hd, not_and_or, not_not, label,
      overlaps, decide_eq_true_eq, not_lt, Hit]
  rw [drawing, cov]
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, allF, hw, axisTest,
    Bool.or_eq_true, against, firstFrame_delimit, afterFrame_delimit, pair, and_assoc,
    Valid, Proper]

private theorem verify_iff {x w : Bits} {n : ℕ} {es : Edges} (hx : bitDecode x = some (n, es)) :
    verify (x, w) = true ↔ WellFormed (n, es) ∧
      ∃ rs, undelimitBlocks w = some rs ∧ Valid es rs := by
  obtain ⟨hn, he⟩ := decode_pair_fields hx
  simp only [verify, hx, Option.isSome_some, Bool.and_eq_true, true_and, graphTest_iff he,
    show decodeNat (firstFrame x) = n from Option.some.inj hn]
  refine and_congr_right fun hg => ?_
  cases hw : undelimitBlocks w with
  | none => simp [drawing, allF, hw]
  | some rs => simp [drawing_iff he hg.1 hw]

/-! ### Polynomial time on arbitrary strings -/

private theorem polyDistinct {e : Bits → Bits} (he : IsPolyTime e) :
    IsPolyTime fun x => distinct (e x) := by
  obtain ⟨test, ht, hs⟩ := exists_polyNodupPairs
  have dec := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have eq : (fun x => distinct (e x)) = fun x =>
      (bitDecode (α := Edges) (e x)).isSome && test (e x) := by
    funext x
    cases h : bitDecode (α := Edges) (e x) with
    | none => simp [distinct, h]
    | some es =>
      rw [Bool.eq_iff_iff]
      simp [distinct, h, hs _ es h]
  rw [eq]
  exact combine Bool.and (dec _ he) (he.comp ht)

private theorem polyAbsent {e a b : Bits → Bits} (he : IsPolyTime e) (ha : IsPolyTime a)
    (hb : IsPolyTime b) : IsPolyTime fun x => absent (e x) (a x) (b x) :=
  polyDistinct (polyPack (polyPack ha hb) he)

private theorem polyGraph {n e : Bits → Bits} (hn : IsPolyTime n) (he : IsPolyTime e) :
    IsPolyTime fun x => graphTest (n x) (e x) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  exact combine Bool.and (combine Bool.and (polyDistinct he) (polyAllF polyArcOkRaw hn he))
    (polyAllF (P := fun l p => absent l (afterFrame p) (firstFrame p))
      (polyAbsent f (a.comp a) (a.comp f)) he he)

private theorem polyOverlaps {r s : Bits → Bits} (hr : IsPolyTime r) (hs : IsPolyTime s) :
    IsPolyTime fun x => overlaps (ends (r x)) (ends (s x)) :=
  combine Bool.and
    (polyNotB (polyNatLt (hs.comp polyAfterFrame) (hr.comp polyFirstFrame)))
    (polyNotB (polyNatLt (hr.comp polyAfterFrame) (hs.comp polyFirstFrame)))

private theorem polyPairTest : IsPolyTime fun t => pairTest (firstFrame t) (afterFrame t) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have e := f.comp f
  have r := f.comp a
  have i := r.comp f
  have j := a.comp f
  have adj := combine Bool.or (polyNatEq i j)
    (polyNotB (combine Bool.and (polyAbsent e i j) (polyAbsent e j i)))
  have hr := r.comp a
  have hs := a.comp a
  exact combine (· == ·) adj (combine Bool.and (polyOverlaps (hr.comp f) (hs.comp f))
    (polyOverlaps (hr.comp a) (hs.comp a)))

private theorem polyDrawing {e w : Bits → Bits} (he : IsPolyTime e) (hw : IsPolyTime w) :
    IsPolyTime fun x => drawing (e x) (w x) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have lab : IsPolyTime fun t => hasLabel (firstFrame t) (afterFrame t) := polyNatEq (a.comp f) f
  have cov : IsPolyTime fun t => covered (firstFrame t) (afterFrame t) :=
    combine Bool.and (polyAnyF lab (a.comp f) f) (polyAnyF lab (a.comp a) f)
  have x := (a.comp a).comp f
  have y := (a.comp a).comp a
  have ax : IsPolyTime fun t => axisTest (firstFrame t) (afterFrame t) :=
    combine Bool.or
      (combine Bool.and (polyNatLt (x.comp f) (x.comp a)) (polyNatEq (y.comp f) (y.comp a)))
      (combine Bool.and (polyNatEq (x.comp f) (x.comp a)) (polyNatLt (y.comp f) (y.comp a)))
  have row : IsPolyTime fun t => against (firstFrame t) (afterFrame t) :=
    polyAllF polyPairTest (polyPack (f.comp f) a) (f.comp a)
  exact combine Bool.and (combine Bool.and (polyAllF cov hw he) (polyAllF ax hw hw))
    (polyAllF row (polyPack he hw) hw)

private theorem polyVerify : IsPolyTime verify := by
  have read : IsPolyTime unframeBits := polyBlocks _ _ _
  have x := polyFirstFrame.comp read
  have e := x.comp polyAfterFrame
  have check := polyDecodable_prod polyDecodable_nat
    (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
  refine polyFromRaw (combine Bool.and
    (combine Bool.and (check _ x) (polyGraph (x.comp polyFirstFrame) e))
    (polyDrawing e (polyAfterFrame.comp read))) fun ⟨u, w⟩ => ?_
  rw [show bitEncode (u, w) = delimit (bitEncode u) ++ bitEncode w from rfl]
  simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
    verify]

/-- **RECOGNITION OF 2-DIR GRAPHS belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem twoDirRecognition_mem_NP :
    twoDirRecognitionDec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.C 200 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := TwoDirRecognitionInstance) x with
  | none => simp [twoDirRecognitionDec, hx, verify]
  | some i =>
    obtain ⟨n, es⟩ := i
    simp only [twoDirRecognitionDec, hx, decide_eq_true_eq, verify_iff hx]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨rs, hv, hl⟩ := complete hx hw hf
      exact ⟨_, by simpa using hl, hw, rs, undelimitBlocks_flatten_delimit rs, hv⟩
    · rintro ⟨w, -, hw, rs, -, hv⟩
      exact ⟨hw, sound hv⟩

end MetaMathlibExt.Complexity.NPComplete.TwoDirRecognition
