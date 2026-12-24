/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.DominatingSetCircleGraphDefs
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import CSLibExt.Complexity.KeyTheorems.OWFImpliesPNeNP
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Data.List.Nodup

/-!
# Fixed-palette coloring of circle graphs belongs to NP

The input lists the two endpoints of each chord in clockwise order. The certificate has
one distinct frame per vertex, with a tag followed by a color. The verifier checks the
endpoint order, distinctness of all endpoints, the palette bound and the colors of crossing
chords. It compares decoded endpoints, not raw bits.
-/

namespace MetaMathlibExt.Complexity.NPComplete.CircleGraphFixedKColoring

open DominatingSetCircleGraph (circleGraph)

@[expose] public section

/-- An instance: the chords, one per vertex, each given by its endpoints `(a, b)`; the number
of colors `K` is fixed. -/
abbrev CircleGraphFixedKColoringInstance := List (ℕ × ℕ)

/-- Well-formedness of an instance: every chord has endpoints `a < b`, and all endpoints of all
chords are distinct. -/
def WellFormed (i : CircleGraphFixedKColoringInstance) : Prop :=
  (∀ c ∈ i, c.1 < c.2) ∧ (i.flatMap fun c => [c.1, c.2]).Nodup

/-- The circle graph of the chords has a proper coloring with at most `K` colors. -/
def CircleGraphFixedKColoringFeasible (K : ℕ) (i : CircleGraphFixedKColoringInstance) : Prop :=
  (circleGraph i).Colorable K

open Classical in
/-- GRAPH K-COLORABILITY of circle graphs for a fixed `K` as a decision problem over
bitstrings. -/
noncomputable def circleGraphFixedKColoringDec (K : ℕ) :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := CircleGraphFixedKColoringInstance) x with
  | some i => decide (WellFormed i ∧ CircleGraphFixedKColoringFeasible K i)
  | none => false

end

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open Cslib.Complexity.PolynomialEncoding FrameLoop FrameCount StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.OWFImpliesPNeNP (polyListEq)

private abbrev Bits := List Bool

private def color : Bits → ℕ := decodeNat ∘ afterFrame

-- Both orders are scanned, so it suffices to test one direction of interleaving.
private def compatible (r b u : Bits) : Bool :=
  let a := firstFrame r
  let t := afterFrame r
  let p := decodeNat (firstFrame a)
  let q := decodeNat (afterFrame a)
  let s := decodeNat (firstFrame b)
  let d := decodeNat (afterFrame b)
  decide (t = u) ||
    ((!decide (p = s) && !decide (p = d)) && (!decide (q = s) && !decide (q = d)) &&
      !(decide (p < s) && decide (s < q) && decide (q < d) && decide (color t = color u)))

private def row (K : ℕ) (ctx a t : Bits) : Bool :=
  decide (decodeNat (firstFrame a) < decodeNat (afterFrame a)) &&
    decide (color t < K) && all2 compatible (delimit a ++ t) (firstFrame ctx) (afterFrame ctx)

private def verify (K : ℕ) (q : Bits × Bits) : Bool :=
  (bitDecode (α := CircleGraphFixedKColoringInstance) q.1).isSome &&
    countCheck false q.2 [false, false] && all2 (row K) (delimit q.1 ++ q.2) q.1 q.2

private theorem polyCompatible : IsPolyTime fun s =>
    compatible (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) := by
  have a := polyFirstFrame.comp polyFirstFrame
  have t := polyFirstFrame.comp polyAfterFrame
  have b := polyAfterFrame.comp polyFirstFrame
  have u := polyAfterFrame.comp polyAfterFrame
  have p := a.comp polyFirstFrame
  have q := a.comp polyAfterFrame
  have s := b.comp polyFirstFrame
  have d := b.comp polyAfterFrame
  have same := (polyPair t u).comp polyListEq
  have sep := combine Bool.and
    (combine Bool.and (polyNotB (polyNatEq p s)) (polyNotB (polyNatEq p d)))
    (combine Bool.and (polyNotB (polyNatEq q s)) (polyNotB (polyNatEq q d)))
  have cross := combine Bool.and (combine Bool.and (polyNatLt p s) (polyNatLt s q))
    (polyNatLt q d)
  have eq := polyNatEq (t.comp polyAfterFrame) (u.comp polyAfterFrame)
  exact combine Bool.or same (combine Bool.and sep (polyNotB (combine Bool.and cross eq)))

private theorem polyVerify (K : ℕ) : IsPolyTime (verify K) := by
  have hr : IsPolyTime fun s =>
      row K (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) := by
    have a := polyAfterFrame.comp polyFirstFrame
    have t := polyAfterFrame.comp polyAfterFrame
    have ordered := polyNatLt (a.comp polyFirstFrame) (a.comp polyAfterFrame)
    have bound := polyNatLt (t.comp polyAfterFrame) (polyConst (encodeNat K))
    simp only [decode_encodeNat] at bound
    exact combine Bool.and (combine Bool.and ordered bound) (polyAll2 polyCompatible
      (polyPack a t) (polyFirstFrame.comp polyFirstFrame) (polyFirstFrame.comp polyAfterFrame))
  have dec := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have raw : IsPolyTime unframeBits := polyBlocks _ _ _
  have x := polyFirstFrame.comp raw
  have w := polyAfterFrame.comp raw
  have nd := (polyPair w (polyConst [false, false])).comp (isPolyTime_countCheck false)
  have h := combine Bool.and (combine Bool.and (dec _ x) nd) (polyAll2 hr (polyPack x w) x w)
  refine polyFromRaw h fun ⟨e, t⟩ => ?_
  simp only [show bitEncode (e, t) = delimit (bitEncode e) ++ bitEncode t from rfl,
    Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode, verify]

private theorem wellFormed_iff (i : CircleGraphFixedKColoringInstance) :
    WellFormed i ↔ (∀ j : Fin i.length, i[j].1 < i[j].2) ∧
      ∀ j k : Fin i.length, j ≠ k → List.Disjoint [i[j].1, i[j].2] [i[k].1, i[k].2] := by
  rw [WellFormed, List.nodup_flatMap, List.pairwise_iff_get, List.forall_mem_iff_get]
  refine and_congr_right fun h => ⟨fun ⟨_, hd⟩ j k hne => ?_, fun hd => ⟨?_, ?_⟩⟩
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hd j k hlt
    · exact (hd k j hgt).symm
  · rw [List.forall_mem_iff_get]
    intro j
    simpa using (h j).ne
  · exact fun j k hjk => hd j k hjk.ne

private theorem pair_iff {a b t u : Bits} {p q : ℕ × ℕ} (ha : bitDecode a = some p)
    (hb : bitDecode b = some q) :
    compatible (delimit a ++ t) b u = true ↔ t = u ∨
      List.Disjoint [p.1, p.2] [q.1, q.2] ∧
      (p.1 < q.1 ∧ q.1 < p.2 ∧ p.2 < q.2 → color t ≠ color u) := by
  obtain ⟨hl, hr⟩ := decode_pair_fields ha
  obtain ⟨hl', hr'⟩ := decode_pair_fields hb
  simp only [compatible, firstFrame_delimit, afterFrame_delimit, Option.some.inj hl,
    Option.some.inj hr, Option.some.inj hl', Option.some.inj hr', Bool.or_eq_true,
    Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, decide_eq_true_eq,
    List.disjoint_cons_left, List.mem_cons, List.not_mem_nil, List.disjoint_nil_left, or_false,
    and_true, not_or, not_and, and_imp, ne_eq]

-- View a successful scan as a pointwise relation on the two lists of raw frames.
private theorem scan_iff {P : Bits → Bits → Bits → Bool} {c x w : Bits} {bs ws : List Bits}
    (hx : undelimitBlocks x = some bs) (hw : undelimitBlocks w = some ws) :
    all2 P c x w = true ↔ List.Forall₂ (fun a t => P c a t = true) bs ws := by
  simp only [all2, hx, hw, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.forall₂_iff_zip, Prod.forall]

private theorem indexed_scan {i : CircleGraphFixedKColoringInstance} {x w : Bits}
    {ts : Fin i.length → Bits} (hx : bitDecode x = some i)
    (hw : undelimitBlocks w = some (List.ofFn ts))
    {P : Bits → Bits → Bits → Bool} {c : Bits} {Q : Fin i.length → Prop}
    (hp : ∀ j : Fin i.length, ∀ a, bitDecode a = some i[j] → (P c a (ts j) = true ↔ Q j)) :
    all2 P c x w = true ↔ ∀ j, Q j := by
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hx
  obtain ⟨hl, hd⟩ := List.forall₂_iff_get.mp (List.mapM_eq_some_iff_forall₂.mp hm)
  rw [scan_iff hb hw, List.forall₂_iff_get]
  simp only [List.length_ofFn, List.get_eq_getElem, List.getElem_ofFn, hl, true_and]
  constructor
  · intro h j
    exact (hp j _ (hd j.val (by omega) j.isLt)).mp (h j.val (by omega) (by omega))
  · intro h j hj ht
    exact (hp ⟨j, by omega⟩ _ (hd j (by omega) (by omega))).mpr (h _)

private theorem frames_of_all2 {i : CircleGraphFixedKColoringInstance} {x w c : Bits}
    {P : Bits → Bits → Bits → Bool} (hx : bitDecode x = some i) (h : all2 P c x w = true) :
    ∃ ts : Fin i.length → Bits, undelimitBlocks w = some (List.ofFn ts) := by
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hx
  cases hw : undelimitBlocks w with
  | none => simp [all2, hw] at h
  | some ws =>
    have he := ((scan_iff hb hw).mp h).length_eq.symm.trans
      (List.mapM_eq_some_iff_forall₂.mp hm).length_eq
    refine ⟨fun j => ws.get (j.cast he.symm), ?_⟩
    rw [← List.ofFn_congr he ws.get, List.ofFn_get]

private theorem distinct_frames {n : ℕ} {ts : Fin n → Bits} {w : Bits}
    (hw : undelimitBlocks w = some (List.ofFn ts)) :
    countCheck false w [false, false] = true ↔ Function.Injective ts := by
  rw [← List.nodup_ofFn, List.nodup_iff_count_le_one]
  simp only [countCheck, hw, List.all_eq_true, beq_iff_eq, decide_eq_false_iff_not,
    List.length_cons, List.length_nil, not_le, Nat.lt_succ_iff]
  exact ⟨fun h a => (em (a ∈ List.ofFn ts)).elim (h a) fun ha => by
    simp [List.count_eq_zero_of_not_mem ha], fun h a _ => h a⟩

private theorem tagged_colors {n K M : ℕ} (hn : n ≤ M) (hK : K ≤ M) (f : Fin n → Fin K) :
    ∃ (w : Bits) (ts : Fin n → Bits), w.length ≤ n * (6 * M + 3) ∧
      undelimitBlocks w = some (List.ofFn ts) ∧ Function.Injective ts ∧
      ∀ j, color (ts j) = (f j).val := by
  let entries := List.ofFn fun j : Fin n => (j.val, (f j).val)
  let ts (j : Fin n) := delimit (encodeNat j.val) ++ encodeNat (f j).val
  have bound : ∀ p ∈ entries, p.1 < M ∧ p.2 < M := by
    simp only [entries, List.forall_mem_ofFn_iff]
    exact fun j => ⟨j.isLt.trans_le hn, (f j).isLt.trans_le hK⟩
  refine ⟨bitEncode entries, ts, ?_, ?_, ?_, ?_⟩
  · simpa [entries] using GraphColoring.Verification.witness_length_le entries M bound
  · change undelimitBlocks ((entries.map bitEncode).map delimit).flatten = _
    unfold entries
    rw [undelimitBlocks_flatten_delimit, List.map_ofFn]
    rfl
  · intro j k h
    have e := congrArg (fun t => decodeNat (firstFrame t)) h
    simpa [ts, decode_encodeNat, Fin.val_inj] using e
  · simp [ts, color, decode_encodeNat]

private theorem verify_iff {x w : Bits} {i : CircleGraphFixedKColoringInstance}
    {ts : Fin i.length → Bits} (hx : bitDecode x = some i)
    (hw : undelimitBlocks w = some (List.ofFn ts)) (K : ℕ) :
    verify K (x, w) = true ↔ WellFormed i ∧ Function.Injective ts ∧
      (∀ j, color (ts j) < K) ∧
      ∀ j k, (circleGraph i).Adj j k → color (ts j) ≠ color (ts k) := by
  have scan := indexed_scan (P := row K) (c := delimit x ++ w) (Q := fun j =>
    (i[j].1 < i[j].2 ∧ color (ts j) < K) ∧ ∀ k, ts j = ts k ∨
      List.Disjoint [i[j].1, i[j].2] [i[k].1, i[k].2] ∧
      (i[j].1 < i[k].1 ∧ i[k].1 < i[j].2 ∧ i[j].2 < i[k].2 → color (ts j) ≠ color (ts k)))
    hx hw (by
      intro j a ha
      obtain ⟨hl, hr⟩ := decode_pair_fields ha
      simp only [row, firstFrame_delimit, afterFrame_delimit, Option.some.inj hl,
        Option.some.inj hr, Bool.and_eq_true, decide_eq_true_eq]
      exact and_congr Iff.rfl (indexed_scan hx hw fun _ _ hb => pair_iff ha hb))
  simp only [verify, hx, Option.isSome_some, Bool.and_eq_true, true_and, distinct_frames hw,
    scan, wellFormed_iff, circleGraph, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨hi, hs⟩
    have off (j k) (h : j ≠ k) := ((hs j).2 k).resolve_left (hi.ne h)
    refine ⟨⟨fun j => (hs j).1.1, fun j k h => (off j k h).1⟩, hi, fun j => (hs j).1.2, ?_⟩
    rintro j k ⟨hne, h | h⟩
    · exact (off j k hne).2 h
    · exact ((off k j hne.symm).2 h).symm
  · rintro ⟨⟨ho, hd⟩, hi, hc, hp⟩
    refine ⟨hi, fun j => ⟨⟨ho j, hc j⟩, fun k => ?_⟩⟩
    by_cases h : j = k
    · exact .inl (congrArg ts h)
    · exact .inr ⟨hd j k h, fun hc => hp j k ⟨h, .inl hc⟩⟩

/-- **GRAPH K-COLORABILITY of circle graphs belongs to NP for every fixed `K ≥ 4`.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem circleGraphFixedKColoring_mem_NP (K : ℕ) (hK : 4 ≤ K) :
    circleGraphFixedKColoringDec K ∈ Cslib.Complexity.NP := by
  classical
  -- A common bound for the vertex tags and colors is K times the padded input length.
  refine ⟨Polynomial.X * (6 * (Polynomial.C K * (Polynomial.X + 1)) + 3), verify K,
    polyVerify K, fun x => ?_⟩
  cases hx : bitDecode (α := CircleGraphFixedKColoringInstance) x with
  | none => simp [circleGraphFixedKColoringDec, verify, hx]
  | some i =>
    simp only [circleGraphFixedKColoringDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hi, ⟨f⟩⟩
      have hn := decoded_list_length_le hx
      have hsize : i.length ≤ K * (x.length + 1) :=
        (hn.trans (Nat.le_succ _)).trans (Nat.le_mul_of_pos_left _ (by omega))
      obtain ⟨w, ts, hl, hw, hinj, hc⟩ := tagged_colors hsize
        (Nat.le_mul_of_pos_right K (Nat.succ_pos _)) f
      refine ⟨w, ?_, (verify_iff hx hw K).mpr ⟨hi, hinj, ?_, ?_⟩⟩
      · simpa using hl.trans (Nat.mul_le_mul_right _ hn)
      · intro j
        rw [hc]
        exact (f j).isLt
      · intro j k h
        rw [hc, hc]
        exact fun e => f.valid h (Fin.ext e)
    · rintro ⟨w, -, hv⟩
      obtain ⟨ts, hw⟩ := frames_of_all2 hx (Bool.and_eq_true_iff.mp hv).2
      obtain ⟨hi, -, hc, hp⟩ := (verify_iff hx hw K).mp hv
      exact ⟨hi, ⟨SimpleGraph.Coloring.mk (fun j => ⟨color (ts j), hc j⟩)
        fun {j k} h e => hp j k h (congrArg Fin.val e)⟩⟩

end MetaMathlibExt.Complexity.NPComplete.CircleGraphFixedKColoring
