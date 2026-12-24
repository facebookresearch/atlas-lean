/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ModularityMaximizationDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.BanksWinnerMemNP
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.PolynomialEncoding.Tabulate
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# MODULARITY MAXIMIZATION belongs to NP

The certificate is a list of vertices. Each vertex's multiplicity in the list is its cluster
label. The verifier checks the input and certificate encodings, the graph and denominator
conditions, and the modularity threshold. It uses binary arithmetic on counts of internal edges
and ordered pairs of edge ends with equal labels.

Every yes-instance encoded in `N` bits admits a certificate of at most `4N²(2N + 3)` bits
that the verifier accepts.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ModularityMaximization

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyConst polyFromRaw)
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open Cslib.Complexity.FramedCNF

/-! ### Two counts replace the sum over clusters -/

private def edgeEnds (es : List (ℕ × ℕ)) := es.flatMap fun e => [e.1, e.2]

private theorem mem_edgeEnds {es : List (ℕ × ℕ)} {v : ℕ} :
    v ∈ edgeEnds es ↔ ∃ e ∈ es, v = e.1 ∨ v = e.2 := by
  simp [edgeEnds]

private def sameCount (es : List (ℕ × ℕ)) (c : ℕ → ℕ) :=
  es.countP fun e => c e.1 = c e.2

private theorem sameCount_split (es : List (ℕ × ℕ)) (c : ℕ → ℕ) (s : Finset ℕ)
    (h : ∀ e ∈ es, c e.1 ∈ s) :
    (∑ j ∈ s, es.countP fun e => c e.1 = j ∧ c e.2 = j) = sameCount es c := by
  unfold sameCount
  induction es with
  | nil => simp
  | cons e es ih =>
    have he := h e (by simp)
    simp only [List.countP_cons, decide_eq_true_eq, Finset.sum_add_distrib,
      ih (fun a ha => h a (by simp [ha])), ite_and, Finset.sum_ite_eq, he, ite_true]
    simp only [eq_comm (a := c e.2) (b := c e.1)]

private theorem sameCount_product (xs ys : List ℕ) (c : ℕ → ℕ) (j : ℕ) :
    (xs ×ˢ ys).countP (fun e => c e.1 = j ∧ c e.2 = j) =
      xs.countP (fun x => c x = j) * ys.countP (fun y => c y = j) := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.product_cons, List.countP_append, List.countP_map, ih, List.countP_cons, add_mul]
    by_cases ha : c a = j <;> simp [Function.comp_def, ha, add_comm]

private theorem clusterDegree (es : List (ℕ × ℕ)) (n : ℕ)
    (h : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) (c : ℕ → ℕ) (j : ℕ) :
    (∑ v ∈ (Finset.range n).filter (fun v => c v = j),
      es.countP fun e => e.1 = v ∨ e.2 = v) = (edgeEnds es).countP (fun v => c v = j) := by
  induction es with
  | nil => simp [edgeEnds]
  | cons e es ih =>
    obtain ⟨ha, hb, hab⟩ := h e (by simp)
    have splitEnds (v : ℕ) : (if e.1 = v ∨ e.2 = v then 1 else 0 : ℕ) =
        (if e.1 = v then 1 else 0) + (if e.2 = v then 1 else 0) := by
      split_ifs <;> omega
    simp only [List.countP_cons, decide_eq_true_eq, splitEnds, Finset.sum_add_distrib,
      ih (fun a ha => h a (by simp [ha])), Finset.sum_ite_eq, Finset.mem_filter,
      Finset.mem_range, ha, hb, true_and]
    simp only [edgeEnds, List.flatMap_cons, List.cons_append, List.nil_append, List.countP_cons,
      decide_eq_true_eq]
    omega

-- Each incidence contributes one edge end, so a cluster of volume `d` contributes `d²`
-- ordered pairs. Grouping the equal-label pairs by label gives the sum of squared volumes.
private theorem modularity_scaled {i : ModularityMaximizationInstance} (hw : WellFormed i)
    (c : ℕ → ℕ) :
    modularity i c = (sameCount i.2.1 c : ℚ) / i.2.1.length -
      (sameCount (edgeEnds i.2.1 ×ˢ edgeEnds i.2.1) c : ℚ) / (2 * i.2.1.length) ^ 2 := by
  let s := (Finset.range i.1).image c
  have h (e) (he : e ∈ i.2.1) := hw.1.2 e he
  have hv {v : ℕ} (hv : v ∈ edgeEnds i.2.1) : c v ∈ s := by
    obtain ⟨e, he, rfl | rfl⟩ := mem_edgeEnds.mp hv
    · exact Finset.mem_image_of_mem c (Finset.mem_range.mpr (h e he).1)
    · exact Finset.mem_image_of_mem c (Finset.mem_range.mpr (h e he).2.1)
  have he := sameCount_split i.2.1 c s fun e ha =>
    Finset.mem_image_of_mem c (Finset.mem_range.mpr (h e ha).1)
  have hp := sameCount_split (edgeEnds i.2.1 ×ˢ edgeEnds i.2.1) c s fun ⟨_, _⟩ ha =>
    hv (List.mem_product.mp ha).1
  have hd := clusterDegree i.2.1 i.1 (fun e ha =>
    ⟨(h e ha).1, (h e ha).2.1, (h e ha).2.2.1⟩) c
  rw [← he, ← hp, modularity, Finset.sum_sub_distrib]
  simp only [Nat.cast_sum, Finset.sum_div, sameCount_product, Nat.cast_mul, degree, hd, sq,
    div_mul_div_comm, s]

private def scaledTest (m d t p r q : ℕ) : Prop :=
  4 * m * m * p + t * q ≤ 4 * m * m * r + 4 * m * d * q

private theorem scaledTest_iff {i : ModularityMaximizationInstance} (hw : WellFormed i)
    (c : ℕ → ℕ) :
    scaledTest i.2.1.length (sameCount i.2.1 c) (sameCount (edgeEnds i.2.1 ×ˢ edgeEnds i.2.1) c)
        i.2.2.1.1 i.2.2.1.2 i.2.2.2 ↔
      ((i.2.2.1.1 : ℚ) - i.2.2.1.2) / i.2.2.2 ≤ modularity i c := by
  rw [modularity_scaled hw, scaledTest]
  have hm : 0 < (i.2.1.length : ℚ) := by exact_mod_cast List.length_pos_iff.mpr hw.2.1
  have hq : 0 < (i.2.2.2 : ℚ) := by exact_mod_cast hw.2.2
  rw [← Nat.cast_le (α := ℚ)]
  push_cast
  field_simp
  constructor <;> intro h <;> linarith

/-! ### Compress labels on the support of the graph -/

-- The binary vertex count can be exponentially large. Both counts depend only on endpoints,
-- so replace each endpoint label by its first position in the list of `2m` labels. This
-- preserves equality and uses at most `2m` copies of each of at most `2m` distinct vertices.
private def labelBag (vs : List ℕ) (c : ℕ → ℕ) : List ℕ :=
  vs.dedup.flatMap fun v => List.replicate ((vs.map c).idxOf (c v)) v

private theorem labelBag_count {vs : List ℕ} (c : ℕ → ℕ) {v : ℕ} (hv : v ∈ vs) :
    (labelBag vs c).count v = (vs.map c).idxOf (c v) := by
  rw [labelBag, List.count_flatMap, ← List.sum_toFinset _ (List.nodup_dedup vs)]
  simp only [Function.comp_apply, List.count_replicate, beq_iff_eq, Finset.sum_ite_eq',
    List.mem_toFinset, List.mem_dedup, hv, ite_true]

private theorem sameCount_congr (vs : List ℕ) (c : ℕ → ℕ) (es : List (ℕ × ℕ))
    (h : ∀ e ∈ es, e.1 ∈ vs ∧ e.2 ∈ vs) :
    sameCount es (fun v => (labelBag vs c).count v) = sameCount es c := by
  refine List.countP_congr fun e he => ?_
  obtain ⟨ha, hb⟩ := h e he
  simp only [decide_eq_true_eq, labelBag_count c ha, labelBag_count c hb]
  exact List.idxOf_inj (List.mem_map_of_mem ha)

private theorem labelBag_length {x : List Bool} {i : ModularityMaximizationInstance}
    (hx : bitDecode x = some i) (hw : WellFormed i) (c : ℕ → ℕ) :
    (bitEncode (labelBag (edgeEnds i.2.1) c)).length ≤
      (2 * x.length) * (2 * x.length) * (2 * (x.length + 1) + 1) := by
  let vs := edgeEnds i.2.1
  have hlen : vs.length ≤ 2 * x.length := by
    have ends (es : List (ℕ × ℕ)) : (edgeEnds es).length = 2 * es.length := by
      induction es with
      | nil => rfl
      | cons a es ih =>
        simp only [edgeEnds, List.flatMap_cons, List.length_append, List.length_cons,
          List.length_nil] at ih ⊢
        omega
    exact (ends i.2.1).le.trans (Nat.mul_le_mul_left 2 (decoded_middle_list_length_le hx))
  have hsize : i.1.size ≤ x.length + 1 := by
    have hn : decodeNat (firstFrame x) = i.1 := Option.some.inj (decode_pair_fields hx).1
    rw [← hn, ← BinaryNatEncoding.length_encodeNat, ← normalizeNat_eq_encode_decode]
    have := length_frames x
    have := length_normalizeNat_le (firstFrame x)
    omega
  refine (list_nat_encode_length_le (labelBag vs c) (x.length + 1) ?_).trans
    (Nat.mul_le_mul_right _ ?_)
  · intro a ha
    obtain ⟨v, hv, hr⟩ := List.mem_flatMap.mp ha
    obtain ⟨e, he, hv'⟩ := mem_edgeEnds.mp (List.mem_dedup.mp hv)
    obtain ⟨h₁, h₂, _⟩ := hw.1.2 e he
    have := (List.mem_replicate.mp hr).2
    exact (Nat.size_le_size (show a ≤ i.1 by omega)).trans hsize
  · rw [labelBag, List.length_flatMap]
    refine (List.sum_le_length_nsmul _ (2 * x.length) ?_).trans ?_
    · intro k hk
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hk
      rw [List.length_replicate]
      exact List.idxOf_le_length.trans ((List.length_map ..).le.trans hlen)
    · rw [smul_eq_mul, List.length_map]
      exact Nat.mul_le_mul_right _ ((List.dedup_sublist vs).length_le.trans hlen)

/-! ### Concatenating outputs over actual input frames -/

private def sweepFrames (f : Bits → Bits → Bits) (z xs : Bits) : Bits :=
  (List.range (marks [true] xs).length).flatMap fun k => f z (frameAt (encodeNat k) xs)

private theorem sweepFrames_decode {α : Type} [BitstringEncoding α] {xs : Bits} {as : List α}
    (hx : bitDecode xs = some as) {f : Bits → Bits → Bits} {z : Bits} {g : α → Bits}
    (hf : ∀ b a, bitDecode b = some a → f z b = g a) : sweepFrames f z xs = as.flatMap g := by
  obtain ⟨ps, rfl, hp⟩ := MinimumEquivalentDigraph.list_frames hx
  have hmap : (List.range ps.length).map (fun k => ps.getD k []) = ps := by
    apply List.ext_getElem (by simp)
    intro k _ hk
    simp [hk]
  simp only [sweepFrames, marks_frames, List.flatten_replicate_singleton, List.length_replicate,
    frameAt, undelimitBlocks_flatten_delimit, decode_encodeNat]
  rw [← List.flatMap_map (fun k => ps.getD k []) (f z), hmap]
  clear hx hmap
  induction hp with
  | nil => rfl
  | cons h _ ih => simp [hf _ _ h, ih]

private theorem polyBitLength {u : Bits → Bits} (hu : IsPolyTime u) :
    IsPolyTime fun s => encodeNat (u s).length := by
  convert (hu.comp CardinalitySubsetSum.polyFramedLength).comp polyFirstFrame using 2 with s
  simpa only [List.append_nil, Function.comp_apply] using
    (firstFrame_delimit (encodeNat (u s).length) []).symm

private theorem polySweepFrames {f : Bits → Bits → Bits} {z xs : Bits → Bits}
    (hf : IsPolyTime fun s => f (firstFrame s) (afterFrame s))
    (hz : IsPolyTime z) (hx : IsPolyTime xs) :
    IsPolyTime fun s => sweepFrames f (z s) (xs s) := by
  have hm : IsPolyTime (marks [true]) := polyBlocks _ _ _
  let body (k r : Bits) := f (firstFrame r) (frameAt (encodeNat k.length) (afterFrame r))
  have hb : IsPolyTime fun s => body (firstFrame s) (afterFrame s) := by
    have h := (polyPack (polyAfterFrame.comp polyFirstFrame)
      (polyFrameAt (polyBitLength polyFirstFrame) (polyAfterFrame.comp polyAfterFrame))).comp hf
    simpa only [Function.comp_def, firstFrame_delimit, afterFrame_delimit] using h
  simpa only [sweepFrames, body, List.length_replicate, firstFrame_delimit, afterFrame_delimit,
    Function.comp_apply] using polyTabulate (hx.comp hm) (polyPack hz hx) hb

/-! ### Counting matching endpoints on bit strings -/

private def bagColour (w a : Bits) :=
  encodeNat (sweepFrames (fun v b => if decide (decodeNat b = decodeNat v) then [true] else [])
    a w).length

private theorem bagColour_eq {w : Bits} {l : List ℕ} (hw : bitDecode w = some l) (a : Bits) :
    decodeNat (bagColour w a) = l.count (decodeNat a) := by
  rw [bagColour, decode_encodeNat, sweepFrames_decode hw
    (g := fun b => if b = decodeNat a then [true] else []) (by
      intro b v hb
      simp [show decodeNat b = v from Option.some.inj hb])]
  clear hw
  induction l with
  | nil => rfl
  | cons b bs ih =>
    by_cases hb : b = decodeNat a <;> simp [hb, ih]

private theorem polyBagColour {w a : Bits → Bits} (hw : IsPolyTime w) (ha : IsPolyTime a) :
    IsPolyTime fun s => bagColour (w s) (a s) :=
  polyBitLength (polySweepFrames (f := fun v b =>
    if decide (decodeNat b = decodeNat v) then [true] else [])
    (polyIte (polyNatEq polyAfterFrame polyFirstFrame) (polyConst [true]) (polyConst [])) ha hw)

private def rawEnds (es : Bits) : Bits :=
  sweepFrames (fun _ e => delimit (normalizeNat (firstFrame e)) ++
    delimit (normalizeNat (afterFrame e))) [] es

private theorem rawEnds_decode {es : Bits} {E : List (ℕ × ℕ)} (he : bitDecode es = some E) :
    rawEnds es = bitEncode (edgeEnds E) := by
  rw [rawEnds, sweepFrames_decode he (g := fun e =>
    delimit (encodeNat e.1) ++ delimit (encodeNat e.2)) (by
      intro b e hb
      obtain ⟨h₁, h₂⟩ := decode_pair_fields hb
      simp only [normalizeNat_eq_encode_decode, Option.some.inj h₁, Option.some.inj h₂])]
  change _ = (((edgeEnds E).map bitEncode).map delimit).flatten
  clear he
  induction E with
  | nil => rfl
  | cons e es ih => simpa [edgeEnds, List.append_assoc] using ih

private def matchingMark (w a b : Bits) : Bits :=
  if decide (decodeNat (bagColour w a) = decodeNat (bagColour w b)) then [true] else []

private def internalMarks (w es : Bits) : Bits :=
  sweepFrames (fun l e => matchingMark l (firstFrame e) (afterFrame e)) w es

private def pairMarks (w vs : Bits) : Bits :=
  sweepFrames (fun z a => sweepFrames
    (fun u b => matchingMark (afterFrame u) (firstFrame u) b)
    (delimit a ++ firstFrame z) (afterFrame z)) (delimit w ++ vs) vs

private theorem matchingMark_length (ps : List (ℕ × ℕ)) (c : ℕ → ℕ) :
    (ps.flatMap fun e => if c e.1 = c e.2 then [true] else []).length = sameCount ps c := by
  unfold sameCount
  induction ps with
  | nil => rfl
  | cons e es ih =>
    by_cases h : c e.1 = c e.2 <;> simp [h, ih, add_comm]

private theorem internalMarks_length {w es : Bits} {l : List ℕ} {E : List (ℕ × ℕ)}
    (hw : bitDecode w = some l) (he : bitDecode es = some E) :
    (internalMarks w es).length = sameCount E (fun v => l.count v) := by
  rw [internalMarks, ← matchingMark_length]
  congr 1
  apply sweepFrames_decode he
  intro b e hb
  obtain ⟨h₁, h₂⟩ := decode_pair_fields hb
  simp only [matchingMark, bagColour_eq hw, Option.some.inj h₁, Option.some.inj h₂,
    decide_eq_true_eq]

private theorem pairMarks_length {w vs : Bits} {l V : List ℕ}
    (hw : bitDecode w = some l) (hv : bitDecode vs = some V) :
    (pairMarks w vs).length = sameCount (V ×ˢ V) (fun v => l.count v) := by
  rw [pairMarks, ← matchingMark_length]
  congr 1
  change _ = (V.flatMap fun a => V.map (fun b => (a, b))).flatMap _
  rw [List.flatMap_assoc]
  apply sweepFrames_decode hv
  intro a u hu
  rw [List.flatMap_map, firstFrame_delimit, afterFrame_delimit]
  apply sweepFrames_decode hv
  intro b v h
  simp only [matchingMark, firstFrame_delimit, afterFrame_delimit, bagColour_eq hw,
    Option.some.inj hu, Option.some.inj h, decide_eq_true_eq]

private theorem polyMatchEnds {w a b : Bits → Bits}
    (hw : IsPolyTime w) (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => matchingMark (w s) (a s) (b s) :=
  polyIte (polyNatEq (polyBagColour hw ha) (polyBagColour hw hb)) (polyConst [true]) (polyConst [])

private theorem polyPairMarks {w vs : Bits → Bits} (hw : IsPolyTime w) (hv : IsPolyTime vs) :
    IsPolyTime fun s => pairMarks (w s) (vs s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  unfold pairMarks
  apply polySweepFrames _ (polyPack hw hv) hv
  apply polySweepFrames _ (polyPack hA (hF.comp hF)) (hF.comp hA)
  exact polyMatchEnds (hF.comp hA) (hF.comp hF) hA

/-! ### The graph and threshold checks -/

private def edgeGuard (z e : Bits) : Bool :=
  let a := firstFrame e
  let b := afterFrame e
  let n := firstFrame z
  decide (decodeNat a < decodeNat n) && decide (decodeNat b < decodeNat n) &&
    !decide (decodeNat a = decodeNat b) &&
    !anyF (fun t f => decide (decodeNat (firstFrame f) = decodeNat (afterFrame t)) &&
      decide (decodeNat (afterFrame f) = decodeNat (firstFrame t))) e (afterFrame z)

private def rawGraphCheck (n es q : Bits) : Bool :=
  BanksWinner.nodupRaw false es && allF edgeGuard (delimit n ++ es) es && frameLt [] es &&
    decide (0 < decodeNat q)

private theorem rawGraphCheck_iff {i : ModularityMaximizationInstance} {n es q : Bits}
    (hn : decodeNat n = i.1) (he : bitDecode es = some i.2.1) (hq : decodeNat q = i.2.2.2) :
    rawGraphCheck n es q = true ↔ WellFormed i := by
  let ok (e : ℕ × ℕ) := decide (e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ i.2.1)
  have guardEq (b : Bits) (e : ℕ × ℕ) (hb : bitDecode b = some e) :
      edgeGuard (delimit n ++ es) b = ok e := by
    obtain ⟨ha, hc⟩ := decode_pair_fields hb
    simp only [edgeGuard, firstFrame_delimit, afterFrame_delimit]
    rw [anyF_decode he (Q := fun f => decide (f = (e.2, e.1))) (by
      intro t f ht
      obtain ⟨h₁, h₂⟩ := decode_pair_fields ht
      simp [Option.some.inj h₁, Option.some.inj h₂, Option.some.inj ha, Option.some.inj hc,
        Prod.ext_iff])]
    rw [Bool.eq_iff_iff]
    have rev : (i.2.1.any fun f => decide (f = (e.2, e.1))) = true ↔ (e.2, e.1) ∈ i.2.1 := by
      rw [List.any_eq_true]
      simp only [decide_eq_true_eq, exists_eq_right]
    simp only [ok, hn, Option.some.inj ha, Option.some.inj hc, Bool.and_eq_true,
      Bool.not_eq_true', Bool.eq_false_iff, rev, decide_eq_true_eq, ne_eq, and_assoc]
  rw [rawGraphCheck, BanksWinner.nodupRaw_pair he, allF_decode he guardEq,
    frameLt_decode he, hq]
  simp [ok, WellFormed, List.length_pos_iff, show decodeNat [] = 0 from rfl, and_assoc]

private theorem polyRawGraphCheck {n es q : Bits → Bits}
    (hn : IsPolyTime n) (he : IsPolyTime es) (hq : IsPolyTime q) :
    IsPolyTime fun s => rawGraphCheck (n s) (es s) (q s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have ha := hA.comp hF
  have hb := hA.comp hA
  have hh := hF.comp hF
  have hrev := polyAnyF (P := fun t f =>
    decide (decodeNat (firstFrame f) = decodeNat (afterFrame t)) &&
    decide (decodeNat (afterFrame f) = decodeNat (firstFrame t)))
    (combine Bool.and (polyNatEq ha (hF.comp hA)) (polyNatEq hb hh)) hA (hF.comp hA)
  have hg : IsPolyTime fun s => edgeGuard (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and (combine Bool.and (polyNatLt ha hh) (polyNatLt hb hh))
      (polyNotB (polyNatEq ha hb))) (polyNotB hrev)
  have hvalid := combine Bool.and (BanksWinner.polyNodupRaw false he)
    (polyAllF hg (polyPack hn he) he)
  exact combine Bool.and (combine Bool.and hvalid (polyFrameLt (polyConst []) he))
    (polyNatLt (polyConst []) hq)

-- Clear the positive denominator `4 m² q` and move both negative terms to the other side.
private def rawScore (w es p r q : Bits) : Bool :=
  let m := (marks [true] es).length
  let d := (internalMarks w es).length
  let t := (pairMarks w (rawEnds es)).length
  !decide (4 * m * m * decodeNat r + 4 * m * d * decodeNat q <
    4 * m * m * decodeNat p + t * decodeNat q)

private theorem rawScore_iff {w es : Bits} {l : List ℕ} {E : List (ℕ × ℕ)}
    (hw : bitDecode w = some l) (he : bitDecode es = some E) (p r q : Bits) :
    rawScore w es p r q = true ↔ scaledTest E.length (sameCount E (fun v => l.count v))
      (sameCount (edgeEnds E ×ˢ edgeEnds E) (fun v => l.count v))
      (decodeNat p) (decodeNat r) (decodeNat q) := by
  have hm : (marks [true] es).length = E.length := by
    obtain ⟨ps, rfl, hp⟩ := MinimumEquivalentDigraph.list_frames he
    rw [marks_frames, List.flatten_replicate_singleton, List.length_replicate, hp.length_eq]
  simp only [rawScore, hm, internalMarks_length hw he, rawEnds_decode he,
    pairMarks_length hw (bitDecode_bitEncode (edgeEnds E)), Bool.not_eq_true',
    decide_eq_false_iff_not, not_lt, scaledTest]

private theorem polyRawScore {w es p r q : Bits → Bits} (hw : IsPolyTime w) (he : IsPolyTime es)
    (hp : IsPolyTime p) (hr : IsPolyTime r) (hq : IsPolyTime q) :
    IsPolyTime fun s => rawScore (w s) (es s) (p s) (r s) (q s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have norm := NormalizeMachine.isPolyTime_normalizeNat
  have hv : IsPolyTime fun s => rawEnds (es s) := by
    unfold rawEnds
    apply polySweepFrames _ (polyConst []) he
    exact polyPack ((hA.comp hF).comp norm) (((hA.comp hA).comp norm).comp polyDelimit)
  have hi : IsPolyTime fun s => internalMarks (w s) (es s) := by
    unfold internalMarks
    apply polySweepFrames _ hw he
    exact polyMatchEnds hF (hA.comp hF) (hA.comp hA)
  have hmark : IsPolyTime (marks [true]) := polyBlocks _ _ _
  have hm := polyBitLength (he.comp hmark)
  have h4 := polyEncodeMul (polyConst (encodeNat 4)) hm
  have hden := polyEncodeMul h4 hm
  have hpos := polyEncodeMul (polyEncodeMul h4 (polyBitLength hi)) hq
  have hneg := polyEncodeMul (polyBitLength (polyPairMarks hw hv)) hq
  have h := polyNotB (polyNatLt (polyEncodeAdd (polyEncodeMul hden hr) hpos)
    (polyEncodeAdd (polyEncodeMul hden hp) hneg))
  simpa only [rawScore, Function.comp_apply, decode_encodeNat] using h

/-! ### The verifier -/

private def modularityFields (x w : Bits) : Bool :=
  let es := firstFrame (afterFrame x)
  let k := afterFrame (afterFrame x)
  let pr := firstFrame k
  let q := afterFrame k
  rawGraphCheck (firstFrame x) es q && rawScore w es (firstFrame pr) (afterFrame pr) q

private theorem modularityFields_iff {x w : Bits} {i : ModularityMaximizationInstance} {l : List ℕ}
    (hx : bitDecode x = some i) (hw : bitDecode w = some l) :
    modularityFields x w = true ↔ WellFormed i ∧
      scaledTest i.2.1.length (sameCount i.2.1 (fun v => l.count v))
        (sameCount (edgeEnds i.2.1 ×ˢ edgeEnds i.2.1) (fun v => l.count v))
        i.2.2.1.1 i.2.2.1.2 i.2.2.2 := by
  obtain ⟨hn, hrest⟩ := decode_pair_fields hx
  obtain ⟨he, hk⟩ := decode_pair_fields hrest
  obtain ⟨hpr, hq⟩ := decode_pair_fields hk
  obtain ⟨hp, hr⟩ := decode_pair_fields hpr
  simp only [modularityFields, Bool.and_eq_true,
    rawGraphCheck_iff (i := i) (Option.some.inj hn) he (Option.some.inj hq),
    rawScore_iff hw he, Option.some.inj hp, Option.some.inj hr, Option.some.inj hq]

private def verifyModularity (a : Bits × Bits) : Bool :=
  (bitDecode (α := ModularityMaximizationInstance) a.1).isSome &&
    (bitDecode (α := List ℕ) a.2).isSome && modularityFields a.1 a.2

private theorem polyVerifyModularity : IsPolyTime verifyModularity := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have he := (hx.comp polyAfterFrame).comp polyFirstFrame
  have hk := (hx.comp polyAfterFrame).comp polyAfterFrame
  have hpr := hk.comp polyFirstFrame
  have hq := hk.comp polyAfterFrame
  have hn := polyDecodable_nat
  have hpair := polyDecodable_prod hn hn
  have hi : PolyDecodable ModularityMaximizationInstance :=
    polyDecodable_prod hn (polyDecodable_prod (polyDecodable_list hpair)
      (polyDecodable_prod hpair hn))
  have h := combine Bool.and (combine Bool.and (hi _ hx) (polyDecodable_list hn _ hw))
    (combine Bool.and (polyRawGraphCheck (hx.comp polyFirstFrame) he hq)
      (polyRawScore hw he (hpr.comp polyFirstFrame) (hpr.comp polyAfterFrame) hq))
  refine polyFromRaw h ?_
  rintro ⟨x, w⟩
  simp only [show bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w from rfl,
    Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
    verifyModularity, modularityFields]

/-- **MODULARITY MAXIMIZATION belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem modularityMaximization_mem_NP :
    modularityMaximizationDec ∈ Cslib.Complexity.NP := by
  classical
  let n := (Polynomial.X : Polynomial ℕ)
  refine ⟨(2 * n) * (2 * n) * (2 * (n + 1) + 1), verifyModularity, polyVerifyModularity,
    fun x => ?_⟩
  cases hx : bitDecode (α := ModularityMaximizationInstance) x with
  | none => simp [modularityMaximizationDec, verifyModularity, hx]
  | some i =>
    simp only [modularityMaximizationDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, c, hc⟩
      let vs := edgeEnds i.2.1
      refine ⟨bitEncode (labelBag vs c), by simpa [n] using labelBag_length hx hw c, ?_⟩
      have he (e) (ha : e ∈ i.2.1) : e.1 ∈ vs ∧ e.2 ∈ vs :=
        ⟨mem_edgeEnds.mpr ⟨e, ha, Or.inl rfl⟩, mem_edgeEnds.mpr ⟨e, ha, Or.inr rfl⟩⟩
      have hp (e) (ha : e ∈ vs ×ˢ vs) : e.1 ∈ vs ∧ e.2 ∈ vs := List.mem_product.mp ha
      simp only [verifyModularity, hx, bitDecode_bitEncode, Option.isSome_some, Bool.true_and]
      refine (modularityFields_iff hx (bitDecode_bitEncode _)).mpr ⟨hw, ?_⟩
      rw [sameCount_congr vs c _ he, sameCount_congr vs c _ hp]
      exact (scaledTest_iff hw c).mpr hc
    · rintro ⟨w, _, h⟩
      simp only [verifyModularity, hx, Option.isSome_some, Bool.true_and, Bool.and_eq_true,
        Option.isSome_iff_exists] at h
      obtain ⟨⟨l, hl⟩, hfields⟩ := h
      obtain ⟨hw, hs⟩ := (modularityFields_iff hx hl).mp hfields
      exact ⟨hw, fun v => l.count v, (scaledTest_iff hw _).mp hs⟩

end MetaMathlibExt.Complexity.NPComplete.ModularityMaximization
