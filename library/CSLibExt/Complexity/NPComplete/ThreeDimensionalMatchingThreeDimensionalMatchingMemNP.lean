/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.ThreeDimensionalMatchingDefs
import CSLibExt.Complexity.NPComplete.BanksWinnerMemNP
import CSLibExt.Complexity.NPComplete.KFacilityLocationMemNP
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Data.List.Perm.Subperm

/-!
# 3-DIMENSIONAL MATCHING belongs to NP

This module proves `threeDimensionalMatching_mem_NP`. The certificate contains a matching and
its three projections. Framed list scans check membership, length, coordinate bounds and
non-repetition. All loops range over lists rather than binary part sizes.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ThreeDimensionalMatching

section Helpers

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

private abbrev Entry := ℕ × ℕ × ℕ
private abbrev Bits := List Bool
private abbrev Certificate := List Entry × List ℕ × List ℕ × List ℕ

private def coord : Fin 3 → Entry → ℕ
  | 0, t => t.1
  | 1, t => t.2.1
  | 2, t => t.2.2

private def field : Fin 3 → Bits → Bits
  | 0, s => firstFrame s
  | 1, s => firstFrame (afterFrame s)
  | 2, s => afterFrame (afterFrame s)

private theorem field_eq (k : Fin 3) {s : Bits} {t : Entry}
    (h : bitDecode s = some t) : decodeNat (field k s) = coord k t := by
  obtain ⟨ha, hb⟩ := decode_pair_fields h
  obtain ⟨hb, hc⟩ := decode_pair_fields hb
  fin_cases k
  · exact Option.some.inj ha
  · exact Option.some.inj hb
  · exact Option.some.inj hc

private theorem polyField (k : Fin 3) : IsPolyTime (field k) := by
  fin_cases k
  · exact polyFirstFrame
  · exact polyAfterFrame.comp polyFirstFrame
  · exact polyAfterFrame.comp polyAfterFrame

private theorem axis_iff {n : ℕ} {M : List Entry} (hlen : M.length = n)
    (f : Entry → ℕ) (hb : ∀ t ∈ M, f t < n) :
    (M.map f).Nodup ↔ ∀ a < n, ∃! t ∈ M, f t = a := by
  have hsub : M.map f ⊆ List.range n := by
    intro a ha
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ha
    exact List.mem_range.mpr (hb t ht)
  constructor
  · intro hn
    have hp := (hn.subperm hsub).perm_of_length_le (by simp [hlen])
    intro a ha
    obtain ⟨t, ht, he⟩ := List.mem_map.mp (hp.mem_iff.mpr (List.mem_range.mpr ha))
    exact ⟨t, ⟨ht, he⟩, fun u hu => List.inj_on_of_nodup_map hn hu.1 ht (hu.2.trans he.symm)⟩
  · intro h
    have hs : List.range n ⊆ M.map f := by
      intro a ha
      obtain ⟨t, ht, _⟩ := h a (List.mem_range.mp ha)
      exact List.mem_map.mpr ⟨t, ht.1, ht.2⟩
    have hp := ((List.nodup_range (n := n)).subperm hs).perm_of_length_le (by simp [hlen])
    exact hp.nodup_iff.mp (List.nodup_range (n := n))

private def Checked (i : ThreeDimensionalMatchingInstance) (c : Certificate) : Prop :=
  WellFormed i ∧ (∀ t ∈ c.1, t ∈ i.2) ∧ c.1.length = i.1 ∧
    c.1.map (coord 0) = c.2.1 ∧ c.2.1.Nodup ∧
    c.1.map (coord 1) = c.2.2.1 ∧ c.2.2.1.Nodup ∧
    c.1.map (coord 2) = c.2.2.2 ∧ c.2.2.2.Nodup

private theorem checked_iff (i : ThreeDimensionalMatchingInstance) :
    (∃ c, Checked i c) ↔ WellFormed i ∧ ThreeDimensionalMatchingFeasible i := by
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨M, X, Y, Z⟩ := c
    dsimp only [Checked] at hc
    obtain ⟨hw, hm, hl, rfl, hx, rfl, hy, rfl, hz⟩ := hc
    have hs := (List.Nodup.of_map _ hx).subperm hm
    obtain ⟨L, hp, hL⟩ := hs
    have bounds (k : Fin 3) : ∀ t ∈ M, coord k t < i.1 := by
      intro t ht
      have h := hw t (hm t ht)
      fin_cases k
      · exact h.1
      · exact h.2.1
      · exact h.2.2
    have h0 := (axis_iff hl (coord 0) (bounds 0)).mp hx
    have h1 := (axis_iff hl (coord 1) (bounds 1)).mp hy
    have h2 := (axis_iff hl (coord 2) (bounds 2)).mp hz
    refine ⟨hw, L, hL, hp.length_eq.trans hl, ?_, ?_, ?_⟩
    · simpa only [coord, hp.mem_iff] using h0
    · simpa only [coord, hp.mem_iff] using h1
    · simpa only [coord, hp.mem_iff] using h2
  · rintro ⟨hw, M, hs, hl, hx, hy, hz⟩
    have bounds (k : Fin 3) : ∀ t ∈ M, coord k t < i.1 := by
      intro t ht
      have h := hw t (hs.subset ht)
      fin_cases k
      · exact h.1
      · exact h.2.1
      · exact h.2.2
    refine ⟨(M, M.map (coord 0), M.map (coord 1), M.map (coord 2)), hw,
      fun _ ht => hs.subset ht, hl, rfl, ?_, rfl, ?_, rfl, ?_⟩
    · exact (axis_iff hl (coord 0) (bounds 0)).mpr hx
    · exact (axis_iff hl (coord 1) (bounds 1)).mpr hy
    · exact (axis_iff hl (coord 2) (bounds 2)).mpr hz

private def equalRaw (a b : Bits) : Bool :=
  decide (decodeNat (field 0 a) = decodeNat (field 0 b)) &&
    decide (decodeNat (field 1 a) = decodeNat (field 1 b)) &&
    decide (decodeNat (field 2 a) = decodeNat (field 2 b))

private theorem equalRaw_eq {a b : Bits} {t u : Entry}
    (ha : bitDecode a = some t) (hb : bitDecode b = some u) :
    equalRaw a b = decide (t = u) := by
  simp [equalRaw, field_eq _ ha, field_eq _ hb, coord, Prod.ext_iff, Bool.decide_and,
    Bool.and_assoc]

private theorem polyEqual {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => equalRaw (a s) (b s) :=
  combine Bool.and (combine Bool.and
    (polyNatEq (ha.comp (polyField 0)) (hb.comp (polyField 0)))
    (polyNatEq (ha.comp (polyField 1)) (hb.comp (polyField 1))))
    (polyNatEq (ha.comp (polyField 2)) (hb.comp (polyField 2)))

private def belowRaw (N t : Bits) : Bool :=
  decide (decodeNat (field 0 t) < decodeNat N) &&
    decide (decodeNat (field 1 t) < decodeNat N) &&
    decide (decodeNat (field 2 t) < decodeNat N)

private theorem belowRaw_eq (N : Bits) {s : Bits} {t : Entry}
    (h : bitDecode s = some t) :
    belowRaw N s = decide (t.1 < decodeNat N ∧ t.2.1 < decodeNat N ∧
      t.2.2 < decodeNat N) := by
  simp [belowRaw, field_eq _ h, coord, Bool.decide_and, Bool.and_assoc]

private theorem polyBelow : IsPolyTime fun s => belowRaw (firstFrame s) (afterFrame s) :=
  combine Bool.and (combine Bool.and
    (polyNatLt (polyAfterFrame.comp (polyField 0)) polyFirstFrame)
    (polyNatLt (polyAfterFrame.comp (polyField 1)) polyFirstFrame))
    (polyNatLt (polyAfterFrame.comp (polyField 2)) polyFirstFrame)

private def axisRaw (k : Fin 3) (M X : Bits) : Bool :=
  all2 (fun _ t a => decide (decodeNat (field k t) = decodeNat a)) [] M X &&
    BanksWinner.nodupRaw true X

private theorem zip_eq_iff (f : Entry → ℕ) (M : List Entry) (X : List ℕ) :
    (M.length = X.length ∧ ∀ p ∈ M.zip X, f p.1 = p.2) ↔ M.map f = X := by
  induction M generalizing X with
  | nil => cases X <;> simp
  | cons t M ih =>
    cases X with
    | nil => simp
    | cons a X =>
      simp only [List.length_cons, Nat.add_right_cancel_iff, List.zip_cons_cons,
        List.forall_mem_cons, List.map_cons, List.cons.injEq]
      rw [and_left_comm, ih]

private theorem axisRaw_eq (k : Fin 3) {mr xr : Bits} {M : List Entry} {X : List ℕ}
    (hm : bitDecode mr = some M) (hx : bitDecode xr = some X) :
    axisRaw k mr xr = true ↔ M.map (coord k) = X ∧ X.Nodup := by
  rw [axisRaw, all2_decode hm hx (Q := fun t a => decide (coord k t = a))]
  · simp only [BanksWinner.nodupRaw_nat hx, Bool.and_eq_true, decide_eq_true_eq,
      List.all_eq_true]
    rw [zip_eq_iff]
  · intro t a u v ht ha
    rw [field_eq k ht, show decodeNat a = v from Option.some.inj ha]

private theorem polyAxis (k : Fin 3) {M X : Bits → Bits} (hm : IsPolyTime M)
    (hx : IsPolyTime X) : IsPolyTime fun s => axisRaw k (M s) (X s) :=
  combine Bool.and (polyAll2 (polyNatEq ((polyAfterFrame.comp polyFirstFrame).comp
    (polyField k)) (polyAfterFrame.comp polyAfterFrame)) (polyConst []) hm hx)
    (BanksWinner.polyNodupRaw true hx)

private def check (x w : Bits) : Bool :=
  allF belowRaw (firstFrame x) (afterFrame x) &&
    allF (fun T t => anyF equalRaw t T) (afterFrame x) (firstFrame w) &&
    frameCountEq (firstFrame x) (firstFrame w) &&
    axisRaw 0 (firstFrame w) (firstFrame (afterFrame w)) &&
    axisRaw 1 (firstFrame w) (firstFrame (afterFrame (afterFrame w))) &&
    axisRaw 2 (firstFrame w) (afterFrame (afterFrame (afterFrame w)))

private theorem check_iff {x w : Bits} {i : ThreeDimensionalMatchingInstance} {c : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    check x w = true ↔ Checked i c := by
  obtain ⟨hn, ht⟩ := decode_pair_fields hx
  obtain ⟨hm, hr⟩ := decode_pair_fields hw
  obtain ⟨hX, hr⟩ := decode_pair_fields hr
  obtain ⟨hY, hZ⟩ := decode_pair_fields hr
  have en : decodeNat (firstFrame x) = i.1 := Option.some.inj hn
  have bounds := allF_decode ht (c := firstFrame x) (P := belowRaw)
    (Q := fun t => decide (t.1 < i.1 ∧ t.2.1 < i.1 ∧ t.2.2 < i.1))
    (fun _ _ h => by rw [belowRaw_eq _ h, en])
  have member := allF_decode hm (c := afterFrame x)
    (P := fun T t => anyF equalRaw t T) (Q := fun t => decide (t ∈ i.2)) (by
      intro s t hs
      rw [anyF_decode ht (Q := fun u => decide (t = u)) (fun _ _ hu => equalRaw_eq hs hu)]
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨u, hu, rfl⟩; exact hu
      · intro ht; exact ⟨t, ht, rfl⟩)
  simp only [check, bounds, member, frameCountEq_decode hm, en, Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true, axisRaw_eq 0 hm hX, axisRaw_eq 1 hm hY,
    axisRaw_eq 2 hm hZ, Checked, WellFormed]
  tauto

private theorem polyCheck {x w : Bits → Bits} (hx : IsPolyTime x) (hw : IsPolyTime w) :
    IsPolyTime fun s => check (x s) (w s) := by
  have hn := hx.comp polyFirstFrame
  have ht := hx.comp polyAfterFrame
  have hm := hw.comp polyFirstFrame
  have hr := hw.comp polyAfterFrame
  have ha := polyAnyF (polyEqual polyFirstFrame polyAfterFrame) polyAfterFrame polyFirstFrame
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (polyAllF polyBelow hn ht) (polyAllF ha ht hm))
      (polyFrameCountEq hn hm)) (polyAxis 0 hm (hr.comp polyFirstFrame)))
      (polyAxis 1 hm ((hr.comp polyAfterFrame).comp polyFirstFrame)))
      (polyAxis 2 hm ((hr.comp polyAfterFrame).comp polyAfterFrame))

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := ThreeDimensionalMatchingInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && check q.1 q.2

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have he := polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have hl := polyDecodable_list polyDecodable_nat
  have hi := polyDecodable_prod polyDecodable_nat (polyDecodable_list he)
  have hc := polyDecodable_prod (polyDecodable_list he)
    (polyDecodable_prod hl (polyDecodable_prod hl hl))
  apply polyFromRaw (combine Bool.and (combine Bool.and (hi _ hx) (hc _ hw)) (polyCheck hx hw))
  rintro ⟨x, w⟩
  have enc : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [Function.comp_apply, enc, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, verify]

private theorem short {x : Bits} {i : ThreeDimensionalMatchingInstance}
    (hx : bitDecode x = some i) {c : Certificate} (h : Checked i c) :
    (bitEncode c).length ≤ 100 * (x.length + 1) ^ 2 := by
  obtain ⟨M, X, Y, Z⟩ := c
  dsimp only [Checked] at h
  obtain ⟨hw, hm, hl, rfl, nx, rfl, ny, rfl, nz⟩ := h
  have hn : i.1.size ≤ x.length + 1 := by
    have hs := KFacilityLocation.size_decodeNat_le (firstFrame x)
    rw [show decodeNat (firstFrame x) = i.1 from Option.some.inj (decode_pair_fields hx).1] at hs
    have := length_frames x
    omega
  have hlen : M.length ≤ x.length := by
    have hnd : M.Nodup := List.Nodup.of_map _ nx
    exact (hnd.subperm hm).length_le.trans
      (Cslib.Complexity.PolynomialEncoding.decoded_snd_list_length_le hx)
  have bm : (bitEncode M).length ≤ M.length * (10 * i.1.size + 5) := by
    have hbound := MaximumLeafSpanningTree.length_encode_list_le M
      (B := 5 * i.1.size + 2) (by
        intro t ht
        have b := hw t (hm t ht)
        have b0 := Nat.size_le_size b.1.le
        have b1 := Nat.size_le_size b.2.1.le
        have b2 := Nat.size_le_size b.2.2.le
        change (delimit (bitEncode t.1) ++ (delimit (bitEncode t.2.1) ++
          bitEncode t.2.2)).length ≤ _
        simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
        omega)
    convert hbound using 1; congr 1; omega
  have ba (k : Fin 3) : (bitEncode (M.map (coord k))).length ≤
      M.length * (2 * i.1.size + 1) := by
    have h := MaximumLeafSpanningTree.length_encode_list_le (M.map (coord k))
      (B := i.1.size) (by
        intro a ha
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ha
        have b := hw t (hm t ht)
        have bound : coord k t < i.1 := by
          fin_cases k
          · exact b.1
          · exact b.2.1
          · exact b.2.2
        have bs := Nat.size_le_size bound.le
        simp only [BinaryNatEncoding.length_bitEncode]
        omega)
    simpa only [List.length_map] using h
  have b0 := ba 0
  have b1 := ba 1
  have b2 := ba 2
  change (delimit (bitEncode M) ++ (delimit (bitEncode (M.map (coord 0))) ++
    (delimit (bitEncode (M.map (coord 1))) ++ bitEncode (M.map (coord 2))))).length ≤ _
  simp only [List.length_append, length_delimit]
  have bm' := bm.trans (Nat.mul_le_mul hlen (show 10 * i.1.size + 5 ≤
    10 * (x.length + 1) + 5 by omega))
  have ba' (k : Fin 3) := (ba k).trans (Nat.mul_le_mul hlen
    (show 2 * i.1.size + 1 ≤ 2 * (x.length + 1) + 1 by omega))
  nlinarith [ba' 0, ba' 1, ba' 2]

end Helpers

/-- **3-DIMENSIONAL MATCHING belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem threeDimensionalMatching_mem_NP :
    threeDimensionalMatchingDec ∈ Cslib.Complexity.NP
    := by
  classical
  refine ⟨Polynomial.C 100 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : BitstringEncoding.bitDecode (α := ThreeDimensionalMatchingInstance) x with
  | none => simp [threeDimensionalMatchingDec, hx, verify]
  | some i =>
    simp only [threeDimensionalMatchingDec, hx, decide_eq_true_eq]
    constructor
    · intro hi
      obtain ⟨c, hc⟩ := (checked_iff i).mpr hi
      refine ⟨BitstringEncoding.bitEncode c, by simpa using short hx hc, ?_⟩
      simpa only [verify, hx, BitstringEncoding.bitDecode_bitEncode, Option.isSome_some,
        Bool.true_and] using (check_iff hx (BitstringEncoding.bitDecode_bitEncode c)).mpr hc
    · rintro ⟨w, _, hv⟩
      cases hw : BitstringEncoding.bitDecode (α := Certificate) w with
      | none => simp [verify, hw] at hv
      | some c =>
        exact (checked_iff i).mp ⟨c, (check_iff hx hw).mp (Bool.and_eq_true_iff.mp hv).2⟩

end MetaMathlibExt.Complexity.NPComplete.ThreeDimensionalMatching
