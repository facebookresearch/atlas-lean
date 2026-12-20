/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SetCoverDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Data.List.Perm.Subperm
import Mathlib.Data.List.Dedup

/-!
# SET COVER belongs to NP

The certificate lists the universe and the indices of the selected rows. The verifier checks
that the universe list has `n` distinct elements below `n`, rather than looping up to the value
of a binary input. In a yes-instance, `n` is at most the total number of entries in the rows.
The selected indices need not be ordered or distinct: filtering the deduplicated input family
recovers a covering sublist without increasing the number of rows.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.SetCover

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private def rowOK (n : ℕ) (s : List ℕ) : Bool :=
  decide s.Nodup && s.all fun a => decide (a < n)

private def hits (C : List (List ℕ)) (a j : ℕ) : Bool :=
  decide (j < C.length) && (C.getD j []).any fun b => decide (b = a)

private def check (i : SetCoverInstance) (U J : List ℕ) : Bool :=
  i.2.1.all (rowOK i.1) && rowOK i.1 U && decide (U.length = i.1) &&
    !decide (i.2.2 < J.length) && U.all fun a => J.any (hits i.2.1 a)

private theorem check_sound {i : SetCoverInstance} {U J : List ℕ} (h : check i U J = true) :
    WellFormed i ∧ SetCoverFeasible i := by
  obtain ⟨n, C, k⟩ := i
  simp only [check, rowOK, hits, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, not_lt] at h
  obtain ⟨⟨⟨⟨hw, hnd, hlt⟩, hu⟩, hk⟩, hcov⟩ := h
  have he : U.toFinset = Finset.range n := by
    apply Finset.eq_of_subset_of_card_le
    · exact fun a ha => Finset.mem_range.mpr (hlt a (List.mem_toFinset.mp ha))
    · rw [Finset.card_range, List.toFinset_card_of_nodup hnd, hu]
  let rows := J.map fun j => C.getD j []
  let D := C.dedup.filter fun s => decide (s ∈ rows)
  have hs : D ⊆ rows := fun _ ha => of_decide_eq_true (List.mem_filter.mp ha).2
  have hd : D.Nodup := (List.nodup_dedup C).filter _
  refine ⟨hw, D, List.filter_sublist.trans C.dedup_sublist, ?_, ?_⟩
  · exact (hd.subperm hs).length_le.trans (by simpa [rows] using hk)
  · intro a ha
    have hm : a ∈ U := List.mem_toFinset.mp (he.symm ▸ Finset.mem_range.mpr ha)
    obtain ⟨j, hj, hjc, b, hb, rfl⟩ := hcov a hm
    refine ⟨C.getD j [], List.mem_filter.mpr ⟨List.mem_dedup.mpr ?_, ?_⟩, hb⟩
    · rw [List.getD_eq_getElem _ _ hjc]
      exact List.getElem_mem hjc
    · exact decide_eq_true (List.mem_map_of_mem (f := fun j => C.getD j []) hj)

private theorem check_complete {n k : ℕ} {C D : List (List ℕ)} (hw : WellFormed (n, C, k))
    (hd : D.Sublist C) (hk : D.length ≤ k) (hc : ∀ a < n, ∃ s ∈ D, a ∈ s) :
    check (n, C, k) (List.range n) (D.map C.idxOf) = true := by
  simp only [check, rowOK, hits, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, not_lt, List.length_map]
  refine ⟨⟨⟨⟨hw, List.nodup_range, fun _ ha => List.mem_range.mp ha⟩, List.length_range⟩,
    hk⟩, fun a ha => ?_⟩
  obtain ⟨s, hs, has⟩ := hc a (List.mem_range.mp ha)
  have hj := List.idxOf_lt_length_iff.mpr (hd.subset hs)
  refine ⟨C.idxOf s, List.mem_map_of_mem hs, hj, a, ?_, rfl⟩
  rwa [List.getD_eq_getElem _ _ hj, List.getElem_idxOf hj]

private theorem short_certificate {x : List Bool} {n k : ℕ} {C D : List (List ℕ)}
    (hx : bitDecode x = some (n, C, k)) (hd : D.Sublist C)
    (hc : ∀ a < n, ∃ s ∈ D, a ∈ s) :
    (bitEncode (List.range n, D.map C.idxOf)).length ≤ 7 * (x.length + 1) ^ 2 := by
  have hC := decoded_middle_list_length_le hx
  have hn : n ≤ x.length := by
    have hs : List.range n ⊆ C.flatten := by
      intro a ha
      obtain ⟨s, hm, h⟩ := hc a (List.mem_range.mp ha)
      exact List.mem_flatten.mpr ⟨s, hd.subset hm, h⟩
    have h := (List.nodup_range.subperm hs).length_le
    rw [List.length_range, List.length_flatten] at h
    obtain ⟨p, r, rfl, -, hr⟩ := decoded_pair_parts hx
    obtain ⟨q, t, rfl, hq, -⟩ := decoded_pair_parts hr
    have hq' := sum_le_of_decode List.length (fun _ _ hv => decoded_list_length_le hv) hq
    simp only [List.length_append, length_delimit]
    omega
  have hu := bounded_nat_list_encode_length_le (List.range n) x.length
    (by simpa using hn) (fun _ ha => (List.mem_range.mp ha).trans_le hn)
  have hj := bounded_nat_list_encode_length_le (D.map C.idxOf) x.length
    (by simpa using hd.length_le.trans hC) (by
      intro j hj
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hj
      exact (List.idxOf_lt_length_iff.mpr (hd.subset hs)).trans_le hC)
  change (delimit (bitEncode (List.range n)) ++ bitEncode (D.map C.idxOf)).length ≤ _
  rw [List.length_append, length_delimit]
  nlinarith

/-! ### Checking distinctness on arbitrary encodings -/

-- Appending a high one makes the payload canonical without losing its original length.
private theorem tagged_injective :
    Function.Injective fun p : List Bool => decodeNat (p ++ [true]) := by
  intro p q h
  have e := congrArg encodeNat h
  simp only [← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode] at e
  simpa [Cslib.Complexity.FramedCNF.normalizeNat, List.getLast?_append] using e

private def consistent (p q : List Bool) : Bool :=
  !decide (decodeNat p = decodeNat q) || decide (decodeNat (p ++ [true]) = decodeNat (q ++ [true]))

-- Count raw payloads, and separately rule out two different spellings of the same natural.
private def distinct (r : List Bool) : Bool :=
  FrameCount.countCheck false r [true, true] && allF (fun t p => allF consistent p t) r r

private theorem distinct_eq {r : List Bool} {s : List ℕ} (hr : bitDecode r = some s) :
    distinct r = decide s.Nodup := by
  rw [decode_list_nat] at hr
  obtain ⟨ps, hp, rfl⟩ := Option.map_eq_some_iff.mp hr
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  simp only [distinct, FrameCount.countCheck, hp, allF, List.all_eq_true, Bool.and_eq_true,
    consistent, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq,
    beq_iff_eq, List.length_cons, List.length_nil, not_le]
  constructor
  · rintro ⟨hcount, hinj⟩
    apply List.Nodup.map_on (fun p hp q hq he => tagged_injective
      ((hinj p hp q hq).resolve_left (not_not.mpr he)))
    exact List.nodup_iff_count_eq_one.mpr fun p hp =>
      Nat.le_antisymm (Nat.le_of_lt_succ (hcount p hp)) (List.count_pos_iff.mpr hp)
  · intro h
    refine ⟨fun p hp => ?_, fun p hp q hq => or_iff_not_imp_left.mpr fun he => ?_⟩
    · rw [List.count_eq_one_of_mem (h.of_map decodeNat) hp]
      decide
    · rw [List.inj_on_of_nodup_map h hp hq (not_not.mp he)]

private theorem polyDistinct {r : List Bool → List Bool} (hr : IsPolyTime r) :
    IsPolyTime fun s => distinct (r s) := by
  have htag := polyConst [true]
  have hpair : IsPolyTime fun s => consistent (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNotB (polyNatEq polyFirstFrame polyAfterFrame))
      (polyNatEq (StreamScan.polyAppend polyFirstFrame htag)
        (StreamScan.polyAppend polyAfterFrame htag))
  have hcount := (StreamScan.polyPair hr (polyConst [true, true])).comp
    (FrameCount.isPolyTime_countCheck false)
  exact combine Bool.and hcount (polyAllF (P := fun t p => allF consistent p t)
    (polyAllF hpair polyAfterFrame polyFirstFrame) hr hr)

/-! ### Reading the input and certificate by frames -/

private def rowRaw (N r : List Bool) : Bool :=
  distinct r && allF (fun p b => decide (decodeNat b < decodeNat p)) N r

private def hitRaw (c j : List Bool) : Bool :=
  frameLt j (firstFrame c) && anyF (fun a b => decide (decodeNat b = decodeNat a))
    (afterFrame c) (frameAt j (firstFrame c))

private def coveredRaw (c a : List Bool) : Bool :=
  anyF hitRaw (delimit (firstFrame c) ++ a) (afterFrame c)

private def checkFields (N C K U J : List Bool) : Bool :=
  allF rowRaw N C && rowRaw N U && frameCountEq N U && !frameLt K J &&
    allF coveredRaw (delimit C ++ J) U

private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := SetCoverInstance) q.1).isSome &&
    (bitDecode (α := List ℕ × List ℕ) q.2).isSome &&
    checkFields (firstFrame q.1) (firstFrame (afterFrame q.1)) (afterFrame (afterFrame q.1))
      (firstFrame q.2) (afterFrame q.2)

private theorem rowRaw_eq {r : List Bool} {s : List ℕ} (hr : bitDecode r = some s)
    (N : List Bool) : rowRaw N r = rowOK (decodeNat N) s := by
  rw [rowRaw, rowOK, distinct_eq hr, allF_decode hr]
  intro p a hp
  rw [show decodeNat p = a from Option.some.inj hp]

private theorem hitRaw_eq {c : List Bool} {C : List (List ℕ)} (hc : bitDecode c = some C)
    (a j : List Bool) : hitRaw (delimit c ++ a) j = hits C (decodeNat a) (decodeNat j) := by
  simp only [hitRaw, hits, firstFrame_delimit, afterFrame_delimit, frameLt_decode hc]
  by_cases hj : decodeNat j < C.length
  · rw [List.getD_eq_getElem _ _ hj, anyF_decode (frameAt_decode hc hj)]
    intro p b hp
    rw [show decodeNat p = b from Option.some.inj hp]
  · simp [hj]

private theorem verify_eq {x w : List Bool} {n k : ℕ} {C : List (List ℕ)} {U J : List ℕ}
    (hx : bitDecode x = some (n, C, k)) (hw : bitDecode w = some (U, J)) :
    verify (x, w) = check (n, C, k) U J := by
  obtain ⟨hN, hr⟩ := decode_pair_fields hx
  obtain ⟨hC, hK⟩ := decode_pair_fields hr
  obtain ⟨hU, hJ⟩ := decode_pair_fields hw
  have hn : decodeNat (firstFrame x) = n := Option.some.inj hN
  have hk : decodeNat (afterFrame (afterFrame x)) = k := Option.some.inj hK
  simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, checkFields, check,
    rowRaw_eq hU, frameCountEq_decode hU, frameLt_decode hJ, hn, hk]
  rw [allF_decode hC (Q := rowOK n) (fun r s hs => by rw [rowRaw_eq hs, hn]), allF_decode hU]
  intro p a hp
  rw [coveredRaw, firstFrame_delimit, afterFrame_delimit, anyF_decode hJ]
  intro t j ht
  rw [hitRaw_eq hC, show decodeNat p = a from Option.some.inj hp,
    show decodeNat t = j from Option.some.inj ht]

private theorem polyVerify : IsPolyTime verify := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  have hr : IsPolyTime fun s => rowRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyDistinct g) (polyAllF (P := fun p b => decide (decodeNat b < decodeNat p))
      (polyNatLt g f) f g)
  have hh : IsPolyTime fun s => hitRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyFrameLt g (f.comp f))
      (polyAnyF (P := fun a b => decide (decodeNat b = decodeNat a)) (polyNatEq g f)
        (f.comp g) (polyFrameAt g (f.comp f)))
  have hc : IsPolyTime fun s => coveredRaw (firstFrame s) (afterFrame s) :=
    polyAnyF hh (polyPack (f.comp f) g) (f.comp g)
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have x := f.comp hu
  have w := g.comp hu
  have N := x.comp f
  have C := (x.comp g).comp f
  have K := (x.comp g).comp g
  have U := w.comp f
  have J := w.comp g
  have hrow : IsPolyTime fun s => rowRaw (firstFrame (StreamScan.unframeBits (firstFrame s)))
      (firstFrame (StreamScan.unframeBits (afterFrame s))) := by
    simpa only [Function.comp_def, firstFrame_delimit, afterFrame_delimit] using
      (polyPack N U).comp hr
  have hfields := combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (polyAllF hr N C) hrow) (polyFrameCountEq N U)) (polyNotB (polyFrameLt K J)))
    (polyAllF hc (polyPack C J) U)
  have hl := polyDecodable_list polyDecodable_nat
  have hi : PolyDecodable SetCoverInstance := polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod (polyDecodable_list hl) polyDecodable_nat)
  have h := combine Bool.and (combine Bool.and (hi _ x) (polyDecodable_prod hl hl _ w)) hfields
  refine polyFromRaw h fun ⟨a, b⟩ => ?_
  have he : bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verify, checkFields]

/-- **SET COVER belongs to NP.** A yes-instance has a polynomially bounded certificate checkable
in polynomial time. -/
public theorem setCover_mem_NP :
    setCoverDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 7 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := SetCoverInstance) x with
  | none => simp [setCoverDec, hx, verify]
  | some i =>
    obtain ⟨n, C, k⟩ := i
    simp only [setCoverDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, D, hd, hk, hc⟩
      refine ⟨bitEncode (List.range n, D.map C.idxOf), ?_, ?_⟩
      · simpa using short_certificate hx hd hc
      · rw [verify_eq hx (bitDecode_bitEncode _)]
        exact check_complete hw hd hk hc
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := List ℕ × List ℕ) w with
      | none => simp [verify, hw] at hv
      | some t =>
        obtain ⟨U, J⟩ := t
        rw [verify_eq hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.SetCover
