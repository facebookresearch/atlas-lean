/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.StringBarcoding
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.Tabulate
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.List.Infix
import Mathlib.Data.List.Nodup

/-!
# STRING BARCODING belongs to NP

The certificate is a list of probes. The verifier compares the barcodes at distinct input
positions and tests substring occurrences by comparing decoded letters at each possible offset.
-/

namespace MetaMathlibExt.Complexity.NPComplete.StringBarcoding

open BitstringEncoding Computability ComplexityTheory
open ComplexityTheory.IsPolyTime (combine)
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open Cslib.Complexity.DenseSAT.Converter (bitEncode_eq_flatMap)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

private abbrev Bits := List Bool

/-! ### Indices of a framed list -/

private def indices (u : Bits) : Bits := bitEncode (List.range u.length)

private theorem polyIndices {u : Bits → Bits} (hu : IsPolyTime u) :
    IsPolyTime fun x => indices (u x) := by
  have h := polyTabulate hu (polyConst []) (f := fun j _ => delimit (encodeNat j.length))
    (polyFirstFrame.comp CardinalitySubsetSum.polyFramedLength)
  simpa only [indices, bitEncode_eq_flatMap, BinaryNatEncoding.bitEncode_nat,
    List.length_replicate] using h

private theorem count_eq {α : Type} [BitstringEncoding α] {s : Bits} {xs : List α}
    (h : bitDecode s = some xs) : (marks [false] s).length = xs.length := by
  change (undelimitBlocks s).bind (List.mapM bitDecode) = some xs at h
  obtain ⟨bs, hb, hx⟩ := Option.bind_eq_some_iff.mp h
  rw [blocks_decode_sound hb, marks_frames, List.flatten_replicate_singleton,
    List.length_replicate, length_eq_of_mapM_eq_some _ hx]

private def everyIndex (P : Bits → Bits → Bool) (c s : Bits) : Bool :=
  allF P c (indices (marks [false] s))

private theorem everyIndex_iff {α : Type} [BitstringEncoding α] {s : Bits} {xs : List α}
    (h : bitDecode s = some xs) (P : Bits → Bits → Bool) (c : Bits) :
    everyIndex P c s = true ↔ ∀ i < xs.length, P c (encodeNat i) = true := by
  unfold everyIndex indices
  rw [count_eq h]
  change allF P c (((List.range xs.length).map encodeNat).map delimit).flatten = true ↔ _
  simp only [allF, undelimitBlocks_flatten_delimit]
  simp

private theorem polyEveryIndex {P : Bits → Bits → Bool}
    (hP : IsPolyTime fun s => P (firstFrame s) (afterFrame s))
    {c s : Bits → Bits} (hc : IsPolyTime c) (hs : IsPolyTime s) :
    IsPolyTime fun x => everyIndex P (c x) (s x) :=
  polyAllF hP hc (polyIndices (hs.comp (polyBlocks [] (fun _ => []) (fun _ => [false]))))

/-! ### Occurrence of a probe -/

-- The context holds the offset, probe and input word, in that order.
private def sameLetter (c j : Bits) : Bool :=
  let i := encodeNat (decodeNat j + decodeNat (firstFrame c))
  let p := firstFrame (afterFrame c)
  let v := afterFrame (afterFrame c)
  frameLt i v && decide (decodeNat (frameAt i v) = decodeNat (frameAt j p))

private def occurs (p v : Bits) : Bool :=
  anyF (fun c k => everyIndex sameLetter (delimit k ++ c) (firstFrame c))
    (delimit p ++ v) (indices (marks [false] v ++ [false]))

private theorem polyOccurs {p v : Bits → Bits} (hp : IsPolyTime p) (hv : IsPolyTime v) :
    IsPolyTime fun s => occurs (p s) (v s) := by
  have hletter : IsPolyTime fun s => sameLetter (firstFrame s) (afterFrame s) := by
    have hi := polyEncodeAdd polyAfterFrame (polyFirstFrame.comp polyFirstFrame)
    have hr := polyFirstFrame.comp polyAfterFrame
    have hw := hr.comp polyAfterFrame
    exact combine Bool.and (polyFrameLt hi hw) (polyNatEq (polyFrameAt hi hw)
      (polyFrameAt polyAfterFrame (hr.comp polyFirstFrame)))
  have hm : IsPolyTime (marks [false]) := polyBlocks _ _ _
  exact polyAnyF (P := fun c k => everyIndex sameLetter (delimit k ++ c) (firstFrame c))
    (polyEveryIndex hletter (polyPack polyAfterFrame polyFirstFrame)
      (polyFirstFrame.comp polyFirstFrame)) (polyPack hp hv)
    (polyIndices (polyAppend (hv.comp hm) (polyConst [false])))

private theorem sameLetter_iff {p v : Bits} {P V : List ℕ} (hp : bitDecode p = some P)
    (hv : bitDecode v = some V) (k j : ℕ) (hj : j < P.length) :
    sameLetter (delimit (encodeNat k) ++ (delimit p ++ v)) (encodeNat j) = true ↔
      V[j + k]? = some P[j] := by
  simp only [sameLetter, firstFrame_delimit, afterFrame_delimit, decode_encodeNat,
    frameLt_decode hv, Bool.and_eq_true, decide_eq_true_eq, List.getElem?_eq_some_iff]
  have ep : decodeNat (frameAt (encodeNat j) p) = P[j] := by
    have h := frameAt_decode hp (j := encodeNat j) (by simpa using hj)
    simpa using (Option.some.inj h : decodeNat _ = _)
  by_cases h : j + k < V.length
  · have ev := frameAt_decode hv (j := encodeNat (j + k)) (by simpa using h)
    have e : decodeNat (frameAt (encodeNat (j + k)) v) = V[j + k] := by
      simpa using (Option.some.inj ev : decodeNat _ = _)
    simp [h, e, ep]
  · simp [h]

private theorem occurs_iff {p v : Bits} {P V : List ℕ} (hp : bitDecode p = some P)
    (hv : bitDecode v = some V) : occurs p v = true ↔ P <:+: V := by
  unfold occurs indices
  rw [List.length_append, count_eq hv]
  change anyF _ _ (((List.range (V.length + 1)).map encodeNat).map delimit).flatten = true ↔ _
  simp only [anyF, undelimitBlocks_flatten_delimit, List.any_eq_true, List.mem_map,
    List.mem_range, firstFrame_delimit, List.infix_iff_getElem?]
  constructor
  · rintro ⟨_, ⟨k, hk, rfl⟩, he⟩
    rw [everyIndex_iff hp] at he
    have h (j) (hj : j < P.length) := (sameLetter_iff hp hv k j hj).mp (he j hj)
    refine ⟨k, ?_, h⟩
    by_cases hn : P.length = 0
    · omega
    obtain ⟨hl, _⟩ := List.getElem?_eq_some_iff.mp (h (P.length - 1) (by omega))
    omega
  · rintro ⟨k, hk, he⟩
    exact ⟨_, ⟨k, by omega, rfl⟩, (everyIndex_iff hp _ _).mpr fun j hj =>
      (sameLetter_iff hp hv k j hj).mpr (he j hj)⟩

/-! ### Comparing barcodes -/

private def separated (v w ps : Bits) : Bool :=
  anyF (fun c p => occurs p (firstFrame c) != occurs p (afterFrame c)) (delimit v ++ w) ps

private def checkPair (c j : Bits) : Bool :=
  let i := firstFrame c
  let vs := firstFrame (afterFrame c)
  let ps := afterFrame (afterFrame c)
  decide (decodeNat i = decodeNat j) || separated (frameAt i vs) (frameAt j vs) ps

private def barcodes (vs ps : Bits) : Bool :=
  everyIndex (fun c i => everyIndex checkPair (delimit i ++ c) (firstFrame c))
    (delimit vs ++ ps) vs

private theorem polyBarcodes {vs ps : Bits → Bits} (hv : IsPolyTime vs) (hp : IsPolyTime ps) :
    IsPolyTime fun s => barcodes (vs s) (ps s) := by
  have hpair : IsPolyTime fun s => checkPair (firstFrame s) (afterFrame s) := by
    have hi := polyFirstFrame.comp polyFirstFrame
    have hr := polyFirstFrame.comp polyAfterFrame
    have hvs := hr.comp polyFirstFrame
    refine combine Bool.or (polyNatEq hi polyAfterFrame) ?_
    unfold separated
    exact polyAnyF (P := fun c p => occurs p (firstFrame c) != occurs p (afterFrame c))
      (combine (· != ·) (polyOccurs polyAfterFrame hi) (polyOccurs polyAfterFrame hr))
      (polyPack (polyFrameAt hi hvs) (polyFrameAt polyAfterFrame hvs)) (hr.comp polyAfterFrame)
  exact polyEveryIndex (P := fun c i => everyIndex checkPair (delimit i ++ c) (firstFrame c))
    (polyEveryIndex hpair (polyPack polyAfterFrame polyFirstFrame)
      (polyFirstFrame.comp polyFirstFrame)) (polyPack hv hp) hv

private theorem separated_iff {v w ps : Bits} {V W : List ℕ} {L : List (List ℕ)}
    (hv : bitDecode v = some V) (hw : bitDecode w = some W) (hl : bitDecode ps = some L) :
    separated v w ps = true ↔ ∃ p ∈ L, ¬ (p <:+: V ↔ p <:+: W) := by
  classical
  unfold separated
  rw [anyF_decode (Q := fun p => decide (¬ (p <:+: V ↔ p <:+: W))) hl]
  · simp
  intro b p hb
  apply Bool.eq_iff_iff.mpr
  rw [firstFrame_delimit, afterFrame_delimit, bne_iff_ne, decide_eq_true_eq, Ne,
    Bool.eq_iff_iff, occurs_iff hb hv, occurs_iff hb hw]

private def Separates (S L : List (List ℕ)) : Prop :=
  ∀ v ∈ S, ∀ w ∈ S, v ≠ w → ∃ p ∈ L, ¬ (p <:+: v ↔ p <:+: w)

private theorem barcodes_iff {vs ps : Bits} {S L : List (List ℕ)}
    (hs : bitDecode vs = some S) (hl : bitDecode ps = some L) :
    barcodes vs ps = true ↔ S.Nodup ∧ Separates S L := by
  have atIndex (i : ℕ) (hi : i < S.length) : bitDecode (frameAt (encodeNat i) vs) = some S[i] := by
    simpa using frameAt_decode hs (j := encodeNat i) (by simpa using hi)
  have pair (i j : ℕ) (hi : i < S.length) (hj : j < S.length) :
      checkPair (delimit (encodeNat i) ++ (delimit vs ++ ps)) (encodeNat j) = true ↔
        i = j ∨ ∃ p ∈ L, ¬ (p <:+: S[i] ↔ p <:+: S[j]) := by
    simp only [checkPair, firstFrame_delimit, afterFrame_delimit, decode_encodeNat,
      Bool.or_eq_true, decide_eq_true_eq, separated_iff (atIndex i hi) (atIndex j hj) hl]
  simp only [barcodes, everyIndex_iff hs, firstFrame_delimit]
  constructor
  · intro h
    constructor
    · apply List.nodup_iff_injective_getElem.mpr
      intro i j he
      rcases (pair _ _ i.isLt j.isLt).mp (h _ i.isLt _ j.isLt) with e | ⟨p, _, hp⟩
      · exact Fin.ext e
      · change S[i.val] = S[j.val] at he
        exact (hp (by rw [he])).elim
    · intro v hv w hw hne
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw
      exact ((pair i j hi hj).mp (h i hi j hj)).resolve_left (by rintro rfl; exact hne rfl)
  · rintro ⟨hn, h⟩ i hi j hj
    apply (pair i j hi hj).mpr
    by_cases e : i = j
    · exact .inl e
    · exact .inr (h _ (List.getElem_mem hi) _ (List.getElem_mem hj)
        fun he => e (hn.getElem_inj_iff.mp he))

/-! ### The verifier on arbitrary bit strings -/

private def letters (n vs : Bits) : Bool :=
  allF (fun c v => allF (fun d a => decide (decodeNat a < decodeNat d)) c v) n vs

private theorem letters_iff {n vs : Bits} {N : ℕ} {S : List (List ℕ)}
    (hn : bitDecode n = some N) (hs : bitDecode vs = some S) :
    letters n vs = true ↔ ∀ v ∈ S, ∀ a ∈ v, a < N := by
  have en : decodeNat n = N := Option.some.inj hn
  unfold letters
  rw [allF_decode (Q := fun v => v.all (fun a => decide (a < N))) hs]
  · simp
  intro b v hb
  apply allF_decode hb
  intro r a hr
  have ea : decodeNat r = a := Option.some.inj hr
  rw [en, ea]

private def verify (q : Bits × Bits) : Bool :=
  let n := firstFrame q.1
  let vs := firstFrame (afterFrame q.1)
  let k := afterFrame (afterFrame q.1)
  (bitDecode (α := StringBarcodingInstance) q.1).isSome &&
    (bitDecode (α := List (List ℕ)) q.2).isSome && letters n vs && letters n q.2 &&
    !frameLt k q.2 && barcodes vs q.2

private theorem polyVerify : IsPolyTime verify := by
  have hw : PolyDecodable (List (List ℕ)) :=
    polyDecodable_list (polyDecodable_list polyDecodable_nat)
  have hx : PolyDecodable StringBarcodingInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod hw polyDecodable_nat)
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  let raw (s : Bits) := (unframeBits (firstFrame s), unframeBits (afterFrame s))
  have hraw : IsPolyTime fun s => verify (raw s) := by
    have hv := polyFirstFrame.comp hu
    have hp := polyAfterFrame.comp hu
    have hn := hv.comp polyFirstFrame
    have hr := hv.comp polyAfterFrame
    have hs := hr.comp polyFirstFrame
    have ha {f : Bits → Bits} (hf : IsPolyTime f) :
        IsPolyTime fun s => letters (firstFrame (raw s).1) (f s) :=
      polyAllF (P := fun c v => allF (fun d a => decide (decodeNat a < decodeNat d)) c v)
        (polyAllF (P := fun d a => decide (decodeNat a < decodeNat d))
          (polyNatLt polyAfterFrame polyFirstFrame) polyFirstFrame polyAfterFrame) hn hf
    have parsed := combine Bool.and (hx _ hv) (hw _ hp)
    have valid := combine Bool.and (combine Bool.and parsed (ha hs)) (ha hp)
    have budget := polyNotB (polyFrameLt (hr.comp polyAfterFrame) hp)
    exact combine Bool.and (combine Bool.and valid budget) (polyBarcodes hs hp)
  refine polyFromRaw hraw ?_
  rintro ⟨x, y⟩
  change verify (raw (delimit (bitEncode x) ++ bitEncode y)) = _
  simp [raw, unframeBits_encode]

private theorem verify_iff {x y : Bits} {n k : ℕ} {S L : List (List ℕ)}
    (hx : bitDecode x = some (n, S, k)) (hy : bitDecode y = some L) :
    verify (x, y) = true ↔ (∀ v ∈ S, ∀ a ∈ v, a < n) ∧ (∀ p ∈ L, ∀ a ∈ p, a < n) ∧
      L.length ≤ k ∧ S.Nodup ∧ Separates S L := by
  obtain ⟨hn, hr⟩ := decode_pair_fields hx
  obtain ⟨hs, hk⟩ := decode_pair_fields hr
  have ek : decodeNat (afterFrame (afterFrame x)) = k := Option.some.inj hk
  simp [verify, hx, hy, letters_iff hn hs, letters_iff hn hy, frameLt_decode hy, ek,
    barcodes_iff hs hy, and_assoc]

/-! ### Certificate size -/

private theorem small_probes {n k : ℕ} {S : List (List ℕ)}
    (hf : StringBarcodingFeasible (n, S, k)) :
    ∃ L : List (List ℕ), L.length ≤ k ∧ L.length ≤ S.length ∧
      (∀ p ∈ L, ∃ v ∈ S, p <:+: v) ∧ Separates S L := by
  classical
  by_cases h : S.length ≤ k
  · -- All input words together distinguish any two distinct words.
    refine ⟨S, h, le_rfl, fun v hv => ⟨v, hv, List.infix_rfl⟩, ?_⟩
    intro v hv w hw hne
    by_cases hvw : v <:+: w
    · exact ⟨w, hw, fun he => hne (List.infix_antisymm hvw (he.mpr List.infix_rfl))⟩
    · exact ⟨v, hv, fun he => hvw (he.mp List.infix_rfl)⟩
  · -- Discard probes occurring nowhere, even when the budget is small.
    obtain ⟨P, hk, _, sep⟩ := hf
    let Q := P.filter fun p => ∃ v ∈ S, p <:+: v
    have hq : Q.toList.length ≤ k := by
      rw [Finset.length_toList]
      exact (Finset.card_filter_le _ _).trans hk
    refine ⟨Q.toList, hq, hq.trans (le_of_not_ge h), ?_, ?_⟩
    · exact fun _ hp => (Finset.mem_filter.mp (Finset.mem_toList.mp hp)).2
    intro v hv w hw hne
    obtain ⟨p, hp, hd⟩ := sep v hv w hw hne
    refine ⟨p, Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨hp, ?_⟩), hd⟩
    by_cases hvp : p <:+: v
    · exact ⟨v, hv, hvp⟩
    · exact ⟨w, hw, Classical.byContradiction fun hwp => hd (iff_of_false hvp hwp)⟩

private theorem certificate_bound {x : Bits} {n k : ℕ} {S L : List (List ℕ)}
    (hx : bitDecode x = some (n, S, k)) (hl : L.length ≤ S.length)
    (ho : ∀ p ∈ L, ∃ v ∈ S, p <:+: v) :
    (bitEncode L).length ≤ x.length * (6 * x.length + 1) := by
  have hs := (decode_pair_fields (decode_pair_fields hx).2).1
  -- Charge one input bit per three re-encoded bits, rounding up for each word.
  let cost (v : List ℕ) := ((bitEncode v).length + 2) / 3
  have total := sum_le_of_decode cost (fun b v hb => by
    have := decoded_list_nat_encode_length_le hb
    unfold cost
    omega) hs
  have bound (p) (hp : p ∈ L) : (bitEncode p).length ≤ 3 * x.length := by
    obtain ⟨v, hv, h⟩ := ho p hp
    have he : (bitEncode p).length ≤ (bitEncode v).length := by
      rw [bitEncode_eq_flatMap, bitEncode_eq_flatMap]
      exact (h.flatMap _).length_le
    have hc : cost v ≤ (firstFrame (afterFrame x)).length :=
      (List.le_sum_of_mem (List.mem_map_of_mem hv)).trans total
    have := length_frames x
    have := length_frames (afterFrame x)
    unfold cost at hc
    omega
  rw [bitEncode_eq_flatMap, List.length_flatMap]
  refine (List.sum_le_length_nsmul _ (6 * x.length + 1) ?_).trans ?_
  · intro m hm
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
    rw [length_delimit]
    have := bound p hp
    omega
  · rw [List.length_map, smul_eq_mul]
    exact Nat.mul_le_mul_right _ (hl.trans (decoded_middle_list_length_le hx))

/-- **STRING BARCODING belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem stringBarcoding_mem_NP :
    stringBarcodingDec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.X * (Polynomial.C 6 * Polynomial.X + 1), verify, polyVerify, ?_⟩
  intro x
  unfold stringBarcodingDec
  cases hx : bitDecode (α := StringBarcodingInstance) x with
  | none => simp [verify, hx]
  | some i =>
    obtain ⟨n, S, k⟩ := i
    simp only [decide_eq_true_eq, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.eval_add, Polynomial.eval_one]
    constructor
    · rintro ⟨⟨ha, hn⟩, hf⟩
      obtain ⟨L, hk, hl, ho, hd⟩ := small_probes hf
      refine ⟨bitEncode L, certificate_bound hx hl ho,
        (verify_iff hx (bitDecode_bitEncode L)).mpr ⟨ha, ?_, hk, hn, hd⟩⟩
      intro p hp a hpa
      obtain ⟨v, hv, hin⟩ := ho p hp
      exact ha v hv a (hin.sublist.subset hpa)
    · rintro ⟨y, _, hy⟩
      cases he : bitDecode (α := List (List ℕ)) y with
      | none => simp [verify, he] at hy
      | some L =>
        obtain ⟨ha, hp, hk, hn, hd⟩ := (verify_iff hx he).mp hy
        refine ⟨⟨ha, hn⟩, L.toFinset, (List.toFinset_card_le L).trans hk, ?_, ?_⟩
        · exact fun p h => hp p (List.mem_toFinset.mp h)
        · simpa only [Separates, List.mem_toFinset] using hd

end MetaMathlibExt.Complexity.NPComplete.StringBarcoding
