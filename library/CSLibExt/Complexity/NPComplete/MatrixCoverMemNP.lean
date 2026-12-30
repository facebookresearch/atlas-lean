/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MatrixCoverDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum
import CSLibExt.Computability.Complexity.Karp.PartitionMembership
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Tabulate

/-!
# MATRIX COVER belongs to NP

The decision problem `matrixCoverDec` belongs to NP.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MatrixCover

open BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse
  (polyConst polyDecode polyEncode polyFromRaw)

private abbrev Bits := List Bool

/-! ### Shape checks -/

private def squareOk (n m : Bits) : Bool :=
  frameCountEq n m && allF frameCountEq n m

private theorem squareOk_iff {m : Bits} {A : List (List ℕ)} (hm : bitDecode m = some A)
    (n : Bits) : squareOk n m = true ↔
      A.length = decodeNat n ∧ ∀ r ∈ A, r.length = decodeNat n := by
  rw [squareOk, frameCountEq_decode hm, allF_decode hm (fun _ _ hr => frameCountEq_decode hr n)]
  simp

private def isSign (_ s : Bits) : Bool := decide (decodeNat s < 2)

private def signsOk (n w : Bits) : Bool :=
  frameCountEq n w && allF isSign n w

private theorem signsOk_iff {w : Bits} {t : List ℕ} (hw : bitDecode w = some t) (n : Bits) :
    signsOk n w = true ↔ t.length = decodeNat n ∧ ∀ s ∈ t, s < 2 := by
  have hs : allF isSign n w = t.all fun s => decide (s < 2) :=
    allF_decode hw fun _ _ h => by rw [isSign, Option.some.inj h]
  simp [signsOk, frameCountEq_decode hw, hs]

/-! ### The two sums -/

private def entry (m r k : Bits) : ℕ := decodeNat (frameAt k (frameAt r m))

private theorem entry_eq {m r k : Bits} {A : List (List ℕ)} {n : ℕ}
    (hm : bitDecode m = some A) (hA : A.length = n) (hrow : ∀ row ∈ A, row.length = n)
    (hr : decodeNat r < n) (hk : decodeNat k < n) :
    entry m r k = (A.getD (decodeNat r) []).getD (decodeNat k) 0 := by
  have hr' : decodeNat r < A.length := hA ▸ hr
  have hk' : decodeNat k < (A.getD (decodeNat r) []).length := by
    rwa [List.getD_eq_getElem _ _ hr', hrow _ (List.getElem_mem hr')]
  have hline : bitDecode (frameAt r m) = some (A.getD (decodeNat r) []) := by
    rw [List.getD_eq_getElem _ _ hr']
    exact frameAt_decode hm hr'
  rw [entry, Option.some.inj (frameAt_decode hline hk'), List.getD_eq_getElem _ _ hk']

-- The context is the framed matrix followed by the certificate.
private def sign (c : Bits) (j : ℕ) : ℕ := decodeNat (frameAt (encodeNat j) (afterFrame c))

private def differ (c : Bits) (r k : ℕ) : Bool :=
  decide (sign c r < sign c k) || decide (sign c k < sign c r)

private def equalTerm (c : Bits) (r k : ℕ) : ℕ :=
  if differ c r k then 0 else entry (firstFrame c) (encodeNat r) (encodeNat k)

private def otherTerm (c : Bits) (r k : ℕ) : ℕ :=
  if differ c r k then entry (firstFrame c) (encodeNat r) (encodeNat k) else 0

-- Both loops run over the certificate's frames, one per index.
private def indices (c : Bits) : List ℕ :=
  List.range (marks [false] (afterFrame c)).length

private def total (term : Bits → ℕ → ℕ → ℕ) (c : Bits) : Bits :=
  firstFrame (Partition.reduceToSubsetSum ((indices c).flatMap fun r =>
    (indices c).flatMap fun k => delimit (encodeNat (term c r k))))

private theorem indices_eq {m w : Bits} {t : List ℕ} (hw : bitDecode w = some t) :
    indices (delimit m ++ w) = List.range t.length := by
  change (undelimitBlocks w).bind (List.mapM bitDecode) = some t at hw
  obtain ⟨ps, hp, ht⟩ := Option.bind_eq_some_iff.mp hw
  have hlen := length_eq_of_mapM_eq_some bitDecode ht
  simp [indices, blocks_decode_sound hp, marks_frames, List.flatten_replicate_singleton, ← hlen]

private theorem total_eq {term : Bits → ℕ → ℕ → ℕ} {c : Bits} {n : ℕ}
    (hi : indices c = List.range n) {g : ℕ → ℕ → ℕ}
    (hg : ∀ r < n, ∀ k < n, term c r k = g r k) :
    decodeNat (total term c) = ∑ r ∈ Finset.range n, ∑ k ∈ Finset.range n, g r k := by
  unfold total
  rw [hi]
  let values := (List.range n).flatMap fun r => (List.range n).map (term c r)
  have he : bitEncode values = (List.range n).flatMap (fun r =>
      (List.range n).flatMap fun k => delimit (encodeNat (term c r k))) := by
    simp only [values, Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap,
      List.flatMap_assoc, List.flatMap_map]
    rfl
  rw [← he]
  simp only [Partition.reduceToSubsetSum, bitDecode_bitEncode, Cslib.Complexity.Karp.encodeSS,
    firstFrame_delimit, decode_encodeNat, values, List.flatMap_def, List.sum_flatten,
    List.map_map]
  simp only [Finset.sum_eq_multiset_sum, Finset.range_val, ← Multiset.coe_range,
    Multiset.map_coe, Multiset.sum_coe]
  congr 1
  refine List.map_congr_left fun r hr => congrArg List.sum ?_
  exact List.map_congr_left fun k hk => hg r (List.mem_range.mp hr) k (List.mem_range.mp hk)

private theorem sign_eq {m w : Bits} {t : List ℕ} (hw : bitDecode w = some t) {j : ℕ}
    (hj : j < t.length) : sign (delimit m ++ w) j = t.getD j 0 := by
  have hj' : decodeNat (encodeNat j) < t.length := by simpa using hj
  simpa only [sign, afterFrame_delimit, decode_encodeNat, List.getElem_eq_getD 0] using
    Option.some.inj (frameAt_decode hw hj')

private theorem differ_eq {m w : Bits} {t : List ℕ} (hw : bitDecode w = some t) {r k : ℕ}
    (hr : r < t.length) (hk : k < t.length) :
    differ (delimit m ++ w) r k = !decide (t.getD r 0 = t.getD k 0) := by
  rw [differ, sign_eq hw hr, sign_eq hw hk]
  generalize t.getD r 0 = a
  generalize t.getD k 0 = b
  rcases Nat.lt_trichotomy a b with h | h | h
  · simp [h, h.ne]
  · simp [h]
  · simp [h.ne', Nat.lt_asymm h, h]

private theorem terms_eq {n : ℕ} {m w : Bits} {A : List (List ℕ)} {t : List ℕ}
    (hm : bitDecode m = some A) (hw : bitDecode w = some t) (hA : A.length = n)
    (hrow : ∀ row ∈ A, row.length = n) (ht : t.length = n) {r k : ℕ} (hr : r < n)
    (hk : k < n) :
    (equalTerm (delimit m ++ w) r k =
        if t.getD r 0 = t.getD k 0 then (A.getD r []).getD k 0 else 0) ∧
      otherTerm (delimit m ++ w) r k =
        if t.getD r 0 = t.getD k 0 then 0 else (A.getD r []).getD k 0 := by
  have he : entry m (encodeNat r) (encodeNat k) = (A.getD r []).getD k 0 := by
    rw [entry_eq hm hA hrow (by simpa using hr) (by simpa using hk), decode_encodeNat,
      decode_encodeNat]
  simp only [equalTerm, otherTerm, differ_eq hw (ht ▸ hr) (ht ▸ hk), firstFrame_delimit, he]
  simp

/-! ### The quadratic form -/

-- A certificate gives one sign per index, `0` for `+1` and `1` for `-1`. Two signs multiply to
-- `+1` exactly when they are equal, so the form is the sum `S` of the entries whose indices carry
-- equal signs minus the sum `D` of the other entries.
private def sgn (t : List ℕ) (j : ℕ) : ℤ := if t.getD j 0 = 0 then 1 else -1

private abbrev form (i : MatrixCoverInstance) (t : List ℕ) : ℤ :=
  ∑ r ∈ Finset.range i.1, ∑ k ∈ Finset.range i.1,
    ((i.2.1.getD r []).getD k 0 : ℤ) * sgn t r * sgn t k

private theorem form_eq {n : ℕ} {A : List (List ℕ)} {K : ℕ × ℕ} {t : List ℕ}
    (ht : t.length = n) (hs : ∀ s ∈ t, s < 2) :
    form (n, A, K) t =
      ((∑ r ∈ Finset.range n, ∑ k ∈ Finset.range n,
          if t.getD r 0 = t.getD k 0 then (A.getD r []).getD k 0 else 0 : ℕ) : ℤ) -
        ((∑ r ∈ Finset.range n, ∑ k ∈ Finset.range n,
          if t.getD r 0 = t.getD k 0 then 0 else (A.getD r []).getD k 0 : ℕ) : ℤ) := by
  have hb {j : ℕ} (hj : j < n) : t.getD j 0 < 2 := by
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact hs _ (List.getElem_mem _)
  simp only [form]
  push_cast
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k hk => ?_
  have h₁ := hb (Finset.mem_range.mp hr)
  have h₂ := hb (Finset.mem_range.mp hk)
  simp only [sgn]
  split_ifs <;> omega

/-! ### The verifier -/

-- Check that the matrix has `n` rows of length `n` and that the certificate lists one sign `0` or
-- `1` per index, then accept when `S + K.2 ≤ K.1 + D` for the two sums `S` and `D` above.
private def verify (q : Bits × Bits) : Bool :=
  let n := firstFrame q.1
  let m := firstFrame (afterFrame q.1)
  let K := afterFrame (afterFrame q.1)
  (bitDecode (α := MatrixCoverInstance) q.1).isSome &&
    (bitDecode (α := List ℕ) q.2).isSome && squareOk n m && signsOk n q.2 &&
    !decide (decodeNat (firstFrame K) + decodeNat (total otherTerm (delimit m ++ q.2)) <
      decodeNat (total equalTerm (delimit m ++ q.2)) + decodeNat (afterFrame K))

private theorem verify_iff {x w : Bits} {i : MatrixCoverInstance} {t : List ℕ}
    (hx : bitDecode x = some i) (hw : bitDecode w = some t) : verify (x, w) = true ↔
      WellFormed i ∧ t.length = i.1 ∧ (∀ s ∈ t, s < 2) ∧
        form i t ≤ (i.2.2.1 : ℤ) - i.2.2.2 := by
  obtain ⟨n, A, K₁, K₂⟩ := i
  obtain ⟨hn, hrest⟩ := decode_pair_fields hx
  obtain ⟨hm, hK⟩ := decode_pair_fields hrest
  obtain ⟨hK₁, hK₂⟩ := decode_pair_fields hK
  have en : decodeNat (firstFrame x) = n := Option.some.inj hn
  have ek₁ : decodeNat (firstFrame (afterFrame (afterFrame x))) = K₁ := Option.some.inj hK₁
  have ek₂ : decodeNat (afterFrame (afterFrame (afterFrame x))) = K₂ := Option.some.inj hK₂
  have key (hA : A.length = n) (hrow : ∀ row ∈ A, row.length = n) (ht : t.length = n)
      (hs : ∀ s ∈ t, s < 2) :
      decodeNat (total equalTerm (delimit (firstFrame (afterFrame x)) ++ w)) + K₂ ≤
          K₁ + decodeNat (total otherTerm (delimit (firstFrame (afterFrame x)) ++ w)) ↔
        form (n, A, (K₁, K₂)) t ≤ (K₁ : ℤ) - K₂ := by
    have hi := indices_eq (m := firstFrame (afterFrame x)) hw
    rw [ht] at hi
    rw [total_eq hi fun r hr k hk => (terms_eq hm hw hA hrow ht hr hk).1,
      total_eq hi fun r hr k hk => (terms_eq hm hw hA hrow ht hr hk).2, form_eq ht hs]
    omega
  simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, Bool.and_eq_true,
    squareOk_iff hm, signsOk_iff hw, Bool.not_eq_true', decide_eq_false_iff_not, not_lt, en,
    ek₁, ek₂]
  constructor
  · rintro ⟨⟨⟨hA, hrow⟩, ht, hs⟩, hc⟩
    exact ⟨⟨hA, hrow⟩, ht, hs, (key hA hrow ht hs).mp hc⟩
  · rintro ⟨⟨hA, hrow⟩, ht, hs, hc⟩
    exact ⟨⟨⟨hA, hrow⟩, ht, hs⟩, (key hA hrow ht hs).mpr hc⟩

/-! ### Polynomial time -/

-- A tabulated term sees the column index, the row index and the context, framed in that order.
private theorem polyPieces :
    IsPolyTime (fun s => differ (afterFrame (afterFrame s)) (firstFrame (afterFrame s)).length
      (firstFrame s).length) ∧
    IsPolyTime fun s => delimit (encodeNat (entry (firstFrame (afterFrame (afterFrame s)))
      (encodeNat (firstFrame (afterFrame s)).length) (encodeNat (firstFrame s).length))) := by
  have hf := polyFirstFrame
  have ha := polyAfterFrame
  have hlen : IsPolyTime fun s : Bits => encodeNat s.length := by
    convert CardinalitySubsetSum.polyFramedLength.comp hf using 2 with s
    simpa only [Function.comp_apply, List.append_nil] using
      (firstFrame_delimit (encodeNat s.length) []).symm
  have hc := ha.comp ha
  have hr := (ha.comp hf).comp hlen
  have hk := hf.comp hlen
  have hw := hc.comp ha
  have hx := polyFrameAt hr hw
  have hy := polyFrameAt hk hw
  have h0 : decodeNat ([] : Bits) = 0 := rfl
  refine ⟨combine Bool.or (polyNatLt hx hy) (polyNatLt hy hx), ?_⟩
  simpa only [entry, Function.comp_def, h0, add_zero] using
    (polyEncodeAdd (polyFrameAt hk (polyFrameAt hr (hc.comp hf))) (polyConst [])).comp
      polyDelimit

private theorem polyEqualTerm : IsPolyTime fun s => delimit (encodeNat (equalTerm
    (afterFrame (afterFrame s)) (firstFrame (afterFrame s)).length (firstFrame s).length)) := by
  obtain ⟨hd, he⟩ := polyPieces
  convert polyIte hd (polyConst (delimit (encodeNat 0))) he using 1
  funext s
  simp only [equalTerm]
  split <;> rfl

private theorem polyOtherTerm : IsPolyTime fun s => delimit (encodeNat (otherTerm
    (afterFrame (afterFrame s)) (firstFrame (afterFrame s)).length (firstFrame s).length)) := by
  obtain ⟨hd, he⟩ := polyPieces
  convert polyIte hd he (polyConst (delimit (encodeNat 0))) using 1
  funext s
  simp only [otherTerm]
  split <;> rfl

private theorem polyTotal {term : Bits → ℕ → ℕ → ℕ}
    (ht : IsPolyTime fun s => delimit (encodeNat (term (afterFrame (afterFrame s))
      (firstFrame (afterFrame s)).length (firstFrame s).length))) :
    IsPolyTime (total term) := by
  have hf := polyFirstFrame
  have ha := polyAfterFrame
  have hid : IsPolyTime (id : Bits → Bits) := polyDecode polyEncode
  have hm : IsPolyTime (marks [false]) := polyBlocks _ _ _
  have hrow : IsPolyTime fun s => (indices (afterFrame s)).flatMap fun k =>
      delimit (encodeNat (term (afterFrame s) (firstFrame s).length k)) := by
    simpa only [indices, List.length_replicate, Function.comp_apply, id_eq] using
      polyTabulate ((ha.comp ha).comp hm) hid
        (f := fun b s => delimit (encodeNat (term (afterFrame s) (firstFrame s).length b.length)))
        ht
  have hall : IsPolyTime fun c => (indices c).flatMap fun r => (indices c).flatMap fun k =>
      delimit (encodeNat (term c r k)) := by
    simpa only [indices, List.length_replicate, Function.comp_apply, id_eq] using
      polyTabulate (ha.comp hm) hid (f := fun a c => (indices c).flatMap fun k =>
        delimit (encodeNat (term c a.length k))) hrow
  exact (hall.comp Partition.MembershipMachine.isPolyTime_reduceToSubsetSum).comp hf

private theorem polyVerify : IsPolyTime verify := by
  have hf := polyFirstFrame
  have ha := polyAfterFrame
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := hf.comp hu
  have hw := ha.comp hu
  have hn := hx.comp hf
  have hm := (hx.comp ha).comp hf
  have hK := (hx.comp ha).comp ha
  have hc := polyPack hm hw
  have hsign : IsPolyTime fun s => isSign (firstFrame s) (afterFrame s) := by
    simpa only [isSign, decode_encodeNat] using polyNatLt ha (polyConst (encodeNat 2))
  have hInst : PolyDecodable MatrixCoverInstance := by
    have hl := polyDecodable_list (polyDecodable_list polyDecodable_nat)
    exact polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod hl (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
  have h := combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (hInst _ hx) (polyDecodable_list polyDecodable_nat _ hw))
    (combine Bool.and (polyFrameCountEq hn hm)
      (polyAllF (P := frameCountEq) (polyFrameCountEq hf ha) hn hm)))
    (combine Bool.and (polyFrameCountEq hn hw) (polyAllF (P := isSign) hsign hn hw)))
    (polyNotB (polyNatLt (polyEncodeAdd (hK.comp hf) (hc.comp (polyTotal polyOtherTerm)))
      (polyEncodeAdd (hc.comp (polyTotal polyEqualTerm)) (hK.comp ha))))
  refine polyFromRaw h fun ⟨x, w⟩ => ?_
  simp only [show bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w from rfl,
    Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode, verify,
    squareOk, signsOk, decode_encodeNat]

/-- **MATRIX COVER (with `≤ K`) belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem matrixCover_mem_NP :
    matrixCoverDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨(Polynomial.X + Polynomial.C 2) * (Polynomial.C 2 * (Polynomial.X + Polynomial.C 2) + 1),
    verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := MatrixCoverInstance) x with
  | none => simp [matrixCoverDec, verify, hx]
  | some i =>
    rw [matrixCoverDec, hx]
    change @decide (WellFormed i ∧ MatrixCoverFeasible i) _ = true ↔ _
    rw [decide_eq_true_eq, MatrixCoverFeasible]
    constructor
    · rintro ⟨hm, f, hf, hsum⟩
      let t := (List.range i.1).map fun j => if f j = 1 then 0 else 1
      have ht : t.length = i.1 := by simp [t]
      have hs : ∀ s ∈ t, s < 2 := by
        intro s hst
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hst
        split <;> omega
      have hsgn : ∀ j < i.1, sgn t j = f j := by
        intro j hj
        have hget : t.getD j 0 = if f j = 1 then 0 else 1 := by
          simp [t, List.getD_eq_getElem?_getD, hj]
        rw [sgn, hget]
        rcases hf j hj with h | h <;> simp [h]
      have hform : form i t = ∑ r ∈ Finset.range i.1, ∑ c ∈ Finset.range i.1,
          ((i.2.1.getD r []).getD c 0 : ℤ) * f r * f c :=
        Finset.sum_congr rfl fun r hr => Finset.sum_congr rfl fun c hc => by
          rw [hsgn r (Finset.mem_range.mp hr), hsgn c (Finset.mem_range.mp hc)]
      refine ⟨bitEncode t, ?_,
        (verify_iff hx (bitDecode_bitEncode t)).mpr ⟨hm, ht, hs, hform ▸ hsum⟩⟩
      have hn : i.1 ≤ x.length := hm.1 ▸ decoded_middle_list_length_le hx
      have hb := bounded_nat_list_encode_length_le t (x.length + 2) (by omega) fun s hst => by
        have := hs s hst
        omega
      simpa [Polynomial.eval_add, Polynomial.eval_mul] using hb
    · rintro ⟨w, _, hv⟩
      cases hw : bitDecode (α := List ℕ) w with
      | none => simp [verify, hw] at hv
      | some t =>
        obtain ⟨hm, _, _, hc⟩ := (verify_iff hx hw).mp hv
        refine ⟨hm, sgn t, fun j _ => ?_, hc⟩
        unfold sgn
        split <;> simp

end MetaMathlibExt.Complexity.NPComplete.MatrixCover
