/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.BottleneckTravelingSalesmanDistancesOneTwoDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
public import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.SatVerifierSpec
import Mathlib.Data.List.Perm.Subperm
import Mathlib.Data.List.Rotate

/-!
# NP membership for bottleneck traveling salesman with distances 1 and 2

The certificate is the canonical encoding of a tour. Once the verifier has checked that the
cities form a permutation, it uses that same list to enumerate the rows and columns for the
matrix checks. This avoids a loop bounded by the value of an unchecked binary city count.
Zipping the tour with its rotation checks all edges, including the return to the first city.
-/

namespace MetaMathlibExt.Complexity.NPComplete.BottleneckTravelingSalesmanDistancesOneTwo

open BitstringEncoding Computability ComplexityTheory
open BottleneckTravelingSalesman (BottleneckTravelingSalesmanInstance dist)
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

/-! ### Checking the permutation -/

-- Only the certificate must use canonical city codes: equal cities must have equal frames
-- for the multiplicity check. Instance fields can use any code accepted by the decoder.
private def city (n p : List Bool) : Bool :=
  decide (encodeNat (decodeNat p) = p) && decide (decodeNat p < decodeNat n)

private def permutation (n w : List Bool) : Bool :=
  allF city n w && frameCountEq n w && FrameCount.countCheck false w [true, true]

private theorem permutation_iff (n w : List Bool) :
    permutation n w = true ↔ ∃ t : List ℕ, w = bitEncode t ∧ t.Perm (List.range (decodeNat n)) := by
  have spec (ps : List (List Bool)) (h : undelimitBlocks w = some ps) :
      permutation n w = true ↔
        ((∀ p ∈ ps, encodeNat (decodeNat p) = p ∧ decodeNat p < decodeNat n) ∧
          ps.length = decodeNat n) ∧ ps.Nodup := by
    simp only [permutation, allF, city, frameCountEq, FrameCount.countCheck, h, Bool.and_eq_true,
      List.all_eq_true, decide_eq_true_eq, beq_iff_eq, decide_eq_false_iff_not, List.length_cons,
      List.length_nil, List.nodup_iff_count_eq_one]
    apply and_congr_right'
    apply forall_congr'
    intro p
    apply forall_congr'
    intro hp
    have := List.count_pos_iff.mpr hp
    omega
  constructor
  · intro hw
    cases h : undelimitBlocks w with
    | none => simp [permutation, allF, h] at hw
    | some ps =>
      obtain ⟨⟨hc, hl⟩, hd⟩ := (spec ps h).mp hw
      refine ⟨ps.map decodeNat, ?_, ?_⟩
      · rw [blocks_decode_sound h]
        change _ = (((ps.map decodeNat).map encodeNat).map delimit).flatten
        have he : (ps.map decodeNat).map encodeNat = ps := by
          rw [List.map_map]
          exact List.map_congr_left (fun p hp => (hc p hp).1) |>.trans (List.map_id _)
        rw [he]
      · have hnd : (ps.map decodeNat).Nodup := by
          apply (List.nodup_map_iff_inj_on hd).mpr
          intro a ha b hb hab
          exact (hc a ha).1.symm.trans ((congrArg encodeNat hab).trans (hc b hb).1)
        refine (List.subperm_of_subset hnd ?_).perm_of_length_le (by simp [hl])
        intro a ha
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
        exact List.mem_range.mpr (hc p hp).2
  · rintro ⟨t, rfl, ht⟩
    apply (spec (t.map encodeNat) (undelimitBlocks_flatten_delimit _)).mpr
    refine ⟨⟨?_, by simpa using ht.length_eq⟩, ?_⟩
    · intro p hp
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hp
      simpa using List.mem_range.mp (ht.subset ha)
    · exact (ht.nodup_iff.mpr List.nodup_range).map
        (Function.LeftInverse.injective decode_encodeNat)

private theorem polyCity : IsPolyTime fun s => city (firstFrame s) (afterFrame s) := by
  let step := fun (_ b : Bool) => (b, ([] : List Bool))
  have last (p : List Bool) (q : Bool) :
      scan step (fun b => [b]) q p = [p.getLast?.getD q] := by
    induction p generalizing q with
    | nil => rfl
    | cons b p ih =>
      rw [scan, List.nil_append, ih, List.getLast?_cons]
      cases p.getLast? <;> rfl
  have canon : IsPolyTime fun s =>
      decide (encodeNat (decodeNat (afterFrame s)) = afterFrame s) := by
    convert polyHead (polyAfterFrame.comp (polyScan step (fun b => [b]) true)) using 2 with s
    rw [Bool.eq_iff_iff, decide_eq_true_eq, Cslib.Complexity.SatVerifier.encodeNat_decodeNat_eq_iff]
    simp only [Function.comp_apply, last, List.headD_cons]
    cases h : (afterFrame s).getLast? with
    | none => simp [List.getLast?_eq_none_iff.mp h]
    | some b =>
      have hn : afterFrame s ≠ [] := by intro he; simp [he] at h
      simp [hn]
  exact combine Bool.and canon (polyNatLt polyAfterFrame polyFirstFrame)

/-! ### Reading the matrix -/

public theorem decode_at {α : Type} [BitstringEncoding α] {d : α}
    (hd : bitDecode [] = some d) {x : List Bool} {xs : List α}
    (hx : bitDecode x = some xs) (a : List Bool) :
    bitDecode (frameAt a x) = some (xs.getD (decodeNat a) d) := by
  by_cases ha : decodeNat a < xs.length
  · rw [List.getD_eq_getElem _ _ ha]
    exact frameAt_decode hx ha
  obtain ⟨ps, hp, hm⟩ := Option.bind_eq_some_iff.mp hx
  have hl := length_eq_of_mapM_eq_some _ hm
  simp only [frameAt, hp, List.getD_eq_default _ _ (show ps.length ≤ decodeNat a by omega),
    List.getD_eq_default _ _ (not_lt.mp ha), hd]

private def entry (D a b : List Bool) : List Bool := frameAt b (frameAt a D)

private theorem entry_eq {D : List Bool} {d : List (List ℕ)} (h : bitDecode D = some d)
    (a b : List Bool) : decodeNat (entry D a b) = dist d (decodeNat a) (decodeNat b) :=
  Option.some.inj (decode_at (d := 0) rfl (decode_at (d := []) rfl h a) b)

-- A symmetric entry below three is legal precisely when it vanishes on the diagonal only.
private def cell (c b : List Bool) : Bool :=
  let D := firstFrame c
  let a := afterFrame c
  let v := entry D a b
  decide (decodeNat v = decodeNat (entry D b a)) && decide (decodeNat v < decodeNat [true, true]) &&
    (decide (decodeNat a = decodeNat b) == v.isEmpty)

private def rowCells (c a : List Bool) : Bool :=
  allF cell (delimit (firstFrame c) ++ a) (afterFrame c)

private def matrix (n D w : List Bool) : Bool :=
  frameCountEq n D && allF frameCountEq n D && allF rowCells (delimit D ++ w) w

private def validCell (d : List (List ℕ)) (a b : ℕ) : Bool :=
  decide (dist d a b = dist d b a) && decide (dist d a b < 3) &&
    (decide (a = b) == decide (dist d a b = 0))

private theorem matrix_iff {D w : List Bool} {d : List (List ℕ)} {t : List ℕ}
    (hD : bitDecode D = some d) (hw : bitDecode w = some t) (n : List Bool)
    (ht : t.Perm (List.range (decodeNat n))) :
    matrix n D w = true ↔ d.length = decodeNat n ∧ (∀ r ∈ d, r.length = decodeNat n) ∧
      ∀ a < decodeNat n, ∀ b < decodeNat n, validCell d a b = true := by
  have hc (a b : List Bool) :
      cell (delimit D ++ a) b = validCell d (decodeNat a) (decodeNat b) := by
    have he (v : List Bool) : v.isEmpty = decide (decodeNat v = 0) := by
      rw [Bool.eq_iff_iff, decide_eq_true_eq, decodeNat_eq_zero_iff]
      simp
    simp only [cell, firstFrame_delimit, afterFrame_delimit, he, entry_eq hD, validCell]
    rfl
  have hr (a : List Bool) : rowCells (delimit D ++ w) a = t.all (validCell d (decodeNat a)) := by
    rw [rowCells, firstFrame_delimit, afterFrame_delimit]
    exact allF_decode hw fun b j hb => by rw [hc, Option.some.inj hb]
  have hm : allF rowCells (delimit D ++ w) w = t.all (fun a => t.all (validCell d a)) :=
    allF_decode hw fun a i ha => by rw [hr, Option.some.inj ha]
  have hl : allF frameCountEq n D = d.all (fun r => decide (r.length = decodeNat n)) :=
    allF_decode hD fun _ _ h => frameCountEq_decode h n
  simp only [matrix, frameCountEq_decode hD, hl, hm, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, ht.mem_iff, List.mem_range, and_assoc]

private theorem wellFormed_iff {D : List Bool} {d : List (List ℕ)} {t : List ℕ}
    (hD : bitDecode D = some d) (n B : List Bool) (ht : t.Perm (List.range (decodeNat n))) :
    (!n.isEmpty && !B.isEmpty && matrix n D (bitEncode t)) = true ↔
      WellFormed (decodeNat n, d, decodeNat B) := by
  have pos (p : List Bool) : (!p.isEmpty) = true ↔ 0 < decodeNat p := by
    rw [Nat.pos_iff_ne_zero, Ne, decodeNat_eq_zero_iff]
    simp
  simp only [Bool.and_eq_true, pos, matrix_iff hD (bitDecode_bitEncode t) n ht, validCell,
    beq_iff_eq, decide_eq_decide, decide_eq_true_eq, WellFormed,
    BottleneckTravelingSalesman.WellFormed]
  constructor
  · rintro ⟨⟨hn, hB⟩, hd, hr, hc⟩
    refine ⟨⟨hn, hd, hr, fun a ha b hb => (hc a ha b hb).1.1,
      fun a ha => (hc a ha a ha).2.mp rfl, ?_, hB⟩, ?_⟩
    · intro a ha b hb hne
      exact Nat.pos_of_ne_zero (mt (hc a ha b hb).2.mpr hne)
    · intro a ha b hb hne
      have := hc a ha b hb
      omega
  · rintro ⟨⟨hn, hd, hr, hs, hz, hp, hB⟩, h12⟩
    refine ⟨⟨hn, hB⟩, hd, hr, fun a ha b hb => ⟨⟨hs a ha b hb, ?_⟩, ?_⟩⟩
    · by_cases he : a = b
      · rw [he, hz b hb]; decide
      · have := h12 a ha b hb he
        omega
    · exact ⟨fun he => he ▸ hz a ha, fun h => by_contra fun he => (hp a ha b hb he).ne' h⟩

/-! ### Checking the cyclic edges -/

private def edge (c a b : List Bool) : Bool :=
  !decide (decodeNat (afterFrame c) < decodeNat (entry (firstFrame c) a b))

private def edges (D B w : List Bool) : Bool :=
  all2 edge (delimit D ++ B) w (afterFrame w ++ delimit (firstFrame w))

private theorem edges_iff {D : List Bool} {d : List (List ℕ)} (hD : bitDecode D = some d)
    (B : List Bool) {t : List ℕ} (ht : 0 < t.length) :
    edges D B (bitEncode t) = true ↔ ∀ j < t.length,
      dist d (t.getD j 0) (t.getD ((j + 1) % t.length) 0) ≤ decodeNat B := by
  have rot : afterFrame (bitEncode t) ++ delimit (firstFrame (bitEncode t)) =
      bitEncode (t.rotate 1) := by
    cases t with
    | nil => simp at ht
    | cons a l =>
      rw [List.rotate_cons_succ, List.rotate_zero]
      change afterFrame (delimit (bitEncode a) ++ bitEncode l) ++
        delimit (firstFrame (delimit (bitEncode a) ++ bitEncode l)) =
          (((l ++ [a]).map bitEncode).map delimit).flatten
      rw [afterFrame_delimit, firstFrame_delimit]
      simp only [List.map_append, List.map_cons, List.map_nil, List.flatten_append,
        List.flatten_cons, List.flatten_nil, List.append_nil]
      rfl
  rw [edges, rot, all2_decode (Q := fun a b => !decide (decodeNat B < dist d a b))
    (bitDecode_bitEncode t) (bitDecode_bitEncode (t.rotate 1)) (fun a b i j ha hb => by
      rw [edge, afterFrame_delimit, firstFrame_delimit, entry_eq hD, Option.some.inj ha,
        Option.some.inj hb])]
  simp only [List.length_rotate, decide_true, Bool.true_and, List.all_eq_true,
    List.forall_mem_iff_getElem, List.getElem_zip, List.getElem_rotate, List.length_zip,
    min_self, Bool.not_eq_true', decide_eq_false_iff_not, not_lt]
  simp only [List.getElem_eq_getD 0]

private def verify (q : List Bool × List Bool) : Bool :=
  let n := firstFrame q.1
  let D := firstFrame (afterFrame q.1)
  let B := afterFrame (afterFrame q.1)
  (bitDecode (α := BottleneckTravelingSalesmanInstance) q.1).isSome && permutation n q.2 &&
    (!n.isEmpty && !B.isEmpty && matrix n D q.2) && edges D B q.2

private theorem verify_iff {x : List Bool} {i : BottleneckTravelingSalesmanInstance}
    (hx : bitDecode x = some i) (w : List Bool) :
    verify (x, w) = true ↔ WellFormed i ∧ ∃ t : List ℕ, w = bitEncode t ∧
      t.Perm (List.range i.1) ∧ ∀ j < i.1,
        dist i.2.1 (t.getD j 0) (t.getD ((j + 1) % i.1) 0) ≤ i.2.2 := by
  obtain ⟨m, d, k⟩ := i
  obtain ⟨hm, hrest⟩ := decode_pair_fields hx
  obtain ⟨hD, hk⟩ := decode_pair_fields hrest
  have em : decodeNat (firstFrame x) = m := Option.some.inj hm
  have ek : decodeNat (afterFrame (afterFrame x)) = k := Option.some.inj hk
  subst m k
  simp only [verify, hx, Option.isSome_some, Bool.true_and]
  rw [Bool.and_eq_true, Bool.and_eq_true, permutation_iff]
  constructor
  · rintro ⟨⟨⟨t, rfl, ht⟩, hmat⟩, he⟩
    have hf := (wellFormed_iff hD _ _ ht).mp hmat
    have hl := ht.length_eq.trans List.length_range
    refine ⟨hf, t, rfl, ht, ?_⟩
    simpa only [hl] using (edges_iff hD _ (t := t) (hl.symm ▸ hf.1.1)).mp he
  · rintro ⟨hf, t, rfl, ht, he⟩
    have hl := ht.length_eq.trans List.length_range
    refine ⟨⟨⟨t, rfl, ht⟩, (wellFormed_iff hD _ _ ht).mpr hf⟩, ?_⟩
    apply (edges_iff hD _ (t := t) (hl.symm ▸ hf.1.1)).mpr
    simpa only [hl] using he

/-! ### Polynomial running time and certificate length -/

private theorem polyEntry {D a b : List Bool → List Bool} (hD : IsPolyTime D)
    (ha : IsPolyTime a) (hb : IsPolyTime b) : IsPolyTime fun s => entry (D s) (a s) (b s) :=
  polyFrameAt hb (polyFrameAt ha hD)

private theorem polyMatrix {n D w : List Bool → List Bool} (hn : IsPolyTime n)
    (hD : IsPolyTime D) (hw : IsPolyTime w) : IsPolyTime fun s => matrix (n s) (D s) (w s) := by
  have hf := polyFirstFrame
  have ha := polyAfterFrame
  have hv := polyEntry (hf.comp hf) (hf.comp ha) ha
  have hc : IsPolyTime fun s => cell (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and (polyNatEq hv (polyEntry (hf.comp hf) ha (hf.comp ha)))
      (polyNatLt hv (polyConst [true, true])))
      (combine (· == ·) (polyNatEq (hf.comp ha) ha) (hv.comp polyIsEmpty))
  have hr : IsPolyTime fun s => rowCells (firstFrame s) (afterFrame s) :=
    polyAllF hc (polyPack (hf.comp hf) ha) (hf.comp ha)
  exact combine Bool.and (combine Bool.and (polyFrameCountEq hn hD)
    (polyAllF (P := frameCountEq) (polyFrameCountEq hf ha) hn hD)) (polyAllF hr (polyPack hD hw) hw)

private theorem polyVerify : IsPolyTime verify := by
  have hf := polyFirstFrame
  have ha := polyAfterFrame
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := hf.comp hu
  have hw := ha.comp hu
  have hn := hx.comp hf
  have hD := (hx.comp ha).comp hf
  have hB := (hx.comp ha).comp ha
  have hi : PolyDecodable BottleneckTravelingSalesmanInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list (polyDecodable_list polyDecodable_nat)) polyDecodable_nat)
  have hp : IsPolyTime fun s => permutation (firstFrame (unframeBits (firstFrame s)))
      (unframeBits (afterFrame s)) :=
    combine Bool.and (combine Bool.and (polyAllF polyCity hn hw) (polyFrameCountEq hn hw))
      ((polyPair hw (polyConst [true, true])).comp (FrameCount.isPolyTime_countCheck false))
  have hm := combine Bool.and (combine Bool.and (polyNotB (hn.comp polyIsEmpty))
    (polyNotB (hB.comp polyIsEmpty))) (polyMatrix hn hD hw)
  have he : IsPolyTime fun s => edge (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    polyNotB (polyNatLt (hf.comp ha) (polyEntry (hf.comp hf) (ha.comp hf) (ha.comp ha)))
  have ht := polyAll2 he (polyPack hD hB) hw
    (polyAppend (hw.comp ha) ((hw.comp hf).comp polyDelimit))
  apply polyFromRaw (combine Bool.and (combine Bool.and (combine Bool.and (hi _ hx) hp) hm) ht)
  rintro ⟨x, w⟩
  simp only [show bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w from rfl,
    Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode, verify,
    edges]

/-- **BOTTLENECK TRAVELING SALESMAN belongs to NP with distances 1 and 2.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem bottleneckTravelingSalesmanDistancesOneTwo_mem_NP :
    bottleneckTravelingSalesmanDistancesOneTwoDec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.X * (Polynomial.C 2 * Polynomial.X + 1), verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := BottleneckTravelingSalesmanInstance) x with
  | none => simp [bottleneckTravelingSalesmanDistancesOneTwoDec, hx, verify]
  | some i =>
    simp only [bottleneckTravelingSalesmanDistancesOneTwoDec, hx, decide_eq_true_eq, verify_iff hx]
    constructor
    · rintro ⟨hf, t, ht, he⟩
      refine ⟨bitEncode t, ?_, hf, t, rfl, ht, he⟩
      have hn : i.1 ≤ x.length := hf.1.2.1 ▸ decoded_middle_list_length_le hx
      have hl : t.length ≤ x.length := (ht.length_eq.trans List.length_range).le.trans hn
      simpa using bounded_nat_list_encode_length_le t x.length hl fun a ha =>
        (List.mem_range.mp (ht.subset ha)).trans_le hn
    · rintro ⟨_, _, hf, t, _, ht, he⟩
      exact ⟨hf, t, ht, he⟩

end MetaMathlibExt.Complexity.NPComplete.BottleneckTravelingSalesmanDistancesOneTwo
