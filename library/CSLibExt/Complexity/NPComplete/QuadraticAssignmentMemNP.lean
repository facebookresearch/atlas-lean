/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.QuadraticAssignmentDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.BanksWinnerMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum
import CSLibExt.Computability.Complexity.Karp.PartitionMembership
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Tabulate
import Mathlib.Data.List.Perm.Subperm

/-!
# QUADRATIC ASSIGNMENT belongs to NP

The certificate encodes a list of locations, one per facility in index order. The verifier
checks the matrix dimensions, the permutation of locations, and the bound on the sum of
flow-distance products over all ordered pairs of facilities.
-/

namespace MetaMathlibExt.Complexity.NPComplete.QuadraticAssignment

open BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyDecode polyEncode polyFromRaw)
open BanksWinner (nodupRaw nodupRaw_nat polyNodupRaw)

private abbrev Bits := List Bool

private def matrixOk (n m : Bits) : Bool :=
  frameCountEq n m && allF frameCountEq n m

private theorem matrixOk_iff {m : Bits} {M : List (List ℕ)} (hm : bitDecode m = some M)
    (n : Bits) : matrixOk n m = true ↔
      M.length = decodeNat n ∧ ∀ r ∈ M, r.length = decodeNat n := by
  rw [matrixOk, frameCountEq_decode hm, allF_decode hm (fun _ _ hr => frameCountEq_decode hr n)]
  simp

private def inRange (n a : Bits) : Bool := decide (decodeNat a < decodeNat n)

private def permOk (n w : Bits) : Bool :=
  nodupRaw true w && frameCountEq n w && allF inRange n w

private theorem permOk_iff {w : Bits} {t : List ℕ} (hw : bitDecode w = some t) (n : Bits) :
    permOk n w = true ↔ t.Perm (List.range (decodeNat n)) := by
  have hr : allF inRange n w = t.all (fun a => decide (a < decodeNat n)) :=
    allF_decode hw fun _ _ h => by rw [inRange, Option.some.inj h]
  simp only [permOk, nodupRaw_nat hw, frameCountEq_decode hw, hr, Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true]
  constructor
  · rintro ⟨⟨hd, hl⟩, hb⟩
    exact (List.subperm_of_subset hd fun a ha => List.mem_range.mpr (hb a ha)).perm_of_length_le
      (by simp [hl])
  · intro ht
    exact ⟨⟨ht.nodup_iff.mpr List.nodup_range, ht.length_eq.trans List.length_range⟩,
      fun a ha => List.mem_range.mp (ht.subset ha)⟩

private def entry (m a b : Bits) : ℕ := decodeNat (frameAt b (frameAt a m))

private theorem entry_eq {m a b : Bits} {M : List (List ℕ)} {n : ℕ}
    (hm : bitDecode m = some M) (hn : M.length = n) (hr : ∀ r ∈ M, r.length = n)
    (ha : decodeNat a < n) (hb : decodeNat b < n) :
    entry m a b = (M.getD (decodeNat a) []).getD (decodeNat b) 0 := by
  have ha' : decodeNat a < M.length := hn ▸ ha
  have hb' : decodeNat b < (M.getD (decodeNat a) []).length := by
    rwa [List.getD_eq_getElem _ _ ha', hr _ (List.getElem_mem ha')]
  have hrow : bitDecode (frameAt a m) = some (M.getD (decodeNat a) []) := by
    rw [List.getD_eq_getElem _ _ ha']
    exact frameAt_decode hm ha'
  rw [entry, Option.some.inj (frameAt_decode hrow hb'), List.getD_eq_getElem _ _ hb']

-- The context carries the flow matrix, distance matrix, and the assignment, in that order.
private def costTerm (c : Bits) (a b : ℕ) : ℕ :=
  let p := encodeNat a
  let q := encodeNat b
  let w := afterFrame (afterFrame c)
  entry (firstFrame c) p q *
    entry (firstFrame (afterFrame c)) (frameAt p w) (frameAt q w)

-- Both loops are bounded by the number of certificate frames, not by the binary size field.
private def indices (c : Bits) : List ℕ :=
  List.range (marks [false] (afterFrame (afterFrame c))).length

private def rowTerms (c : Bits) (a : ℕ) : Bits :=
  (indices c).flatMap fun b => delimit (encodeNat (costTerm c a b))

private def cost (c : Bits) : Bits :=
  firstFrame (Partition.reduceToSubsetSum ((indices c).flatMap (rowTerms c)))

private abbrev assignmentCost (i : QuadraticAssignmentInstance) (t : List ℕ) : ℕ :=
  (Finset.range i.1).sum fun a => (Finset.range i.1).sum fun b =>
    (i.2.1.getD a []).getD b 0 *
      (i.2.2.1.getD (t.getD a 0) []).getD (t.getD b 0) 0

private theorem cost_eq {n K : ℕ} {f d w : Bits} {F D : List (List ℕ)} {t : List ℕ}
    (hf : bitDecode f = some F) (hd : bitDecode d = some D) (hw : bitDecode w = some t)
    (hm : WellFormed (n, F, D, K)) (ht : t.Perm (List.range n)) :
    decodeNat (cost (delimit f ++ (delimit d ++ w))) = assignmentCost (n, F, D, K) t := by
  let c := delimit f ++ (delimit d ++ w)
  have hl : t.length = n := ht.length_eq.trans List.length_range
  have hi : indices c = List.range n := by
    change (undelimitBlocks w).bind (List.mapM bitDecode) = some t at hw
    obtain ⟨ps, hp, ht'⟩ := Option.bind_eq_some_iff.mp hw
    have hlen := length_eq_of_mapM_eq_some bitDecode ht'
    simp [indices, c, blocks_decode_sound hp, marks_frames, List.flatten_replicate_singleton,
      ← hlen, hl]
  have hterm {a b : ℕ} (ha : a < n) (hb : b < n) : costTerm c a b =
      (F.getD a []).getD b 0 * (D.getD (t.getD a 0) []).getD (t.getD b 0) 0 := by
    have hloc {j : ℕ} (hj : j < n) : decodeNat (frameAt (encodeNat j) w) = t.getD j 0 := by
      have hj' : decodeNat (encodeNat j) < t.length := by simpa [hl] using hj
      simpa only [decode_encodeNat, List.getElem_eq_getD 0] using
        (Option.some.inj (frameAt_decode hw hj'))
    have hbound {j : ℕ} (hj : j < n) : t.getD j 0 < n := by
      rw [List.getD_eq_getElem _ _ (hl ▸ hj)]
      exact List.mem_range.mp (ht.subset (List.getElem_mem _))
    simp only [costTerm, c, firstFrame_delimit, afterFrame_delimit]
    rw [entry_eq hf hm.1 hm.2.1 (by simpa using ha) (by simpa using hb),
      entry_eq hd hm.2.2.1 hm.2.2.2 (by rw [hloc ha]; exact hbound ha)
        (by rw [hloc hb]; exact hbound hb), decode_encodeNat, decode_encodeNat, hloc ha, hloc hb]
  change decodeNat (cost c) = _
  unfold cost rowTerms
  rw [hi]
  let terms := (List.range n).flatMap fun a => (List.range n).map (costTerm c a)
  have he : bitEncode terms = (List.range n).flatMap (fun a =>
      (List.range n).flatMap fun b => delimit (encodeNat (costTerm c a b))) := by
    simp only [terms, Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap,
      List.flatMap_assoc, List.flatMap_map]
    rfl
  rw [← he]
  simp only [Partition.reduceToSubsetSum, bitDecode_bitEncode, Cslib.Complexity.Karp.encodeSS,
    firstFrame_delimit, decode_encodeNat, terms, List.flatMap_def, List.sum_flatten, List.map_map]
  simp only [Finset.sum_eq_multiset_sum, Finset.range_val, ← Multiset.coe_range,
    Multiset.map_coe, Multiset.sum_coe]
  congr 1
  refine List.map_congr_left fun a ha => ?_
  exact congrArg List.sum (List.map_congr_left fun b hb =>
    hterm (List.mem_range.mp ha) (List.mem_range.mp hb))

private def verify (q : Bits × Bits) : Bool :=
  let n := firstFrame q.1
  let r := afterFrame q.1
  let f := firstFrame r
  let d := firstFrame (afterFrame r)
  let K := afterFrame (afterFrame r)
  (bitDecode (α := QuadraticAssignmentInstance) q.1).isSome &&
    (bitDecode (α := List ℕ) q.2).isSome && (matrixOk n f && matrixOk n d) &&
    permOk n q.2 && !decide (decodeNat K < decodeNat (cost (delimit f ++ (delimit d ++ q.2))))

private theorem verify_iff {x w : Bits} {i : QuadraticAssignmentInstance} {t : List ℕ}
    (hx : bitDecode x = some i) (hw : bitDecode w = some t) : verify (x, w) = true ↔
      WellFormed i ∧ t.Perm (List.range i.1) ∧ assignmentCost i t ≤ i.2.2.2 := by
  obtain ⟨n, F, D, K⟩ := i
  obtain ⟨hn, hrest⟩ := decode_pair_fields hx
  obtain ⟨hf, hrest⟩ := decode_pair_fields hrest
  obtain ⟨hd, hk⟩ := decode_pair_fields hrest
  have en : decodeNat (firstFrame x) = n := Option.some.inj hn
  have ek : decodeNat (afterFrame (afterFrame (afterFrame x))) = K := Option.some.inj hk
  simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, Bool.and_eq_true,
    matrixOk_iff hf, matrixOk_iff hd, permOk_iff hw, Bool.not_eq_true', decide_eq_false_iff_not,
    not_lt, en, ek]
  constructor
  · rintro ⟨⟨⟨hF, hD⟩, ht⟩, hc⟩
    have hm : WellFormed (n, F, D, K) := ⟨hF.1, hF.2, hD.1, hD.2⟩
    exact ⟨hm, ht, (cost_eq hf hd hw hm ht) ▸ hc⟩
  · rintro ⟨hm, ht, hc⟩
    exact ⟨⟨⟨⟨hm.1, hm.2.1⟩, hm.2.2⟩, ht⟩, (cost_eq hf hd hw hm ht).symm ▸ hc⟩

private theorem polyCost : IsPolyTime cost := by
  have hf := polyFirstFrame
  have ha := polyAfterFrame
  have hid : IsPolyTime (id : Bits → Bits) := polyDecode polyEncode
  have hm : IsPolyTime (marks [false]) := polyBlocks _ _ _
  have hlen : IsPolyTime fun s : Bits => encodeNat s.length := by
    convert CardinalitySubsetSum.polyFramedLength.comp hf using 2 with s
    simpa only [Function.comp_apply, List.append_nil] using
      (firstFrame_delimit (encodeNat s.length) []).symm
  have hc := ha.comp ha
  have hp := (ha.comp hf).comp hlen
  have hq := hf.comp hlen
  have hw := hc.comp hc
  have ht : IsPolyTime fun s => delimit (encodeNat
      (costTerm (afterFrame (afterFrame s)) (firstFrame (afterFrame s)).length
        (firstFrame s).length)) :=
    (polyEncodeMul (polyFrameAt hq (polyFrameAt hp (hc.comp hf)))
      (polyFrameAt (polyFrameAt hq hw)
        (polyFrameAt (polyFrameAt hp hw) ((hc.comp ha).comp hf)))).comp polyDelimit
  have hr : IsPolyTime fun s => rowTerms (afterFrame s) (firstFrame s).length := by
    simpa only [rowTerms, indices, List.length_replicate, Function.comp_apply, id_eq] using
      (polyTabulate ((ha.comp hc).comp hm) hid
        (f := fun b s => delimit (encodeNat
          (costTerm (afterFrame s) (firstFrame s).length b.length))) ht)
  have hs : IsPolyTime fun c => (indices c).flatMap (rowTerms c) := by
    simpa only [indices, List.length_replicate, Function.comp_apply, id_eq] using
      (polyTabulate (hc.comp hm) hid (f := fun a c => rowTerms c a.length) hr)
  exact (hs.comp Partition.MembershipMachine.isPolyTime_reduceToSubsetSum).comp hf

private theorem polyVerify : IsPolyTime verify := by
  have hf := polyFirstFrame
  have ha := polyAfterFrame
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := hf.comp hu
  have hw := ha.comp hu
  have hn := hx.comp hf
  have hr := hx.comp ha
  have hF := hr.comp hf
  have hD := (hr.comp ha).comp hf
  have hK := hr.comp (ha.comp ha)
  have hmat {m : Bits → Bits} (hm : IsPolyTime m) :
      IsPolyTime fun s => matrixOk (firstFrame (unframeBits (firstFrame s))) (m s) :=
    combine Bool.and (polyFrameCountEq hn hm)
      (polyAllF (P := frameCountEq) (polyFrameCountEq hf ha) hn hm)
  have hperm : IsPolyTime fun s =>
      permOk (firstFrame (unframeBits (firstFrame s))) (unframeBits (afterFrame s)) :=
    combine Bool.and (combine Bool.and (polyNodupRaw true hw) (polyFrameCountEq hn hw))
      (polyAllF (P := inRange) (polyNatLt ha hf) hn hw)
  have hInst : PolyDecodable QuadraticAssignmentInstance := by
    have hm := polyDecodable_list (polyDecodable_list polyDecodable_nat)
    exact polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod hm (polyDecodable_prod hm polyDecodable_nat))
  have h := combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (hInst _ hx) (polyDecodable_list polyDecodable_nat _ hw))
    (combine Bool.and (hmat hF) (hmat hD))) hperm)
    (polyNotB (polyNatLt hK ((polyPack hF (polyPack hD hw)).comp polyCost)))
  refine polyFromRaw h fun ⟨x, w⟩ => ?_
  simp only [show bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w from rfl,
    Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode, verify]

/-- **QUADRATIC ASSIGNMENT belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem quadraticAssignment_mem_NP :
    quadraticAssignmentDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.X * (Polynomial.C 2 * Polynomial.X + 1), verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := QuadraticAssignmentInstance) x with
  | none => simp [quadraticAssignmentDec, verify, hx]
  | some i =>
    rw [quadraticAssignmentDec, hx]
    change @decide (WellFormed i ∧ QuadraticAssignmentFeasible i) _ = true ↔ _
    rw [decide_eq_true_eq, QuadraticAssignmentFeasible]
    constructor
    · rintro ⟨hm, t, ht, hcost⟩
      refine ⟨bitEncode t, ?_, (verify_iff hx (bitDecode_bitEncode t)).mpr ⟨hm, ht, hcost⟩⟩
      have hn : i.1 ≤ x.length := hm.1 ▸ decoded_middle_list_length_le hx
      have hl : t.length ≤ x.length := (ht.length_eq.trans List.length_range).le.trans hn
      simpa using bounded_nat_list_encode_length_le t x.length hl fun a ha =>
        (List.mem_range.mp (ht.subset ha)).trans_le hn
    · rintro ⟨w, _, hv⟩
      cases hw : bitDecode (α := List ℕ) w with
      | none => simp [verify, hw] at hv
      | some t =>
        obtain ⟨hm, ht, hc⟩ := (verify_iff hx hw).mp hv
        exact ⟨hm, t, ht, hc⟩

end MetaMathlibExt.Complexity.NPComplete.QuadraticAssignment
