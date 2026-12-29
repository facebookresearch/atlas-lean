/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.KClusteringSumDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.TravelingRepairmanMemNP
import CSLibExt.Complexity.NPComplete.ZeroForcingNumberHardness
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.PartitionMembership
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FlatMapRange
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import Mathlib.Algebra.BigOperators.Fin

/-!
# K-CLUSTERING SUM belongs to NP

The certificate gives one block number per point. The verifier loops only up to the number
of matrix rows, including when it checks that each of the `k` blocks occurs: it separately
checks `k ≤ n`. Summing over all ordered pairs with equal labels avoids enumerating blocks
in the cost calculation. The target field of the PARTITION to SUBSET SUM reduction adds
binary summands, first within each row and then across rows.
-/

namespace MetaMathlibExt.Complexity.NPComplete.KClusteringSum

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop FrameMap StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyConst polyFromRaw polySize)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open Clustering (ClusteringInstance distance)
open ZeroForcingNumber (polyLength)

/-! ### The verifier -/

private def metric (n : ℕ) (d : ℕ → ℕ → ℕ) : Bool :=
  (List.range n).all fun x => (List.range n).all fun y =>
    decide (d x y = d y x) && (decide (d x y = 0) == decide (x = y)) &&
      (List.range n).all fun z => !decide (d x y + d y z < d x z)

private def partition (n k : ℕ) (a : ℕ → ℕ) : Bool :=
  !decide (n < k) && ((List.range n).all fun x => decide (a x < k)) &&
    (List.range n).all fun j => !decide (j < k) ||
      !((List.range n).all fun x => !decide (a x = j))

private def cost (n : ℕ) (d : ℕ → ℕ → ℕ) (a : ℕ → ℕ) : ℕ :=
  ∑ x ∈ Finset.range n, ∑ y ∈ Finset.range n, if a y = a x then d x y else 0

private def label (w : Bits) (x : ℕ) := decodeNat (frameAt (encodeNat x) w)

private def entry (m : Bits) (x y : ℕ) := label (frameAt (encodeNat x) m) y

private def check (m k b w : Bits) : Bool :=
  let n := (frameMarks m).length
  allF frameCountEq (encodeNat n) m && decide (0 < decodeNat k) && decide (0 < decodeNat b) &&
    metric n (entry m) && frameCountEq (encodeNat n) w && partition n (decodeNat k) (label w) &&
    !decide (decodeNat b < cost n (entry m) (label w))

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := ClusteringInstance) q.1).isSome &&
    (bitDecode (α := List ℕ) q.2).isSome &&
    check (firstFrame q.1) (firstFrame (afterFrame q.1)) (afterFrame (afterFrame q.1)) q.2

/-! ### Correctness on all successful decodes -/

private theorem metric_iff (i : ClusteringInstance) :
    ((∀ row ∈ i.1, row.length = i.1.length) ∧ 0 < i.2.1 ∧ 0 < i.2.2 ∧
      metric i.1.length (distance i) = true) ↔ WellFormed i := by
  simp only [metric, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq, decide_eq_decide, Bool.not_eq_true', decide_eq_false_iff_not, not_lt]
  constructor
  · rintro ⟨hs, hk, hb, h⟩
    exact ⟨⟨hs, fun x hx y hy => (h x hx y hy).1.1,
      fun x hx => (h x hx x hx).1.2.mpr rfl, hk, hb⟩,
      fun x hx y hy => (h x hx y hy).1.2, fun x hx y hy => (h x hx y hy).2⟩
  · rintro ⟨⟨hs, hsym, -, hk, hb⟩, hz, ht⟩
    exact ⟨hs, hk, hb, fun x hx y hy => ⟨⟨hsym x hx y hy, hz x hx y hy⟩, ht x hx y hy⟩⟩

private theorem partition_iff (n k : ℕ) (a : ℕ → ℕ) :
    partition n k a = true ↔ k ≤ n ∧ (∀ x < n, a x < k) ∧ ∀ j < k, ∃ x < n, a x = j := by
  simp only [partition, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt,
    List.all_eq_true, List.mem_range, decide_eq_true_eq, Bool.or_eq_true, List.all_eq_false,
    Decidable.not_not, and_assoc, and_congr_right_iff]
  intro hkn _
  exact ⟨fun h j hj => (h j (hj.trans_le hkn)).resolve_left (not_le.mpr hj),
    fun h j _ => (le_or_gt k j).imp_right (h j)⟩

private theorem verify_iff {x w : Bits} {i : ClusteringInstance} {l : List ℕ}
    (hx : bitDecode x = some i) (hw : bitDecode w = some l) :
    verify (x, w) = true ↔ WellFormed i ∧ l.length = i.1.length ∧ i.2.1 ≤ i.1.length ∧
      (∀ u < i.1.length, l.getD u 0 < i.2.1) ∧ (∀ j < i.2.1, ∃ u < i.1.length, l.getD u 0 = j) ∧
      cost i.1.length (distance i) (fun u => l.getD u 0) ≤ i.2.2 := by
  obtain ⟨hm, hkb⟩ := decode_pair_fields (a := i.1) (b := i.2) hx
  obtain ⟨hk, hb⟩ := decode_pair_fields (a := i.2.1) (b := i.2.2) hkb
  have hn : (frameMarks (firstFrame x)).length = i.1.length := by
    obtain ⟨ps, hp, hs⟩ := Option.bind_eq_some_iff.mp hm
    rw [blocks_decode_sound hp, frameMarks_frames, List.length_replicate]
    exact (List.mapM_eq_some_iff_forall₂.mp hs).length_eq
  have hs := allF_decode (P := frameCountEq) (c := encodeNat i.1.length)
    (Q := fun row => decide (row.length = i.1.length)) hm (fun _ _ hr => by
      rw [frameCountEq_decode hr, decode_encodeNat])
  have hd : entry (firstFrame x) = distance i := by
    funext u v
    have h := TravelingRepairman.lookup_decode hm (d := []) rfl (encodeNat u)
    simpa only [entry, label, distance, decode_encodeNat] using
      (show decodeNat _ = _ from Option.some.inj
        (TravelingRepairman.lookup_decode h (d := 0) rfl (encodeNat v)))
  have hl : label w = fun u => l.getD u 0 := by
    funext u
    simpa only [label, decode_encodeNat] using (show decodeNat _ = _ from
      Option.some.inj (TravelingRepairman.lookup_decode hw (d := 0) rfl (encodeNat u)))
  simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, check, hn, hs, hd, hl,
    frameCountEq_decode hw, decode_encodeNat, show decodeNat _ = _ from Option.some.inj hk,
    show decodeNat _ = _ from Option.some.inj hb, Bool.and_eq_true, List.all_eq_true,
    decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, not_lt, partition_iff,
    ← metric_iff, and_assoc]

-- Group the outer sum by the block of its first index. The inner sum then selects
-- exactly the points in that same block, including the first point itself.
private theorem cost_eq {n k : ℕ} (d : ℕ → ℕ → ℕ) (a : ℕ → ℕ) (c : Fin n → Fin k)
    (h : ∀ x : Fin n, a x = (c x).val) :
    cost n d a = ∑ j : Fin k, ∑ x ∈ Finset.univ.filter (fun x => c x = j),
      ∑ y ∈ Finset.univ.filter (fun y => c y = j), d x y := by
  rw [cost, Finset.sum_range, ← Finset.sum_fiberwise _ c]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.sum_range, Finset.sum_filter]
  simp only [h, Fin.val_inj, (Finset.mem_filter.mp hx).2]

/-! ### Polynomial-time loops over the rows -/

-- Emit a bit on each failure and test whether the concatenated output is empty.
private theorem polyAllRange {g : Bits → Bits} (hg : IsPolyTime g) {p : Bits → ℕ → Bool}
    (hp : IsPolyTime fun s => p (afterFrame s) (firstFrame s).length) :
    IsPolyTime fun x => (List.range (g x).length).all (p x) := by
  have h := polyFlatMapRange (n := fun x => (g x).length)
    (f := fun x i => if p x i then [] else [true])
    (by simpa using! hg.comp (polySize Polynomial.X))
    (polyIte hp (polyConst []) (polyConst [true]))
  convert h.comp polyIsEmpty using 2 with x
  rw [Bool.eq_iff_iff]
  simp [List.flatMap_eq_nil_iff]

private theorem polySumRange {g : Bits → Bits} (hg : IsPolyTime g) {f : Bits → ℕ → ℕ}
    (hf : IsPolyTime fun s => encodeNat (f (afterFrame s) (firstFrame s).length)) :
    IsPolyTime fun x => encodeNat (∑ i ∈ Finset.range (g x).length, f x i) := by
  have h : IsPolyTime fun x => bitEncode ((List.range (g x).length).map (f x)) := by
    simp only [Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap, List.flatMap_map,
      BinaryNatEncoding.bitEncode_nat]
    exact polyFlatMapRange (n := fun x => (g x).length)
      (f := fun x i => delimit (encodeNat (f x i)))
      (by simpa using! hg.comp (polySize Polynomial.X)) (hf.comp polyDelimit)
  convert (h.comp Partition.MembershipMachine.isPolyTime_reduceToSubsetSum).comp polyFirstFrame
    using 2 with x
  simp only [Function.comp_apply, Partition.reduceToSubsetSum, bitDecode_bitEncode,
    Cslib.Complexity.Karp.encodeSS, firstFrame_delimit, ← List.sum_toFinset _ List.nodup_range,
    List.toFinset_range]

private theorem polyMetric {u m : Bits → Bits} (hu : IsPolyTime u) (hm : IsPolyTime m) :
    IsPolyTime fun s => metric (u s).length (entry (m s)) := by
  have f := polyAfterFrame
  have y := polyFirstFrame.comp polyLength
  have x := f.comp y
  have rows := f.comp (f.comp hm)
  have xy := polyFrameAt y (polyFrameAt x rows)
  have yx := polyFrameAt x (polyFrameAt y rows)
  have yz := polyFrameAt y (polyFrameAt x (f.comp rows))
  have xz := polyFrameAt y (polyFrameAt (f.comp x) (f.comp rows))
  unfold metric
  apply polyAllRange hu
  apply polyAllRange (f.comp hu)
  refine combine Bool.and (combine Bool.and (polyNatEq xy yx) ?_) ?_
  · simpa only [Function.comp_def, decode_encodeNat, show decodeNat [] = 0 from rfl] using!
      combine (fun a b => a == b) (polyNatEq xy (polyConst [])) (polyNatEq x y)
  · apply polyAllRange (f.comp (f.comp hu))
    simpa only [Function.comp_def, decode_encodeNat] using!
      polyNotB (polyNatLt (polyEncodeAdd (f.comp xy) yz) xz)

private theorem polyPartition {u k w : Bits → Bits} (hu : IsPolyTime u) (hk : IsPolyTime k)
    (hw : IsPolyTime w) :
    IsPolyTime fun s => partition (u s).length (decodeNat (k s)) (label (w s)) := by
  have f := polyAfterFrame
  have x := polyFirstFrame.comp polyLength
  unfold partition
  refine combine Bool.and (combine Bool.and ?_ ?_) ?_
  · simpa only [Function.comp_def, decode_encodeNat] using
      polyNotB (polyNatLt (hu.comp polyLength) hk)
  · apply polyAllRange hu
    exact polyNatLt (polyFrameAt x (f.comp hw)) (f.comp hk)
  · apply polyAllRange hu
    refine combine Bool.or ?_ (polyNotB ?_)
    · simpa only [Function.comp_def, decode_encodeNat] using polyNotB (polyNatLt x (f.comp hk))
    · apply polyAllRange (f.comp hu)
      simpa only [Function.comp_def, decode_encodeNat] using!
        polyNotB (polyNatEq (polyFrameAt x (f.comp (f.comp hw))) (f.comp x))

private theorem polyCost {u m w : Bits → Bits} (hu : IsPolyTime u) (hm : IsPolyTime m)
    (hw : IsPolyTime w) :
    IsPolyTime fun s => encodeNat (cost (u s).length (entry (m s)) (label (w s))) := by
  have f := polyAfterFrame
  have y := polyFirstFrame.comp polyLength
  have x := f.comp y
  have l := f.comp (f.comp hw)
  have d := polyFrameAt y (polyFrameAt x (f.comp (f.comp hm)))
  have h := polyIte (polyNatEq (polyFrameAt y l) (polyFrameAt x l))
    (d.comp Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat)
    (polyConst (encodeNat 0))
  unfold cost
  apply polySumRange hu
  apply polySumRange (f.comp hu)
  convert h using 2 with s
  simp only [Function.comp_apply, entry, label, decide_eq_true_eq,
    Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
  split <;> rename_i he <;> simp [he]

private theorem polyCheck {m k b w : Bits → Bits} (hm : IsPolyTime m) (hk : IsPolyTime k)
    (hb : IsPolyTime b) (hw : IsPolyTime w) :
    IsPolyTime fun s => check (m s) (k s) (b s) (w s) := by
  have hu := hm.comp (show IsPolyTime frameMarks from polyScan _ _ _)
  have hn := hu.comp polyLength
  have hs := polyAllF (P := frameCountEq) (polyFrameCountEq polyFirstFrame polyAfterFrame) hn hm
  have hp := combine Bool.and (combine Bool.and hs (polyNatLt (polyConst []) hk))
    (polyNatLt (polyConst []) hb)
  have hc := combine Bool.and (combine Bool.and (combine Bool.and hp (polyMetric hu hm))
    (polyFrameCountEq hn hw)) (polyPartition hu hk hw)
  simpa only [Function.comp_def, check, decode_encodeNat, show decodeNat [] = 0 from rfl] using
    combine Bool.and hc (polyNotB (polyNatLt hb (polyCost hu hm hw)))

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have x := polyFirstFrame.comp hu
  have w := polyAfterFrame.comp hu
  have l := polyDecodable_list polyDecodable_nat
  have i : PolyDecodable ClusteringInstance := polyDecodable_prod (polyDecodable_list l)
    (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have r := x.comp polyAfterFrame
  refine polyFromRaw (combine Bool.and (combine Bool.and (i _ x) (l _ w))
    (polyCheck (x.comp polyFirstFrame) (r.comp polyFirstFrame) (r.comp polyAfterFrame) w)) ?_
  rintro ⟨s, t⟩
  simp only [Function.comp_apply, verify, show bitEncode (s, t) = delimit (bitEncode s) ++
    bitEncode t from rfl, firstFrame_delimit, afterFrame_delimit, unframeBits_encode]

/-- **K-CLUSTERING SUM belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem kClusteringSum_mem_NP :
    kClusteringSumDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.X * (Polynomial.C 2 * Polynomial.X + 1), verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := ClusteringInstance) x with
  | none => simp [kClusteringSumDec, hx, verify]
  | some i =>
    simp only [kClusteringSumDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hi, c, hsurj, hc⟩
      have hk : i.2.1 ≤ i.1.length := by simpa using Fintype.card_le_of_surjective c hsurj
      have hn := decoded_fst_list_length_le (as := i.1) (b := i.2) hx
      let l := List.ofFn fun u => (c u).val
      have hl (u : Fin i.1.length) : l.getD u.val 0 = (c u).val := by
        simp [l, List.getD_eq_getElem?_getD]
      refine ⟨bitEncode l, ?_, (verify_iff hx (bitDecode_bitEncode l)).mpr
        ⟨hi, List.length_ofFn, hk, fun u hu => ?_, fun j hj => ?_, ?_⟩⟩
      · have hlt : ∀ a ∈ l, a < x.length := by
          intro a ha
          obtain ⟨u, rfl⟩ := List.mem_ofFn.mp ha
          exact (c u).isLt.trans_le (hk.trans hn)
        simpa using bounded_nat_list_encode_length_le l x.length (by simpa [l] using hn) hlt
      · rw [hl ⟨u, hu⟩]
        exact (c _).isLt
      · obtain ⟨u, he⟩ := hsurj ⟨j, hj⟩
        exact ⟨u, u.isLt, (hl u).trans (congrArg Fin.val he)⟩
      · rwa [cost_eq _ _ c hl]
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := List ℕ) w with
      | none => simp [verify, hw] at hv
      | some l =>
        obtain ⟨hi, -, -, ha, hs, hb⟩ := (verify_iff hx hw).mp hv
        let c : Fin i.1.length → Fin i.2.1 := fun u => ⟨l.getD u 0, ha _ u.isLt⟩
        refine ⟨hi, c, fun j => ?_, ?_⟩
        · obtain ⟨u, hu, he⟩ := hs _ j.isLt
          exact ⟨⟨u, hu⟩, Fin.ext he⟩
        · rwa [cost_eq _ _ c (fun _ => rfl)] at hb

end MetaMathlibExt.Complexity.NPComplete.KClusteringSum
