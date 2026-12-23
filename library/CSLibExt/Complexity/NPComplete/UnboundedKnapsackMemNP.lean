/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UnboundedKnapsackDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum
import CSLibExt.Computability.Complexity.Karp.PartitionMembership
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.Tabulate
import Mathlib.Data.List.GetD

/-!
# UNBOUNDED KNAPSACK belongs to NP

The decision problem `unboundedKnapsackDec` belongs to `Cslib.Complexity.NP`,
even when items of weight zero are allowed.
-/

namespace MetaMathlibExt.Complexity.NPComplete.UnboundedKnapsack

open BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity.PolynomialEncoding FrameLoop FrameMap StreamScan
open Cslib.Complexity.DenseSAT.Converter (bitEncode_eq_flatMap)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private def fits (i : UnboundedKnapsackInstance) (m : List ℕ) : Prop :=
  m.length = i.1.length ∧
    (∑ j ∈ Finset.range i.1.length, m.getD j 0 * (i.1.getD j (0, 0)).1) ≤ i.2.1 ∧
    i.2.2 ≤ ∑ j ∈ Finset.range i.1.length, m.getD j 0 * (i.1.getD j (0, 0)).2

private theorem short_certificate {x : Bits} {i : UnboundedKnapsackInstance}
    (hx : bitDecode x = some i) (hf : UnboundedKnapsackFeasible i) :
    ∃ m, fits i m ∧ (bitEncode m).length ≤ x.length * (2 * (x.length + 1) + 1) := by
  obtain ⟨m, hl, hw, hv⟩ := hf
  -- Capacity does not bound the number of zero-weight items. Capping each count at the
  -- target never increases weight. If we discard any copies of a positive-value item,
  -- its remaining copies alone reach the target; otherwise the total value is unchanged.
  let c := m.map (min i.2.2)
  have hc : c.length = i.1.length := by simpa [c]
  have hget (j : ℕ) : c.getD j 0 = min i.2.2 (m.getD j 0) := by
    simpa [c] using List.getD_map m 0 (n := j) (min i.2.2)
  refine ⟨c, ⟨hc, ?_, ?_⟩, ?_⟩
  · refine le_trans (Finset.sum_le_sum fun j _ => ?_) hw
    rw [hget]
    exact Nat.mul_le_mul_right _ (min_le_right _ _)
  · by_cases h : ∃ j ∈ Finset.range i.1.length,
        i.2.2 < m.getD j 0 ∧ 0 < (i.1.getD j (0, 0)).2
    · obtain ⟨j, hj, ht, hp⟩ := h
      refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hj)
      rw [hget, min_eq_left ht.le]
      exact Nat.le_mul_of_pos_right _ hp
    · refine hv.trans (Finset.sum_le_sum fun j hj => ?_)
      rw [hget]
      by_cases hz : (i.1.getD j (0, 0)).2 = 0
      · rw [hz, mul_zero, mul_zero]
      have hm : m.getD j 0 ≤ i.2.2 := le_of_not_gt fun ht =>
        h ⟨j, hj, ht, Nat.pos_of_ne_zero hz⟩
      rw [min_eq_right hm]
  · have ht : i.2.2.size ≤ x.length + 1 := by
      have he : decodeNat (afterFrame (afterFrame x)) = i.2.2 :=
        Option.some.inj (decode_pair_fields (decode_pair_fields hx).2).2
      rw [← he]
      exact (MinimumEquivalentDigraph.size_decodeNat_le _).trans
        (Nat.add_le_add_right ((length_afterFrame_le _).trans (length_afterFrame_le x)) 1)
    refine (list_nat_encode_length_le c (x.length + 1) ?_).trans
      (Nat.mul_le_mul_right _ (hc.le.trans (decoded_fst_list_length_le hx)))
    intro a ha
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
    exact (Nat.size_le_size (min_le_left _ _)).trans ht

/-! ### Computing a weighted sum from two lists of frames -/

private def contribution (field : Bits → Bits) (items w : Bits) (j : ℕ) : ℕ :=
  decodeNat (frameAt (encodeNat j) w) * decodeNat (field (frameAt (encodeNat j) items))

private def total (field : Bits → Bits) (items w : Bits) : Bits :=
  encodeNat (((List.range (frameMarks w).length).map (contribution field items w)).sum)

private theorem polyTotal {field items w : Bits → Bits}
    (hbin : IsPolyTime fun u : Bits => encodeNat u.length) (hf : IsPolyTime field)
    (hi : IsPolyTime items) (hw : IsPolyTime w) :
    IsPolyTime fun s => total field (items s) (w s) := by
  -- Tabulate the product of each multiplicity with the item's weight or value.
  -- The first field of the PARTITION reduction on this list is the sum of the products.
  let entry (u p : Bits) := delimit (encodeNat
    (contribution field (firstFrame p) (afterFrame p) u.length))
  have hentry : IsPolyTime fun s => entry (firstFrame s) (afterFrame s) := by
    have hj := polyFirstFrame.comp hbin
    exact (polyEncodeMul (polyFrameAt hj (polyAfterFrame.comp polyAfterFrame))
      ((polyFrameAt hj (polyAfterFrame.comp polyFirstFrame)).comp hf)).comp polyDelimit
  have hm : IsPolyTime frameMarks := polyScan _ _ _
  have ht := polyTabulate (hw.comp hm) (polyPack hi hw) (f := entry) hentry
  have hp : IsPolyTime fun s => bitEncode
      ((List.range (frameMarks (w s)).length).map (contribution field (items s) (w s))) := by
    simpa only [entry, firstFrame_delimit, afterFrame_delimit, List.length_replicate,
      bitEncode_eq_flatMap, List.flatMap_map, Function.comp_def, BinaryNatEncoding.bitEncode_nat]
      using ht
  convert (hp.comp Partition.MembershipMachine.isPolyTime_reduceToSubsetSum).comp
    polyFirstFrame using 2 with s
  simp only [Function.comp_apply, Partition.reduceToSubsetSum, bitDecode_bitEncode,
    Cslib.Complexity.Karp.encodeSS, firstFrame_delimit, total]

private theorem marks_length {w : Bits} {m : List ℕ} (hw : bitDecode w = some m) :
    (frameMarks w).length = m.length := by
  rw [decode_list_nat] at hw
  obtain ⟨bs, hb, rfl⟩ := Option.map_eq_some_iff.mp hw
  rw [blocks_decode_sound hb, frameMarks_frames, List.length_replicate, List.length_map]

private theorem total_eq {field : Bits → Bits} {f : ℕ × ℕ → ℕ}
    (hf : ∀ b a, bitDecode b = some a → decodeNat (field b) = f a)
    {xs w : Bits} {items : List (ℕ × ℕ)} {m : List ℕ} (hi : bitDecode xs = some items)
    (hw : bitDecode w = some m) (hl : m.length = items.length) :
    decodeNat (total field xs w) =
      ∑ j ∈ Finset.range items.length, m.getD j 0 * f (items.getD j (0, 0)) := by
  rw [total, decode_encodeNat, marks_length hw, hl, ← List.sum_toFinset _ List.nodup_range,
    List.toFinset_range]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hi' := Finset.mem_range.mp hj
  have hm' : j < m.length := by rwa [hl]
  have h₁ := frameAt_decode (j := encodeNat j) hi (by rwa [decode_encodeNat])
  have h₂ := frameAt_decode (j := encodeNat j) hw (by rwa [decode_encodeNat])
  simp only [decode_encodeNat] at h₁ h₂
  rw [contribution, hf _ _ h₁, List.getD_eq_getElem _ _ hi', List.getD_eq_getElem _ _ hm',
    Option.some.inj h₂]

/-! ### Checking the binary multiplicity vector -/

private def verify (p : Bits × Bits) : Bool :=
  let xs := firstFrame p.1
  let limits := afterFrame p.1
  (bitDecode (α := UnboundedKnapsackInstance) p.1).isSome &&
    (bitDecode (α := List ℕ) p.2).isSome &&
    frameCountEq (encodeNat (frameMarks p.2).length) xs &&
    !decide (decodeNat (firstFrame limits) < decodeNat (total firstFrame xs p.2)) &&
    !decide (decodeNat (total afterFrame xs p.2) < decodeNat (afterFrame limits))

private theorem polyVerify : IsPolyTime verify := by
  have hbin : IsPolyTime fun u : Bits => encodeNat u.length := by
    convert CardinalitySubsetSum.polyFramedLength.comp polyFirstFrame using 2 with u
    simpa only [List.append_nil, Function.comp_apply] using
      (firstFrame_delimit (encodeNat u.length) []).symm
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have hi := hx.comp polyFirstFrame
  have ht := hx.comp polyAfterFrame
  have hp := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have hvalid := combine Bool.and ((polyDecodable_prod (polyDecodable_list hp) hp) _ hx)
    ((polyDecodable_list polyDecodable_nat) _ hw)
  have hm : IsPolyTime frameMarks := polyScan _ _ _
  have hlen := polyFrameCountEq ((hw.comp hm).comp hbin) hi
  have hwt := polyNotB (polyNatLt (ht.comp polyFirstFrame) (polyTotal hbin polyFirstFrame hi hw))
  have hval := polyNotB (polyNatLt (polyTotal hbin polyAfterFrame hi hw) (ht.comp polyAfterFrame))
  refine polyFromRaw (combine Bool.and (combine Bool.and (combine Bool.and hvalid hlen) hwt) hval)
    fun ⟨x, w⟩ => ?_
  rw [show bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w from rfl]
  simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
    verify]

private theorem verify_iff {x w : Bits} {i : UnboundedKnapsackInstance} {m : List ℕ}
    (hx : bitDecode x = some i) (hw : bitDecode w = some m) :
    verify (x, w) = true ↔ fits i m := by
  obtain ⟨hi, ht⟩ := decode_pair_fields hx
  obtain ⟨hc, hk⟩ := decode_pair_fields ht
  simp only [verify, hx, hw, Option.isSome_some, frameCountEq_decode hi, marks_length hw,
    decode_encodeNat, Bool.and_eq_true, true_and, decide_eq_true_eq, fits, and_assoc,
    Option.some.inj hc, Option.some.inj hk]
  rw [eq_comm (a := i.1.length)]
  refine and_congr_right fun hl => ?_
  rw [total_eq (f := Prod.fst) (fun _ _ h => Option.some.inj (decode_pair_fields h).1) hi hw hl,
    total_eq (f := Prod.snd) (fun _ _ h => Option.some.inj (decode_pair_fields h).2) hi hw hl]
  simp

/-- **UNBOUNDED KNAPSACK belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem unboundedKnapsack_mem_NP :
    unboundedKnapsackDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.X * (Polynomial.C 2 * (Polynomial.X + 1) + 1), verify, polyVerify, ?_⟩
  intro x
  cases hx : bitDecode (α := UnboundedKnapsackInstance) x with
  | none => simp [unboundedKnapsackDec, hx, verify]
  | some i =>
    simp only [unboundedKnapsackDec, hx, decide_eq_true_eq]
    constructor
    · intro hf
      obtain ⟨m, hm, hb⟩ := short_certificate hx hf
      exact ⟨bitEncode m, by simpa using hb, (verify_iff hx (bitDecode_bitEncode m)).mpr hm⟩
    · rintro ⟨w, -, ha⟩
      cases hw : bitDecode (α := List ℕ) w with
      | none => simp [verify, hw] at ha
      | some m => exact ⟨m, (verify_iff hx hw).mp ha⟩

end MetaMathlibExt.Complexity.NPComplete.UnboundedKnapsack
