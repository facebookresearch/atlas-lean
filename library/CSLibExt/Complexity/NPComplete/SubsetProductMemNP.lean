/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SubsetProductDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.SubsetSumVerify
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# SUBSET PRODUCT belongs to NP

Use the choice mask from the SUBSET-SUM verifier. A loop reads one framed number and one mask
bit per step, multiplying the accumulator by the number only when selected. The consumed frame
pays for the growth of the binary product, even for noncanonical number payloads.
-/

namespace MetaMathlibExt.Complexity.NPComplete.SubsetProduct

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyConst polyFromRaw)
open Cslib.Complexity.FramedCNF
open Cslib.Complexity.Karp.SSVerify (pick pick_sublist exists_pick)
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan

-- A state holds the remaining list of frames, the unused mask and the running product.
private def state (xs w : Bits) (a : ℕ) : Bits :=
  delimit xs ++ (delimit w ++ encodeNat a)

private def step (s : Bits) : Bits :=
  let xs := firstFrame s
  let w := firstFrame (afterFrame s)
  let acc := afterFrame (afterFrame s)
  if xs.isEmpty then s else
    delimit (afterFrame xs) ++ (delimit w.tail ++
      if w.headD false then encodeNat (decodeNat acc * decodeNat (firstFrame xs)) else acc)

private theorem polyStep : IsPolyTime step := by
  have hw := polyAfterFrame.comp polyFirstFrame
  have ha := polyAfterFrame.comp polyAfterFrame
  have hid : IsPolyTime (id : Bits → Bits) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  exact polyIte (polyFirstFrame.comp polyIsEmpty) hid
    (polyPack (polyFirstFrame.comp polyAfterFrame) (polyPack (hw.comp polyTail)
      (polyIte (polyHead hw) (polyEncodeMul ha (polyFirstFrame.comp polyFirstFrame)) ha)))

-- The iteration theorem needs a uniform bound, not just a bound on reachable states.
private theorem step_bound (s : Bits) :
    (bitEncode (step s)).length ≤ (bitEncode s).length + 12 := by
  have hmul (x y : Bits) : (encodeNat (decodeNat x * decodeNat y)).length ≤
      x.length + 1 + (y.length + 1) := by
    have h (b : Bits) : (decodeNat b).size ≤ b.length + 1 := by
      simpa only [normalizeNat_eq_encode_decode, BinaryNatEncoding.length_encodeNat] using
        length_normalizeNat_le b
    rw [BinaryNatEncoding.length_encodeNat, Nat.size_le, pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt (Nat.size_le.mp (h x)) (Nat.size_le.mp (h y))
  have := hmul (afterFrame (afterFrame s)) (firstFrame (firstFrame s))
  have := length_frames s
  have := length_frames (firstFrame s)
  have := length_frames (afterFrame s)
  rw [length_bitEncode_bits, length_bitEncode_bits]
  simp only [step]
  split
  · omega
  split <;> simp only [List.length_append, length_delimit, List.length_tail] <;> omega

private theorem run (bs : List Bits) (w : Bits) (a k : ℕ) (hk : bs.length ≤ k) :
    afterFrame (afterFrame (step^[k] (state (bs.map delimit).flatten w a))) =
      encodeNat (a * (pick (bs.map decodeNat) w).prod) := by
  induction bs generalizing w a k with
  | nil =>
    rw [Function.iterate_fixed (f := step) (by simp [state, step])]
    simp [state, pick]
  | cons b bs ih =>
    cases k with
    | zero => simp at hk
    | succ k =>
      have hne : (delimit b ++ (bs.map delimit).flatten).isEmpty = false := by
        cases b <;> rfl
      have he : step (state (delimit b ++ (bs.map delimit).flatten) w a) =
          state (bs.map delimit).flatten w.tail (if w.headD false then a * decodeNat b else a) := by
        simp only [step, state, firstFrame_delimit, afterFrame_delimit, hne, Bool.false_eq_true,
          ↓reduceIte, decode_encodeNat]
        split <;> rfl
      rw [Function.iterate_succ_apply, List.map_cons, List.flatten_cons, he,
        ih _ _ k (by simpa using hk), List.map_cons, pick]
      split <;> simp [mul_assoc]

private def maskedProduct (xs w : Bits) : Bits :=
  let s := state xs w 1
  afterFrame (afterFrame (step^[(bitEncode s).length + 1] s))

private theorem maskedProduct_eq {xs : Bits} {as : List ℕ} (h : bitDecode xs = some as) (w : Bits) :
    decodeNat (maskedProduct xs w) = (pick as w).prod := by
  rw [decode_list_nat] at h
  obtain ⟨bs, hb, rfl⟩ := Option.map_eq_some_iff.mp h
  have hk : bs.length ≤ (bitEncode (state xs w 1)).length + 1 := by
    have := blocks_length_le hb
    rw [length_bitEncode_bits]
    simp only [state, List.length_append, length_delimit]
    omega
  rw [blocks_decode_sound hb] at hk ⊢
  simp only [maskedProduct, run bs w 1 _ hk, decode_encodeNat, one_mul]

private def verify (r : Bits × Bits) : Bool :=
  match bitDecode (α := SubsetProductInstance) r.1 with
  | none => false
  | some (as, t) => as.all (fun a => decide (0 < a)) && decide ((pick as r.2).prod = t)

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have has := hx.comp polyFirstFrame
  have hd : PolyDecodable SubsetProductInstance :=
    polyDecodable_prod (polyDecodable_list polyDecodable_nat) polyDecodable_nat
  have hp := polyAllF (P := fun _ b => decide (0 < decodeNat b))
    (polyNatLt (polyConst []) polyAfterFrame) (polyConst []) has
  have hs := polyPack has (polyPack hw (polyConst (encodeNat 1)))
  have hm := ((hs.comp (polyStep.iterate 12 step_bound)).comp polyAfterFrame).comp polyAfterFrame
  have h := IsPolyTime.combine Bool.and (hd _ hx)
    (IsPolyTime.combine Bool.and hp (polyNatEq hm (hx.comp polyAfterFrame)))
  refine polyFromRaw h fun ⟨x, w⟩ => ?_
  rw [show bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w from rfl]
  simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode]
  cases hi : bitDecode (α := SubsetProductInstance) x with
  | none => simp [verify, hi]
  | some i =>
    obtain ⟨as, t⟩ := i
    obtain ⟨ha, ht⟩ := decode_pair_fields hi
    rw [allF_decode (Q := fun n => decide (0 < n)) ha fun b n hn => by
      rw [show decodeNat b = n from Option.some.inj hn]]
    simp only [verify, hi, Option.isSome_some, Bool.true_and]
    rw [show decodeNat (afterFrame x) = t from Option.some.inj ht]
    exact congrArg (fun n => as.all (fun a => decide (0 < a)) && decide (n = t))
      (maskedProduct_eq ha w)

/-- **SUBSET PRODUCT belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem subsetProduct_mem_NP :
    subsetProductDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.X, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := SubsetProductInstance) x with
  | none => simp [subsetProductDec, verify, hx]
  | some i =>
    obtain ⟨as, t⟩ := i
    simp only [subsetProductDec, hx, decide_eq_true_eq]
    simp only [verify, hx, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
      Polynomial.eval_X, WellFormed, SubsetProductFeasible]
    constructor
    · rintro ⟨hpos, l, hl, hprod⟩
      obtain ⟨w, hw, rfl⟩ := exists_pick hl
      exact ⟨w, hw.le.trans (decoded_fst_list_length_le hx), hpos, hprod⟩
    · rintro ⟨w, -, hpos, hprod⟩
      exact ⟨hpos, pick as w, pick_sublist as w, hprod⟩

end MetaMathlibExt.Complexity.NPComplete.SubsetProduct
