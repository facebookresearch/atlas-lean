/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MaximumNashSocialWelfareDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import Mathlib.Algebra.BigOperators.Fin
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# MAXIMUM NASH SOCIAL WELFARE belongs to NP

The certificate lists the owner of each good. The verifier scans the matrix one agent at a
time, multiplying the running product by the sum of the entries assigned to that agent.
Each sum fits in the raw row it consumes, so even on malformed strings the outer loop needs
only a constant number of extra bits per step. Neither loop counts up to a binary input value.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MaximumNashSocialWelfare

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyConst polyFromRaw polyDecode
  polyEncode)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open Cslib.Complexity.FramedCNF

/-! ### Registers shared by the two scans -/

-- The outer scan keeps the remaining rows, the entire owner list, the current agent and
-- the product so far. The inner scan instead consumes a row and the owner list in lockstep,
-- keeping the agent fixed and accumulating a sum. Only the last register is unframed.
private def regs (xs w a z : Bits) : Bits := delimit xs ++ (delimit w ++ (delimit a ++ z))

private def owners (s : Bits) := firstFrame (afterFrame s)
private def agent (s : Bits) := firstFrame (afterFrame (afterFrame s))
private def acc (s : Bits) := afterFrame (afterFrame (afterFrame s))

private theorem space (s : Bits) :
    2 * (firstFrame s).length + 2 * (owners s).length + 2 * (agent s).length +
      (acc s).length ≤ s.length := by
  have := length_frames s
  have := length_frames (afterFrame s)
  have := length_frames (afterFrame (afterFrame s))
  unfold owners agent acc
  omega

private def scanResult (step : Bits → Bits) (s : Bits) : Bits :=
  acc (step^[(bitEncode s).length + 1] s)

private theorem polyScanResult {step : Bits → Bits} (h : IsPolyTime step)
    (bound : ∀ s, (step s).length ≤ s.length + 10) : IsPolyTime (scanResult step) := by
  have hi := h.iterate 30 fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := bound s
    omega
  exact ((hi.comp polyAfterFrame).comp polyAfterFrame).comp polyAfterFrame

private theorem rawSize (x : Bits) : (decodeNat x).size ≤ x.length + 1 := by
  simpa only [normalizeNat_eq_encode_decode, BinaryNatEncoding.length_encodeNat] using
    length_normalizeNat_le x

private theorem addSize (x y : ℕ) : (x + y).size ≤ x.size + y.size := by
  rw [Nat.size_le, pow_add]
  have h := Nat.mul_le_mul (Nat.lt_size_self x) (Nat.lt_size_self y)
  simp only [Nat.succ_eq_add_one, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one] at h
  omega

/-! ### Sum the values of the goods assigned to one agent -/

private def share (xs w a : Bits) : Bits :=
  if decide (decodeNat (firstFrame w) = decodeNat a) then firstFrame xs else []

private theorem shareSize (xs w a : Bits) :
    (decodeNat (share xs w a)).size + (afterFrame xs).length ≤ xs.length := by
  have h := length_frames xs
  have hz : decodeNat [] = 0 := (decodeNat_eq_zero_iff _).mpr rfl
  unfold share
  split
  · by_cases he : firstFrame xs = []
    · rw [he, hz, Nat.size_zero]; omega
    have hp := List.length_pos_iff.mpr he
    have := rawSize (firstFrame xs)
    omega
  · rw [hz, Nat.size_zero]; omega

private def sumStep (s : Bits) : Bits :=
  regs (afterFrame (firstFrame s)) (afterFrame (owners s)) (agent s)
    (encodeNat (decodeNat (acc s) + decodeNat (share (firstFrame s) (owners s) (agent s))))

private theorem polySum : IsPolyTime (scanResult sumStep) := by
  have hw := polyAfterFrame.comp polyFirstFrame
  have ha := (polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame
  have hz := (polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame
  have hd := polyIte (polyNatEq (hw.comp polyFirstFrame) ha)
    (polyFirstFrame.comp polyFirstFrame) (polyConst [])
  refine polyScanResult (polyPack (polyFirstFrame.comp polyAfterFrame)
    (polyPack (hw.comp polyAfterFrame) (polyPack ha (polyEncodeAdd hz hd)))) ?_
  intro s
  have := space s
  have := length_afterFrame_le (owners s)
  have := shareSize (firstFrame s) (owners s) (agent s)
  have := rawSize (acc s)
  have := addSize (decodeNat (acc s)) (decodeNat (share (firstFrame s) (owners s) (agent s)))
  simp only [sumStep, regs, List.length_append, length_delimit, BinaryNatEncoding.length_encodeNat]
  omega

private def rowSum (xs w a : Bits) : Bits := scanResult sumStep (regs xs w a (encodeNat 0))

-- This estimate does not require the row or certificate to decode.
private theorem rowSpace (xs w a : Bits) : (decodeNat (rowSum xs w a)).size ≤ xs.length := by
  suffices ∀ k xs w z, (decodeNat (acc (sumStep^[k] (regs xs w a (encodeNat z))))).size ≤
      z.size + xs.length by
    exact (this _ xs w 0).trans (by simp)
  intro k
  induction k with
  | zero => intro xs w z; simp [regs, acc]
  | succ k ih =>
    intro xs w z
    let y := decodeNat (share xs w a)
    have he : sumStep (regs xs w a (encodeNat z)) =
        regs (afterFrame xs) (afterFrame w) a (encodeNat (z + y)) := by
      simp [sumStep, regs, owners, agent, acc, y]
    rw [Function.iterate_succ_apply, he]
    refine (ih _ _ _).trans ?_
    have := addSize z y
    have : y.size + (afterFrame xs).length ≤ xs.length := shareSize xs w a
    omega

/-! ### Multiply the agents' utilities -/

private def prodStep (s : Bits) : Bits :=
  if (firstFrame s).isEmpty then s else
    regs (afterFrame (firstFrame s)) (owners s) (encodeNat (decodeNat (agent s) + 1))
      (encodeNat (decodeNat (acc s) *
        decodeNat (rowSum (firstFrame (firstFrame s)) (owners s) (agent s))))

private theorem polyProduct : IsPolyTime (scanResult prodStep) := by
  have hw := polyAfterFrame.comp polyFirstFrame
  have ha := (polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame
  have hz := (polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame
  have hr := (polyPack (polyFirstFrame.comp polyFirstFrame)
    (polyPack hw (polyPack ha (polyConst (encodeNat 0))))).comp polySum
  have hn : IsPolyTime fun s => encodeNat (decodeNat (agent s) + 1) := by
    simpa only [agent, Function.comp_def, decode_encodeNat] using
      polyEncodeAdd ha (polyConst (encodeNat 1))
  have hi : IsPolyTime (id : Bits → Bits) := polyDecode polyEncode
  refine polyScanResult (polyIte (polyFirstFrame.comp polyIsEmpty) hi
    (polyPack (polyFirstFrame.comp polyAfterFrame) (polyPack hw
      (polyPack hn (polyEncodeMul hz hr))))) ?_
  intro s
  let y := decodeNat (rowSum (firstFrame (firstFrame s)) (owners s) (agent s))
  have hm : (decodeNat (acc s) * y).size ≤ (decodeNat (acc s)).size + y.size := by
    rw [Nat.size_le, pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_size_self _) (Nat.lt_size_self _)
  have hy : y.size ≤ (firstFrame (firstFrame s)).length := rowSpace _ _ _
  have := space s
  have := length_frames (firstFrame s)
  have := rawSize (acc s)
  have := rawSize (agent s)
  have hn' := addSize (decodeNat (agent s)) 1
  rw [Nat.size_one] at hn'
  unfold prodStep
  split
  · omega
  · simp only [regs, List.length_append, length_delimit, BinaryNatEncoding.length_encodeNat]
    dsimp only [y] at hm hy
    omega

/-! ### Correctness on arbitrary successful decodings -/

-- Expose the payload without assuming it was the canonical encoding of the head.
private theorem view {α : Type} [BitstringEncoding α] {x : Bits} {xs : List α}
    (h : bitDecode x = some xs) :
    match xs with
    | [] => x = []
    | v :: vs => ∃ p r, x = delimit p ++ r ∧ bitDecode p = some v ∧ bitDecode r = some vs := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some xs at h
  obtain ⟨bs, hb, hd⟩ := Option.bind_eq_some_iff.mp h
  cases List.mapM_eq_some_iff_forall₂.mp hd with
  | nil => exact blocks_decode_sound hb
  | @cons p v ps vs hp ht =>
    refine ⟨p, (ps.map delimit).flatten, blocks_decode_sound hb, hp, ?_⟩
    change (undelimitBlocks _).bind (List.mapM bitDecode) = some vs
    rw [undelimitBlocks_flatten_delimit]
    exact List.mapM_eq_some_iff_forall₂.mpr ht

private theorem sum_run {m : ℕ} {xs w : Bits} {v f : Fin m → ℕ}
    (hv : bitDecode xs = some (List.ofFn v)) (hf : bitDecode w = some (List.ofFn f))
    (a z k : ℕ) (hk : m ≤ k) :
    decodeNat (acc (sumStep^[k] (regs xs w (encodeNat a) (encodeNat z)))) =
      z + ∑ r, if f r = a then v r else 0 := by
  induction m generalizing xs w z k with
  | zero =>
    rw [List.ofFn_zero] at hv hf
    have hx : xs = [] := view hv
    have hw : w = [] := view hf
    subst xs w
    rw [Function.iterate_fixed (f := sumStep) (by
      simp [sumStep, regs, owners, agent, acc, share, (decodeNat_eq_zero_iff []).mpr rfl])]
    simp [acc, regs]
  | succ m ih =>
    rw [List.ofFn_succ] at hv hf
    obtain ⟨p, t, rfl, hp, ht⟩ := view hv
    obtain ⟨q, u, rfl, hq, hu⟩ := view hf
    have hp' : decodeNat p = v 0 := Option.some.inj hp
    have hq' : decodeNat q = f 0 := Option.some.inj hq
    have he : sumStep (regs (delimit p ++ t) (delimit q ++ u) (encodeNat a) (encodeNat z)) =
        regs t u (encodeNat a) (encodeNat (z + if f 0 = a then v 0 else 0)) := by
      simp only [sumStep, regs, owners, agent, acc, share, firstFrame_delimit, afterFrame_delimit,
        decode_encodeNat, hq', decide_eq_true_eq]
      split <;> simp [hp', (decodeNat_eq_zero_iff []).mpr rfl]
    obtain _ | k := k
    · omega
    rw [Function.iterate_succ_apply, he, ih ht hu _ k (by omega), Fin.sum_univ_succ, add_assoc]

private theorem rowSum_eq {m : ℕ} {xs w : Bits} {v f : Fin m → ℕ}
    (hv : bitDecode xs = some (List.ofFn v)) (hf : bitDecode w = some (List.ofFn f)) (a : ℕ) :
    decodeNat (rowSum xs w (encodeNat a)) = ∑ r, if f r = a then v r else 0 := by
  unfold rowSum scanResult
  rw [sum_run hv hf, zero_add]
  have h := decoded_list_length_le hv
  rw [List.length_ofFn] at h
  simp only [length_bitEncode_bits, regs, List.length_append, length_delimit]
  omega

private theorem prod_run {m n : ℕ} {xs w : Bits} {v : Fin n → Fin m → ℕ} {f : Fin m → ℕ}
    (hv : bitDecode xs = some (List.ofFn fun i => List.ofFn (v i)))
    (hf : bitDecode w = some (List.ofFn f)) (a z k : ℕ) (hk : n ≤ k) :
    decodeNat (acc (prodStep^[k] (regs xs w (encodeNat a) (encodeNat z)))) =
      z * ∏ i : Fin n, ∑ r, if f r = a + i.val then v i r else 0 := by
  induction n generalizing xs a z k with
  | zero =>
    rw [List.ofFn_zero] at hv
    have hx : xs = [] := view hv
    subst xs
    rw [Function.iterate_fixed (f := prodStep) (by simp [prodStep, regs])]
    simp [acc, regs]
  | succ n ih =>
    rw [List.ofFn_succ] at hv
    obtain ⟨p, t, rfl, hp, ht⟩ := view hv
    have hne : (delimit p ++ t).isEmpty = false := by cases p <;> rfl
    have he : prodStep (regs (delimit p ++ t) w (encodeNat a) (encodeNat z)) =
        regs t w (encodeNat (a + 1)) (encodeNat (z * ∑ r, if f r = a then v 0 r else 0)) := by
      simp only [prodStep, regs, owners, agent, acc, firstFrame_delimit, afterFrame_delimit,
        hne, Bool.false_eq_true, ↓reduceIte, decode_encodeNat, rowSum_eq hp hf]
    obtain _ | k := k
    · omega
    rw [Function.iterate_succ_apply, he, ih (v := fun i => v i.succ) ht _ _ k (by omega),
      Fin.prod_univ_succ, mul_assoc]
    simp [add_assoc, add_comm 1]

private def welfare (xs w : Bits) : Bits :=
  scanResult prodStep (regs xs w (encodeNat 0) (encodeNat 1))

private theorem list_of_values {m : ℕ} (l : List ℕ) (h : l.length = m) :
    (List.ofFn fun r : Fin m => l.getD r.val 0) = l := by
  subst m
  apply List.ext_getElem
  · simp
  intro i _ _
  simp [List.getD]

private theorem welfare_eq {i : MaximumNashSocialWelfareInstance} {xs w : Bits}
    (h : WellFormed i) (hx : bitDecode xs = some i.2.1) (f : Fin i.1 → Fin i.2.1.length)
    (hw : bitDecode w = some (List.ofFn fun r => (f r).val)) :
    decodeNat (welfare xs w) = ∏ a, utility i f a := by
  let v := fun (a : Fin i.2.1.length) (r : Fin i.1) => i.2.1[a].getD r.val 0
  have hv : bitDecode xs = some (List.ofFn fun a => List.ofFn (v a)) := by
    have he (a : Fin i.2.1.length) : List.ofFn (v a) = i.2.1.get a :=
      list_of_values _ (h.2 _ (List.get_mem _ _))
    simp only [he, List.ofFn_get, hx]
  unfold welfare scanResult
  rw [prod_run hv hw, one_mul]
  · apply Finset.prod_congr rfl
    intro a _
    simp only [utility, Finset.sum_filter, Nat.zero_add, Fin.ext_iff, v]
  · have := decoded_list_length_le hx
    simp only [length_bitEncode_bits, regs, List.length_append, length_delimit]
    omega

/-! ### Verifier and certificate bound -/

private def verify (q : Bits × Bits) : Bool :=
  let m := firstFrame q.1
  let xs := firstFrame (afterFrame q.1)
  let target := afterFrame (afterFrame q.1)
  (bitDecode (α := MaximumNashSocialWelfareInstance) q.1).isSome &&
    (bitDecode (α := List ℕ) q.2).isSome &&
    (frameLt [] xs && allF frameCountEq m xs) &&
    (frameCountEq m q.2 && allF (fun rows j => frameLt j rows) xs q.2) &&
    !decide (decodeNat (welfare xs q.2) < decodeNat target)

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks [] (fun b => [b]) (fun _ => [])
  have hi := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have hm := hi.comp polyFirstFrame
  have hx := (hi.comp polyAfterFrame).comp polyFirstFrame
  have ht := (hi.comp polyAfterFrame).comp polyAfterFrame
  have hl := polyDecodable_list polyDecodable_nat
  have hd := polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod (polyDecodable_list hl) polyDecodable_nat)
  have hrows := polyAllF (P := frameCountEq) (polyFrameCountEq polyFirstFrame polyAfterFrame) hm hx
  have howners := polyAllF (P := fun rows j => frameLt j rows)
    (polyFrameLt polyAfterFrame polyFirstFrame) hx hw
  have hp := (polyPack hx (polyPack hw (polyPack (polyConst (encodeNat 0))
    (polyConst (encodeNat 1))))).comp polyProduct
  have h := combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (hd _ hi) (hl _ hw)) (combine Bool.and (polyFrameLt (polyConst []) hx) hrows))
    (combine Bool.and (polyFrameCountEq hm hw) howners)) (polyNotB (polyNatLt hp ht))
  refine polyFromRaw h fun ⟨x, w⟩ => ?_
  rw [show bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w from rfl]
  simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode]
  rfl

private theorem verify_iff {x w : Bits} {i : MaximumNashSocialWelfareInstance} {b : List ℕ}
    (hi : bitDecode x = some i) (hb : bitDecode w = some b) :
    verify (x, w) = true ↔ WellFormed i ∧ (b.length = i.1 ∧ ∀ j ∈ b, j < i.2.1.length) ∧
      i.2.2 ≤ decodeNat (welfare (firstFrame (afterFrame x)) w) := by
  obtain ⟨hm, ht⟩ := decode_pair_fields hi
  obtain ⟨hx, hz⟩ := decode_pair_fields ht
  have hm' : decodeNat (firstFrame x) = i.1 := Option.some.inj hm
  have hz' : decodeNat (afterFrame (afterFrame x)) = i.2.2 := Option.some.inj hz
  have hr := allF_decode (P := frameCountEq) (c := firstFrame x)
    (Q := fun row => decide (row.length = i.1)) hx fun _ _ h => by
      rw [frameCountEq_decode h, hm']
  have ho := allF_decode (P := fun rows j => frameLt j rows) (c := firstFrame (afterFrame x))
    (Q := fun j => decide (j < i.2.1.length)) hb fun p j h => by
      rw [frameLt_decode hx, show decodeNat p = j from Option.some.inj h]
  simp [verify, hi, hb, hr, ho, frameLt_decode hx, frameCountEq_decode hb, hm', hz',
    (decodeNat_eq_zero_iff []).mpr rfl, WellFormed, and_assoc]

private theorem goods_bound {x : Bits} {i : MaximumNashSocialWelfareInstance}
    (hi : bitDecode x = some i) (h : WellFormed i) : i.1 ≤ x.length := by
  have hx := (decode_pair_fields (decode_pair_fields hi).2).1
  have := length_frames x
  have := length_frames (afterFrame x)
  obtain ⟨hne, he⟩ := h
  cases hr : i.2.1 with
  | nil => simp [hr] at hne
  | cons row rs =>
    rw [hr] at hx he
    obtain ⟨p, t, hp, hd, -⟩ := view hx
    have hl := decoded_list_length_le hd
    rw [he row (by simp)] at hl
    have hs := congrArg List.length hp
    rw [List.length_append, length_delimit] at hs
    omega

private theorem allocation_of_list {m n : ℕ} {b : List ℕ} (hl : b.length = m)
    (hb : ∀ j ∈ b, j < n) : ∃ f : Fin m → Fin n, b = List.ofFn fun r => (f r).val := by
  subst m
  exact ⟨fun r => ⟨b.get r, hb _ (List.get_mem b r)⟩, (List.ofFn_get b).symm⟩

/-- **MAXIMUM NASH SOCIAL WELFARE with additive valuations belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem maximumNashSocialWelfare_mem_NP :
    maximumNashSocialWelfareDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.X * (2 * Polynomial.X + 1), verify, polyVerify, fun x => ?_⟩
  cases hi : bitDecode (α := MaximumNashSocialWelfareInstance) x with
  | none => simp [maximumNashSocialWelfareDec, hi, verify]
  | some i =>
    simp only [maximumNashSocialWelfareDec, hi, decide_eq_true_eq]
    have hx := (decode_pair_fields (decode_pair_fields hi).2).1
    constructor
    · rintro ⟨h, f, hf⟩
      let b := List.ofFn fun r => (f r).val
      have hl : b.length = i.1 := List.length_ofFn
      have hb : ∀ j ∈ b, j < i.2.1.length := by
        intro j hj
        obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hj
        exact (f r).isLt
      have hw := bitDecode_bitEncode b
      refine ⟨bitEncode b, ?_, (verify_iff hi hw).mpr ⟨h, ⟨hl, hb⟩, ?_⟩⟩
      · have hn : i.2.1.length ≤ x.length := decoded_middle_list_length_le hi
        simpa using bounded_nat_list_encode_length_le b x.length (hl.le.trans (goods_bound hi h))
          (fun j hj => (hb j hj).trans_le hn)
      · rwa [welfare_eq h hx f hw]
    · rintro ⟨w, -, hw⟩
      cases hb : bitDecode (α := List ℕ) w with
      | none => simp [verify, hb] at hw
      | some b =>
        obtain ⟨h, ⟨hl, hj⟩, hp⟩ := (verify_iff hi hb).mp hw
        obtain ⟨f, rfl⟩ := allocation_of_list hl hj
        rw [welfare_eq h hx f hb] at hp
        exact ⟨h, f, hp⟩

end MetaMathlibExt.Complexity.NPComplete.MaximumNashSocialWelfare
