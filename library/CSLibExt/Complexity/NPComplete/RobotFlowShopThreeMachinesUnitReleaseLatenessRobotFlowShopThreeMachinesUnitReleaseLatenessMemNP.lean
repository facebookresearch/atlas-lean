/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.RobotFlowShopThreeMachinesUnitReleaseLatenessDefs

import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.PairProjection
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Iteration
import MathlibExt.Computability.TuringMachine.Recursive.OfTM2

/-!
# Robot flow shop with release dates and maximum lateness belongs to NP

This module proves `robotFlowShopThreeMachinesUnitReleaseLateness_mem_NP`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.RobotFlowShopThreeMachinesUnitReleaseLateness

section Helpers

open BitstringEncoding ComplexityTheory Computability
open RobotFlowShopThreeMachinesWeightedTardiness (IsRobotSchedule)
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.FramedCNF (normalizeNat normalizeNat_eq_encode_decode length_normalizeNat_le)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open MetaMathlibExt.TM2Recursive (bitsVal bitsVal_encodeNat)

private abbrev Bits := List Bool

private theorem polyId : IsPolyTime (id : Bits → Bits) :=
  isPolyTime_dup.comp Cslib.Complexity.isPolyTime_fst

private def skipFrames : ℕ → Bits → Bits
  | 0, s => s
  | n + 1, s => skipFrames n (afterFrame s)

private theorem polySkipFrames (n : ℕ) : IsPolyTime (skipFrames n) := by
  induction n with
  | zero => exact polyId
  | succ n ih => exact polyAfterFrame.comp ih

private def getFrame (n : ℕ) (s : Bits) : Bits := firstFrame (skipFrames n s)

private theorem polyGetFrame (n : ℕ) : IsPolyTime (getFrame n) :=
  (polySkipFrames n).comp polyFirstFrame

private def packFrames : List Bits → Bits
  | [] => []
  | x :: xs => delimit x ++ packFrames xs

private theorem polyPackFrames (fs : List (Bits → Bits)) (hf : ∀ f ∈ fs, IsPolyTime f) :
    IsPolyTime fun s => packFrames (fs.map (fun f => f s)) := by
  induction fs with
  | nil => exact polyConst []
  | cons f fs ih =>
    exact polyPack (hf f (by simp)) (ih (fun g hg => hf g (by simp [hg])))

private theorem polyTable (fs : List (Bits → Bool)) (hf : ∀ f ∈ fs, IsPolyTime f)
    (table : Bits → Bits) : IsPolyTime fun s => table (fs.map (fun f => f s)) := by
  induction fs generalizing table with
  | nil => exact polyConst (table [])
  | cons f fs ih =>
    have ht := ih (fun g hg => hf g (by simp [hg]))
    have h := polyIte (hf f (by simp)) (ht (fun bs => table (true :: bs)))
      (ht (fun bs => table (false :: bs)))
    convert h using 2 with s
    cases hfs : f s <;> simp [hfs]

private theorem bitsVal_split (s : Bits) :
    bitsVal s = (s.headD false).toNat + 2 * bitsVal s.tail := by
  cases s with
  | nil => rfl
  | cons b s =>
    cases b with
    | false => simp [bitsVal]
    | true => simp [bitsVal, Nat.add_comm]

private theorem bitsVal_normalize (s : Bits) : bitsVal (normalizeNat s) = decodeNat s := by
  rw [normalizeNat_eq_encode_decode, bitsVal_encodeNat]

private abbrev Operands := Bits × Bits × Bits × Bits × Bits

private def arithmeticState (z : Operands) (carry : ℕ) : Bits :=
  delimit z.1 ++ (delimit z.2.1 ++ (delimit z.2.2.1 ++
    (delimit z.2.2.2.1 ++ (delimit z.2.2.2.2 ++ encodeNat carry))))

-- The state records a residual inequality with the carry offset by two.
private def carryStep (a b c d e : Bool) (carry : ℕ) : ℕ :=
  (carry + a.toNat + b.toNat + c.toNat + 3 - d.toNat - e.toNat) / 2

private def carryTable (s : Bits) : Bits :=
  encodeNat (carryStep (s[0]?.getD false) (s[1]?.getD false) (s[2]?.getD false)
    (s[3]?.getD false) (s[4]?.getD false) (bitsVal (s.drop 5)))

private def arithmeticStep (s : Bits) : Bits :=
  let a := getFrame 0 s
  let b := getFrame 1 s
  let c := getFrame 2 s
  let d := getFrame 3 s
  let e := getFrame 4 s
  let k := skipFrames 5 s
  packFrames [a.tail, b.tail, c.tail, d.tail, e.tail] ++
    carryTable [a.headD false, b.headD false, c.headD false, d.headD false, e.headD false,
      k.headD false, k.tail.headD false, k.tail.tail.headD false]

private theorem polyArithmeticStep : IsPolyTime arithmeticStep := by
  apply polyAppend
  · apply (polyPackFrames
      [fun s => (getFrame 0 s).tail, fun s => (getFrame 1 s).tail,
        fun s => (getFrame 2 s).tail, fun s => (getFrame 3 s).tail,
        fun s => (getFrame 4 s).tail])
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact (polyGetFrame 0).comp polyTail
    · exact (polyGetFrame 1).comp polyTail
    · exact (polyGetFrame 2).comp polyTail
    · exact (polyGetFrame 3).comp polyTail
    · exact (polyGetFrame 4).comp polyTail
  · apply (polyTable [fun s => (getFrame 0 s).headD false, fun s => (getFrame 1 s).headD false,
      fun s => (getFrame 2 s).headD false, fun s => (getFrame 3 s).headD false,
      fun s => (getFrame 4 s).headD false, fun s => (skipFrames 5 s).headD false,
      fun s => (skipFrames 5 s).tail.headD false, fun s => (skipFrames 5 s).tail.tail.headD false])
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact polyHead (polyGetFrame 0)
    · exact polyHead (polyGetFrame 1)
    · exact polyHead (polyGetFrame 2)
    · exact polyHead (polyGetFrame 3)
    · exact polyHead (polyGetFrame 4)
    · exact polyHead (polySkipFrames 5)
    · exact polyHead ((polySkipFrames 5).comp polyTail)
    · exact polyHead (((polySkipFrames 5).comp polyTail).comp polyTail)

private theorem carryStep_le (a b c d e : Bool) (k : ℕ) (hk : k ≤ 7) :
    carryStep a b c d e k ≤ 6 := by
  unfold carryStep
  have bounds (x : Bool) : x.toNat ≤ 1 := by cases x <;> decide
  have := bounds a
  have := bounds b
  have := bounds c
  omega

private theorem carryTable_length (a b c d e p q r : Bool) :
    (carryTable [a, b, c, d, e, p, q, r]).length ≤ 3 := by
  have hval : bitsVal [p, q, r] ≤ 7 := by
    cases p <;> cases q <;> cases r <;> decide
  change (encodeNat (carryStep a b c d e (bitsVal [p, q, r]))).length ≤ 3
  rw [BinaryNatEncoding.length_encodeNat, Nat.size_le]
  have h := carryStep_le a b c d e _ hval
  omega

private theorem arithmeticStep_length (s : Bits) : (arithmeticStep s).length ≤ s.length + 8 := by
  have h (n : ℕ) :
      2 * (getFrame n s).length + (skipFrames (n + 1) s).length ≤ (skipFrames n s).length := by
    have he (j : ℕ) (x : Bits) : skipFrames (j + 1) x = afterFrame (skipFrames j x) := by
      induction j generalizing x with
      | zero => rfl
      | succ j ih => exact ih (afterFrame x)
    rw [he]
    exact length_frames _
  have h₀ := h 0
  have h₁ := h 1
  have h₂ := h 2
  have h₃ := h 3
  have h₄ := h 4
  simp only [Nat.reduceAdd] at h₀ h₁ h₂ h₃ h₄
  change _ ≤ (skipFrames 0 s).length + 8
  unfold arithmeticStep
  simp only [packFrames, List.length_append, length_delimit, List.length_tail, List.length_nil]
  have hc := carryTable_length ((getFrame 0 s).headD false) ((getFrame 1 s).headD false)
    ((getFrame 2 s).headD false) ((getFrame 3 s).headD false) ((getFrame 4 s).headD false)
    ((skipFrames 5 s).headD false) ((skipFrames 5 s).tail.headD false)
    ((skipFrames 5 s).tail.tail.headD false)
  omega

private theorem carry_read (s : Bits) (h : s.length ≤ 3) :
    bitsVal [s.headD false, s.tail.headD false, s.tail.tail.headD false] = bitsVal s := by
  cases s with
  | nil => rfl
  | cons a s =>
    cases s with
    | nil => rfl
    | cons b s =>
      cases s with
      | nil => rfl
      | cons c s =>
        have hs : s = [] := List.eq_nil_of_length_eq_zero (by simp at h; omega)
        subst s
        rfl

private theorem arithmeticStep_state (a b c d e : Bits) (k : ℕ) (hk : k ≤ 7) :
    arithmeticStep (arithmeticState (a, b, c, d, e) k) =
      arithmeticState (a.tail, b.tail, c.tail, d.tail, e.tail)
        (carryStep (a.headD false) (b.headD false) (c.headD false) (d.headD false)
          (e.headD false) k) := by
  have hlen : (encodeNat k).length ≤ 3 := by
    rw [BinaryNatEncoding.length_encodeNat, Nat.size_le]
    omega
  simp only [arithmeticStep, arithmeticState, getFrame, skipFrames, firstFrame_delimit,
    afterFrame_delimit, packFrames, List.append_assoc, List.append_nil]
  unfold carryTable
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
    List.drop_succ_cons, List.drop_zero, carry_read _ hlen, bitsVal_encodeNat]

private def arithmeticDone (s : Bits) : Bool := decide (decodeNat (skipFrames 5 s) ≤ 2)

private theorem polyArithmeticDone : IsPolyTime arithmeticDone := by
  have h := polyNotB (polyNatLt (polyConst (encodeNat 2)) (polySkipFrames 5))
  convert h using 2 with s
  apply Bool.eq_iff_iff.mpr
  simp only [arithmeticDone, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not,
    decode_encodeNat, not_lt]

private theorem arithmetic_iterate (n : ℕ) (a b c d e : Bits) (k : ℕ) (hk : k ≤ 7)
    (ha : a.length ≤ n) (hb : b.length ≤ n) (hc : c.length ≤ n)
    (hd : d.length ≤ n) (he : e.length ≤ n) :
    arithmeticDone (arithmeticStep^[n] (arithmeticState (a, b, c, d, e) k)) =
      decide (bitsVal a + bitsVal b + bitsVal c + k ≤ bitsVal d + bitsVal e + 2) := by
  induction n generalizing a b c d e k with
  | zero =>
    have empty (s : Bits) (hs : s.length ≤ 0) : s = [] :=
      List.eq_nil_of_length_eq_zero (by omega)
    rw [empty a ha, empty b hb, empty c hc, empty d hd, empty e he]
    simp [arithmeticDone, arithmeticState, skipFrames, bitsVal, decode_encodeNat]
  | succ n ih =>
    rw [Function.iterate_succ_apply, arithmeticStep_state _ _ _ _ _ _ hk, ih]
    · apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      rw [bitsVal_split a, bitsVal_split b, bitsVal_split c, bitsVal_split d, bitsVal_split e]
      have bounds (x : Bool) : x.toNat ≤ 1 := by cases x <;> decide
      have h₁ := bounds (d.headD false)
      have h₂ := bounds (e.headD false)
      unfold carryStep
      omega
    · exact (carryStep_le _ _ _ _ _ _ hk).trans (by decide)
    all_goals simp only [List.length_tail]; omega

private def sumLe (a b c d e : Bits) : Bool :=
  decide (decodeNat a + decodeNat b + decodeNat c ≤ decodeNat d + decodeNat e)

private theorem polySumLe {a b c d e : Bits → Bits}
    (ha : IsPolyTime a) (hb : IsPolyTime b) (hc : IsPolyTime c)
    (hd : IsPolyTime d) (he : IsPolyTime e) :
    IsPolyTime fun s => sumLe (a s) (b s) (c s) (d s) (e s) := by
  have hn := Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat
  let init (s : Bits) := arithmeticState
    (normalizeNat (a s), normalizeNat (b s), normalizeNat (c s), normalizeNat (d s),
      normalizeNat (e s)) 2
  have hi : IsPolyTime init :=
    polyPack (ha.comp hn) (polyPack (hb.comp hn) (polyPack (hc.comp hn)
      (polyPack (hd.comp hn) (polyPack (he.comp hn) (polyConst (encodeNat 2))))))
  have hit := polyArithmeticStep.iterate 24 (fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := arithmeticStep_length s
    omega)
  have h := (hi.comp hit).comp polyArithmeticDone
  convert h using 2 with s
  simp only [Function.comp_apply]
  rw [arithmetic_iterate]
  · simp [sumLe, bitsVal_normalize]
  · decide
  all_goals
    rw [length_bitEncode_bits]
    simp only [init, arithmeticState, List.length_append, length_delimit]
    omega

private abbrev JobData := ℕ × ℕ × ℕ × ℕ

-- The last two entries record the ends of the robot transports.
private abbrev Times := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

private def leBits (a b : Bits) : Bool := !decide (decodeNat b < decodeNat a)

private def eqBits (a b : Bits) : Bool := decide (decodeNat a = decodeNat b)

private theorem polyLeBits {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => leBits (a s) (b s) := polyNotB (polyNatLt hb ha)

private theorem polyEqBits {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => eqBits (a s) (b s) := polyNatEq ha hb

private def disjointBits (a b c d : Bits) : Bool :=
  eqBits a b || eqBits c d || leBits b c || leBits d a

private theorem polyDisjointBits {a b c d : Bits → Bits} (ha : IsPolyTime a)
    (hb : IsPolyTime b) (hc : IsPolyTime c) (hd : IsPolyTime d) :
    IsPolyTime fun s => disjointBits (a s) (b s) (c s) (d s) := by
  have h := (polyEqBits ha hb).combine Bool.or (polyEqBits hc hd)
  exact (h.combine Bool.or (polyLeBits hb hc)).combine Bool.or (polyLeBits hd ha)

private theorem job_fields {s : Bits} {j : JobData}
    (h : bitDecode s = some j) :
    decodeNat (getFrame 0 s) = j.1 ∧
    decodeNat (getFrame 1 s) = j.2.1 ∧
    decodeNat (getFrame 2 s) = j.2.2.1 ∧
    decodeNat (skipFrames 3 s) = j.2.2.2 := by
  obtain ⟨h0, hr0⟩ := decode_pair_fields h
  obtain ⟨h1, hr1⟩ := decode_pair_fields hr0
  obtain ⟨h2, hr2⟩ := decode_pair_fields hr1
  change some (decodeNat (getFrame 0 s)) = _ at h0
  change some (decodeNat (getFrame 1 s)) = _ at h1
  change some (decodeNat (getFrame 2 s)) = _ at h2
  change some (decodeNat (skipFrames 3 s)) = _ at hr2
  exact ⟨Option.some.inj h0,
    Option.some.inj h1,
    Option.some.inj h2,
    Option.some.inj hr2⟩

private theorem times_fields {s : Bits} {j : Times}
    (h : bitDecode s = some j) :
    decodeNat (getFrame 0 s) = j.1 ∧
    decodeNat (getFrame 1 s) = j.2.1 ∧
    decodeNat (getFrame 2 s) = j.2.2.1 ∧
    decodeNat (getFrame 3 s) = j.2.2.2.1 ∧
    decodeNat (getFrame 4 s) = j.2.2.2.2.1 ∧
    decodeNat (getFrame 5 s) = j.2.2.2.2.2.1 ∧
    decodeNat (skipFrames 6 s) = j.2.2.2.2.2.2 := by
  obtain ⟨h0, hr0⟩ := decode_pair_fields h
  obtain ⟨h1, hr1⟩ := decode_pair_fields hr0
  obtain ⟨h2, hr2⟩ := decode_pair_fields hr1
  obtain ⟨h3, hr3⟩ := decode_pair_fields hr2
  obtain ⟨h4, hr4⟩ := decode_pair_fields hr3
  obtain ⟨h5, hr5⟩ := decode_pair_fields hr4
  change some (decodeNat (getFrame 0 s)) = _ at h0
  change some (decodeNat (getFrame 1 s)) = _ at h1
  change some (decodeNat (getFrame 2 s)) = _ at h2
  change some (decodeNat (getFrame 3 s)) = _ at h3
  change some (decodeNat (getFrame 4 s)) = _ at h4
  change some (decodeNat (getFrame 5 s)) = _ at h5
  change some (decodeNat (skipFrames 6 s)) = _ at hr5
  exact ⟨Option.some.inj h0,
    Option.some.inj h1,
    Option.some.inj h2,
    Option.some.inj h3,
    Option.some.inj h4,
    Option.some.inj h5,
    Option.some.inj hr5⟩

private theorem bound_fields {s : Bits} {j : ℕ × ℕ}
    (h : bitDecode s = some j) :
    decodeNat (getFrame 0 s) = j.1 ∧
    decodeNat (skipFrames 1 s) = j.2 := by
  obtain ⟨h0, hr0⟩ := decode_pair_fields h
  change some (decodeNat (getFrame 0 s)) = _ at h0
  change some (decodeNat (skipFrames 1 s)) = _ at hr0
  exact ⟨Option.some.inj h0,
    Option.some.inj hr0⟩

private def localCheck (k j w : Bits) : Bool :=
  let plus := getFrame 0 k
  let minus := skipFrames 1 k
  let t₁ := getFrame 0 j
  let t₂ := getFrame 1 j
  let r := getFrame 2 j
  let d := skipFrames 3 j
  let a := getFrame 0 w
  let b := getFrame 1 w
  let c := getFrame 2 w
  let e := getFrame 3 w
  let f := getFrame 4 w
  let u := getFrame 5 w
  let v := skipFrames 6 w
  let zero := encodeNat 0
  let one := encodeNat 1
  leBits r a &&
    sumLe a one zero b zero &&
    sumLe b t₁ zero u zero &&
    sumLe u zero zero b t₁ &&
    leBits u c &&
    sumLe c one zero e zero &&
    sumLe e t₂ zero v zero &&
    sumLe v zero zero e t₂ &&
    leBits v f &&
    sumLe f one minus d plus

private theorem polyLocalCheck : IsPolyTime fun s =>
    localCheck (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) := by
  have hk := polyFirstFrame
  have hj := polyAfterFrame.comp polyFirstFrame
  have hw := polyAfterFrame.comp polyAfterFrame
  have hplus := hk.comp (polyGetFrame 0)
  have hminus := hk.comp (polySkipFrames 1)
  have ht₁ := hj.comp (polyGetFrame 0)
  have ht₂ := hj.comp (polyGetFrame 1)
  have hr := hj.comp (polyGetFrame 2)
  have hd := hj.comp (polySkipFrames 3)
  have ha := hw.comp (polyGetFrame 0)
  have hb := hw.comp (polyGetFrame 1)
  have hc := hw.comp (polyGetFrame 2)
  have he := hw.comp (polyGetFrame 3)
  have hf := hw.comp (polyGetFrame 4)
  have hu := hw.comp (polyGetFrame 5)
  have hv := hw.comp (polySkipFrames 6)
  have hzero := polyConst (encodeNat 0)
  have hone := polyConst (encodeNat 1)
  have h := polyLeBits hr ha
  have h := h.combine Bool.and (polySumLe ha hone hzero hb hzero)
  have h := h.combine Bool.and (polySumLe hb ht₁ hzero hu hzero)
  have h := h.combine Bool.and (polySumLe hu hzero hzero hb ht₁)
  have h := h.combine Bool.and (polyLeBits hu hc)
  have h := h.combine Bool.and (polySumLe hc hone hzero he hzero)
  have h := h.combine Bool.and (polySumLe he ht₂ hzero hv hzero)
  have h := h.combine Bool.and (polySumLe hv hzero hzero he ht₂)
  have h := h.combine Bool.and (polyLeBits hv hf)
  have h := h.combine Bool.and (polySumLe hf hone hminus hd hplus)
  exact h

private def pairCheck (x y : Bits) : Bool :=
  let a := getFrame 0 x
  let b := getFrame 1 x
  let c := getFrame 2 x
  let e := getFrame 3 x
  let f := getFrame 4 x
  let u := getFrame 5 x
  let v := skipFrames 6 x
  let a' := getFrame 0 y
  let b' := getFrame 1 y
  let c' := getFrame 2 y
  let e' := getFrame 3 y
  let f' := getFrame 4 y
  let u' := getFrame 5 y
  let v' := skipFrames 6 y
  !eqBits a a' &&
    !eqBits c c' &&
    !eqBits f f' &&
    disjointBits b u b' u' &&
    disjointBits e v e' v' &&
    disjointBits b u e' v' &&
    disjointBits b' u' e v

private theorem polyPairCheck : IsPolyTime fun s =>
    pairCheck (firstFrame s) (afterFrame s) := by
  have hx := polyFirstFrame
  have hy := polyAfterFrame
  have ha := hx.comp (polyGetFrame 0)
  have hb := hx.comp (polyGetFrame 1)
  have hc := hx.comp (polyGetFrame 2)
  have he := hx.comp (polyGetFrame 3)
  have hf := hx.comp (polyGetFrame 4)
  have hu := hx.comp (polyGetFrame 5)
  have hv := hx.comp (polySkipFrames 6)
  have ha' := hy.comp (polyGetFrame 0)
  have hb' := hy.comp (polyGetFrame 1)
  have hc' := hy.comp (polyGetFrame 2)
  have he' := hy.comp (polyGetFrame 3)
  have hf' := hy.comp (polyGetFrame 4)
  have hu' := hy.comp (polyGetFrame 5)
  have hv' := hy.comp (polySkipFrames 6)
  have h := polyNotB (polyEqBits ha ha')
  have h := h.combine Bool.and (polyNotB (polyEqBits hc hc'))
  have h := h.combine Bool.and (polyNotB (polyEqBits hf hf'))
  have h := h.combine Bool.and (polyDisjointBits hb hu hb' hu')
  have h := h.combine Bool.and (polyDisjointBits he hv he' hv')
  have h := h.combine Bool.and (polyDisjointBits hb hu he' hv')
  have h := h.combine Bool.and (polyDisjointBits hb' hu' he hv)
  exact h

private def separated (a b c d : ℕ) : Prop := a = b ∨ c = d ∨ b ≤ c ∨ d ≤ a

private theorem separated_iff (a b c d : ℕ) :
    separated a (a + b) c (c + d) ↔ Disjoint (Finset.Ico a (a + b)) (Finset.Ico c (c + d)) := by
  simp only [separated, Finset.disjoint_left, Finset.mem_Ico]
  constructor
  · intro h k hk hk'
    omega
  · intro h
    by_contra hn
    apply h (a := max a c)
    · exact ⟨le_max_left _ _, by omega⟩
    · exact ⟨le_max_right _ _, by omega⟩

private def Local (k : ℕ × ℕ) (j : JobData) (w : Times) : Prop :=
  j.2.2.1 ≤ w.1 ∧ w.1 + 1 ≤ w.2.1 ∧
    w.2.2.2.2.2.1 = w.2.1 + j.1 ∧ w.2.2.2.2.2.1 ≤ w.2.2.1 ∧
    w.2.2.1 + 1 ≤ w.2.2.2.1 ∧ w.2.2.2.2.2.2 = w.2.2.2.1 + j.2.1 ∧
    w.2.2.2.2.2.2 ≤ w.2.2.2.2.1 ∧ w.2.2.2.2.1 + 1 + k.2 ≤ j.2.2.2 + k.1

private instance (k : ℕ × ℕ) (j : JobData) (w : Times) : Decidable (Local k j w) := by
  unfold Local
  infer_instance

private theorem localCheck_spec {k j w : Bits} {x : ℕ × ℕ} {y : JobData} {z : Times}
    (hk : bitDecode k = some x) (hj : bitDecode j = some y) (hw : bitDecode w = some z) :
    localCheck k j w = decide (Local x y z) := by
  obtain ⟨hk₁, hk₂⟩ := bound_fields hk
  obtain ⟨hj₁, hj₂, hj₃, hj₄⟩ := job_fields hj
  obtain ⟨ha, hb, hc, he, hf, hu, hv⟩ := times_fields hw
  apply Bool.eq_iff_iff.mpr
  simp only [localCheck, sumLe, leBits, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not, decode_encodeNat, Nat.add_zero, not_lt,
    hk₁, hk₂, hj₁, hj₂, hj₃, hj₄, ha, hb, hc, he, hf, hu, hv, Local]
  omega

private def Compatible (x y : Times) : Prop :=
  x.1 ≠ y.1 ∧ x.2.2.1 ≠ y.2.2.1 ∧ x.2.2.2.2.1 ≠ y.2.2.2.2.1 ∧
    separated x.2.1 x.2.2.2.2.2.1 y.2.1 y.2.2.2.2.2.1 ∧
    separated x.2.2.2.1 x.2.2.2.2.2.2 y.2.2.2.1 y.2.2.2.2.2.2 ∧
    separated x.2.1 x.2.2.2.2.2.1 y.2.2.2.1 y.2.2.2.2.2.2 ∧
    separated y.2.1 y.2.2.2.2.2.1 x.2.2.2.1 x.2.2.2.2.2.2

private instance (x y : Times) : Decidable (Compatible x y) := by
  unfold Compatible separated
  infer_instance

private theorem separated_symm {a b c d : ℕ} (h : separated a b c d) : separated c d a b := by
  unfold separated at *
  tauto

private theorem compatible_symm {x y : Times} (h : Compatible x y) : Compatible y x := by
  obtain ⟨ha, hc, hf, hb, he, hbe, heb⟩ := h
  exact ⟨Ne.symm ha, Ne.symm hc, Ne.symm hf, separated_symm hb, separated_symm he, heb, hbe⟩

private theorem pairCheck_spec {x y : Bits} {a b : Times}
    (hx : bitDecode x = some a) (hy : bitDecode y = some b) :
    pairCheck x y = decide (Compatible a b) := by
  obtain ⟨ha, hb, hc, he, hf, hu, hv⟩ := times_fields hx
  obtain ⟨ha', hb', hc', he', hf', hu', hv'⟩ := times_fields hy
  apply Bool.eq_iff_iff.mpr
  simp only [pairCheck, disjointBits, eqBits, leBits, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, not_lt, Compatible, separated,
    ha, hb, hc, he, hf, hu, hv, ha', hb', hc', he', hf', hu', hv', and_assoc, or_assoc]

private def pairsStep (s : Bits) : Bits :=
  let rows := s.tail
  [s.headD false && allF pairCheck (firstFrame rows) (afterFrame rows)] ++ afterFrame rows

private theorem polyPairsStep : IsPolyTime pairsStep := by
  have h := polyAllF polyPairCheck (polyTail.comp polyFirstFrame) (polyTail.comp polyAfterFrame)
  have hv := (polyHead polyId).combine Bool.and h
  exact polyAppend (hv.comp isPolyTime_singleton) (polyTail.comp polyAfterFrame)

private def pairsCheck (s : Bits) : Bool :=
  let init := true :: s
  (pairsStep^[(bitEncode init).length + 1] init).headD false

private theorem polyPairsCheck : IsPolyTime pairsCheck := by
  have h := polyPairsStep.iterate 3 (fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have ha := length_afterFrame_le s.tail
    have ht : s.tail.length ≤ s.length := by simp
    simp only [pairsStep, List.singleton_append, List.length_cons]
    omega)
  exact polyHead ((polyAppend (polyConst [true]) polyId).comp h)

private theorem packFrames_eq (bs : List Bits) :
    packFrames bs = (bs.map delimit).flatten := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [packFrames, ih]

private theorem decode_rows {bs : List Bits} {rs : List Times}
    (h : List.Forall₂ (fun b a => bitDecode b = some a) bs rs) :
    bitDecode (packFrames bs) = some rs := by
  change (undelimitBlocks (packFrames bs)).bind (List.mapM bitDecode) = some rs
  rw [packFrames_eq, undelimitBlocks_flatten_delimit]
  exact List.mapM_eq_some_iff_forall₂.mpr h

private theorem pairs_iterate {bs : List Bits} {rs : List Times}
    (h : List.Forall₂ (fun b a => bitDecode b = some a) bs rs)
    (n : ℕ) (hn : bs.length ≤ n) (v : Bool) :
    (pairsStep^[n] (v :: packFrames bs)).headD false =
      (v && decide (rs.Pairwise Compatible)) := by
  induction h generalizing n v with
  | nil =>
    induction n with
    | zero => simp [packFrames]
    | succ n ih =>
      rw [Function.iterate_succ_apply, show pairsStep (v :: packFrames []) = v :: packFrames [] by
        cases v <;> rfl]
      exact ih (by simp)
  | @cons b r bs rs hb hrest ih =>
    cases n with
    | zero => simp at hn
    | succ n =>
      have hs : pairsStep (v :: packFrames (b :: bs)) =
          (v && allF pairCheck b (packFrames bs)) :: packFrames bs := by
        simp [pairsStep, packFrames]
      rw [Function.iterate_succ_apply, hs, ih n (by simpa using hn)]
      rw [allF_decode (decode_rows hrest) (fun _ _ h => pairCheck_spec hb h)]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.pairwise_cons]
      tauto

private theorem pairsCheck_spec {s : Bits} {rs : List Times} (h : bitDecode s = some rs) :
    pairsCheck s = decide (rs.Pairwise Compatible) := by
  change (undelimitBlocks s).bind (List.mapM bitDecode) = some rs at h
  obtain ⟨bs, hs, hbs⟩ := Option.bind_eq_some_iff.mp h
  have hlen : bs.length ≤ s.length := blocks_length_le hs
  have hbits : s = packFrames bs := (blocks_decode_sound hs).trans (packFrames_eq bs).symm
  unfold pairsCheck
  simp only [length_bitEncode_bits, List.length_cons]
  rw [hbits] at hlen ⊢
  rw [pairs_iterate (List.mapM_eq_some_iff_forall₂.mp hbs) _ (by omega)]
  simp

private def checkRaw (s : Bits) : Bool :=
  let x := firstFrame s
  let w := afterFrame s
  let js := firstFrame x
  (bitDecode (α := RobotFlowShopThreeMachinesUnitReleaseLatenessInstance) x).isSome &&
    (bitDecode (α := List Times) w).isSome && !js.isEmpty &&
    all2 localCheck (afterFrame x) js w && pairsCheck w

private theorem polyCheckRaw : IsPolyTime checkRaw := by
  have hn := polyDecodable_nat
  have hpair : PolyDecodable (ℕ × ℕ) := polyDecodable_prod hn hn
  have hthree : PolyDecodable (ℕ × ℕ × ℕ) := polyDecodable_prod hn hpair
  have hjob : PolyDecodable JobData := polyDecodable_prod hn hthree
  have hfive : PolyDecodable (ℕ × JobData) := polyDecodable_prod hn hjob
  have hsix : PolyDecodable (ℕ × ℕ × JobData) := polyDecodable_prod hn hfive
  have htimes : PolyDecodable Times := polyDecodable_prod hn hsix
  have hi : PolyDecodable RobotFlowShopThreeMachinesUnitReleaseLatenessInstance :=
    polyDecodable_prod (polyDecodable_list hjob) hpair
  have h₁ := hi _ polyFirstFrame
  have h₂ := (polyDecodable_list htimes) _ polyAfterFrame
  have hj := polyFirstFrame.comp polyFirstFrame
  have h₃ := polyNotB (hj.comp polyIsEmpty)
  have h₄ := polyAll2 polyLocalCheck (polyFirstFrame.comp polyAfterFrame) hj polyAfterFrame
  have h₅ := polyAfterFrame.comp polyPairsCheck
  exact ((((h₁.combine Bool.and h₂).combine Bool.and h₃).combine Bool.and h₄).combine Bool.and h₅)

private def verify (q : Bits × Bits) : Bool := checkRaw (delimit q.1 ++ q.2)

private theorem polyVerify : IsPolyTime verify := by
  have hc : IsPolyTime (fun q : Bits × Bits => q.1 ++ q.2) := by
    apply polyEncoded (polyField true true)
    rintro ⟨x, w⟩
    change field true true (delimit (bitEncode x) ++ bitEncode w) = bitEncode (x ++ w)
    rw [field_delimit]
    change bitEncode x ++ bitEncode w = bitEncode (x ++ w)
    change ((x.map bitEncode).map delimit).flatten ++ ((w.map bitEncode).map delimit).flatten =
      (((x ++ w).map bitEncode).map delimit).flatten
    simp
  exact (polyDelimit.map_fst.comp hc).comp polyCheckRaw

private theorem decoded_nil_iff {α : Type} [BitstringEncoding α] (s : Bits) :
    bitDecode s = some ([] : List α) ↔ s = [] := by
  constructor
  · intro h
    change (undelimitBlocks s).bind (List.mapM bitDecode) = some ([] : List α) at h
    obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
    have hr := List.mapM_eq_some_iff_forall₂.mp hm
    cases hr
    exact blocks_decode_sound hb
  · rintro rfl
    rfl

private theorem verify_decoded {x w : Bits}
    {i : RobotFlowShopThreeMachinesUnitReleaseLatenessInstance}
    {ws : List Times} (hx : bitDecode x = some i) (hw : bitDecode w = some ws) :
    verify (x, w) ↔ WellFormed i ∧ i.1.length = ws.length ∧
      (∀ p ∈ i.1.zip ws, Local i.2 p.1 p.2) ∧ ws.Pairwise Compatible := by
  have ⟨hj, hk⟩ := decode_pair_fields hx
  have hn : firstFrame x = [] ↔ i.1 = [] := by
    simpa only [hj, Option.some.injEq] using (decoded_nil_iff (α := JobData) (firstFrame x)).symm
  have hne : (firstFrame x).isEmpty = false ↔ i.1 ≠ [] := by
    rw [Ne, ← hn]
    generalize firstFrame x = l
    cases l <;> simp
  have hlocal := all2_decode hj hw (fun _ _ _ _ h₁ h₂ => localCheck_spec hk h₁ h₂)
  simp only [verify, checkRaw, firstFrame_delimit, afterFrame_delimit, hx, hw,
    Option.isSome_some, Bool.true_and, hlocal, pairsCheck_spec hw, Bool.and_eq_true,
    Bool.not_eq_true', hne, decide_eq_true_eq, List.all_eq_true, WellFormed]
  tauto

private theorem verify_sound {x w : Bits} (h : verify (x, w)) :
    ∃ i : RobotFlowShopThreeMachinesUnitReleaseLatenessInstance, bitDecode x = some i ∧
      WellFormed i ∧ RobotFlowShopThreeMachinesUnitReleaseLatenessFeasible i := by
  cases hx : bitDecode (α := RobotFlowShopThreeMachinesUnitReleaseLatenessInstance) x with
  | none => simp [verify, checkRaw, hx] at h
  | some i =>
    cases hw : bitDecode (α := List Times) w with
    | none => simp [verify, checkRaw, hx, hw] at h
    | some ws =>
      obtain ⟨hwell, hlen, hlocal, hpairs⟩ := verify_decoded hx hw |>.mp h
      let row : Job i → Times := fun j => ws[j.val]'(hlen ▸ j.isLt)
      have hl (j : Job i) : Local i.2 (i.1.get j) (row j) := by
        have hj : j.val < (i.1.zip ws).length := by simp [List.length_zip, ← hlen]
        have hm := List.getElem_mem (l := i.1.zip ws) hj
        rw [List.getElem_zip] at hm
        exact hlocal (i.1.get j, row j) hm
      have hp (j k : Job i) (hjk : j ≠ k) : Compatible (row j) (row k) := by
        have hget := List.pairwise_iff_getElem.mp hpairs
        rcases lt_or_gt_of_ne hjk with hlt | hlt
        · exact hget _ _ _ _ hlt
        · exact compatible_symm (hget _ _ _ _ hlt)
      have hu (j : Job i) : (row j).2.2.2.2.2.1 = (row j).2.1 + (i.1.get j).1 :=
        (hl j).2.2.1
      have hv (j : Job i) : (row j).2.2.2.2.2.2 = (row j).2.2.2.1 + (i.1.get j).2.1 :=
        (hl j).2.2.2.2.2.1
      refine ⟨i, rfl, hwell, fun j => (row j).1, fun j => (row j).2.1,
        fun j => (row j).2.2.1, fun j => (row j).2.2.2.1, fun j => (row j).2.2.2.2.1, ?_, ?_, ?_⟩
      · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro j
          obtain ⟨_, hab, _, hbc, hce, _, hef, _⟩ := hl j
          rw [hu j] at hbc
          rw [hv j] at hef
          exact ⟨hab, hbc, hce, hef⟩
        · intro j k heq
          exact Classical.byContradiction fun hne => (hp j k hne).1 heq
        · intro j k heq
          exact Classical.byContradiction fun hne => (hp j k hne).2.1 heq
        · intro j k heq
          exact Classical.byContradiction fun hne => (hp j k hne).2.2.1 heq
        · intro j k hne
          have hh := (hp j k hne).2.2.2.1
          rw [hu j, hu k] at hh
          exact (separated_iff _ _ _ _).mp hh
        · intro j k hne
          have hh := (hp j k hne).2.2.2.2.1
          rw [hv j, hv k] at hh
          exact (separated_iff _ _ _ _).mp hh
        · intro j k
          apply (separated_iff _ _ _ _).mp
          rw [← hu j, ← hv k]
          by_cases hne : j = k
          · subst k
            have h₁ := (hl j).2.2.2.1
            have h₂ := (hl j).2.2.2.2.1
            exact Or.inr (Or.inr (Or.inl (h₁.trans (Nat.le_of_succ_le h₂))))
          · exact (hp j k hne).2.2.2.2.2.1
      · exact fun j => (hl j).1
      · exact fun j => (hl j).2.2.2.2.2.2.2

private theorem skipFrames_length (n : ℕ) (s : Bits) : (skipFrames n s).length ≤ s.length := by
  induction n generalizing s with
  | zero => exact le_rfl
  | succ n ih => exact (ih (afterFrame s)).trans (length_afterFrame_le s)

private theorem decodedNat_size (s : Bits) : (decodeNat s).size ≤ s.length + 1 := by
  have h := length_normalizeNat_le s
  rwa [normalizeNat_eq_encode_decode, BinaryNatEncoding.length_encodeNat] at h

private theorem dueDate_size {x : Bits} {i : RobotFlowShopThreeMachinesUnitReleaseLatenessInstance}
    (hx : bitDecode x = some i) (j : Job i) : (dueDate i j).size ≤ x.length + 1 := by
  have hi := (decode_pair_fields hx).1
  let measure (a : JobData) := a.2.2.2.size - 1
  have hm (b : Bits) (a : JobData) (h : bitDecode b = some a) : measure a ≤ b.length := by
    have hv := (job_fields h).2.2.2
    have hs := decodedNat_size (skipFrames 3 b)
    have hl := skipFrames_length 3 b
    rw [hv] at hs
    dsimp only [measure]
    omega
  have hsum := sum_le_of_decode measure hm hi
  have hmem : measure (i.1.get j) ∈ i.1.map measure :=
    List.mem_map_of_mem (List.getElem_mem j.isLt)
  have hle := List.le_sum_of_mem hmem
  have hf := length_frames x
  change ((i.1.get j).2.2.2).size ≤ x.length + 1
  have hd : (i.1.get j).2.2.2.size - 1 ≤ (i.1.map measure).sum := hle
  omega

private theorem positiveBound_size {x : Bits}
    {i : RobotFlowShopThreeMachinesUnitReleaseLatenessInstance} (hx : bitDecode x = some i) :
    i.2.1.size ≤ x.length + 1 := by
  have h := (bound_fields (decode_pair_fields hx).2).1
  have hs := decodedNat_size (firstFrame (afterFrame x))
  change decodeNat (firstFrame (afterFrame x)) = _ at h
  rw [h] at hs
  have h₁ := length_frames (afterFrame x)
  have h₂ := length_afterFrame_le x
  omega

private theorem times_encode_length (r : Times) (n : ℕ)
    (h₁ : r.1.size ≤ n) (h₂ : r.2.1.size ≤ n) (h₃ : r.2.2.1.size ≤ n)
    (h₄ : r.2.2.2.1.size ≤ n) (h₅ : r.2.2.2.2.1.size ≤ n)
    (h₆ : r.2.2.2.2.2.1.size ≤ n) (h₇ : r.2.2.2.2.2.2.size ≤ n) :
    (bitEncode r).length ≤ 13 * n + 6 := by
  change (delimit (bitEncode r.1) ++ (delimit (bitEncode r.2.1) ++
    (delimit (bitEncode r.2.2.1) ++ (delimit (bitEncode r.2.2.2.1) ++
    (delimit (bitEncode r.2.2.2.2.1) ++ (delimit (bitEncode r.2.2.2.2.2.1) ++
    bitEncode r.2.2.2.2.2.2)))))).length ≤ _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  omega

private theorem certificate_length (rs : List Times) (n : ℕ)
    (h : ∀ r ∈ rs, (bitEncode r).length ≤ 13 * n + 6) :
    (bitEncode rs).length ≤ rs.length * (26 * n + 13) := by
  induction rs with
  | nil => exact Nat.zero_le _
  | cons r rs ih =>
    have hr := h r (by simp)
    have hrs := ih fun a ha => h a (by simp [ha])
    change (delimit (bitEncode r) ++ bitEncode rs).length ≤ _
    simp only [List.length_append, length_delimit, List.length_cons, Nat.add_mul]
    omega

private theorem verify_complete {x : Bits}
    {i : RobotFlowShopThreeMachinesUnitReleaseLatenessInstance}
    (hx : bitDecode x = some i) (hwell : WellFormed i)
    (hf : RobotFlowShopThreeMachinesUnitReleaseLatenessFeasible i) :
    ∃ w : Bits, w.length ≤ x.length * (26 * (x.length + 2) + 13) ∧ verify (x, w) := by
  obtain ⟨a, b, c, e, f, ⟨hprec, ha, hc, hf, hb, he, hbe⟩, hrelease, hlate⟩ := hf
  let row (j : Job i) : Times :=
    (a j, b j, c j, e j, f j, b j + (i.1.get j).1, e j + (i.1.get j).2.1)
  let ws := List.ofFn row
  have hlen : i.1.length = ws.length := by simp [ws]
  refine ⟨bitEncode ws, ?_, (verify_decoded hx (bitDecode_bitEncode ws)).mpr
    ⟨hwell, hlen, ?_, ?_⟩⟩
  · refine (certificate_length ws (x.length + 2) ?_).trans
      (Nat.mul_le_mul_right _ (hlen ▸ decoded_fst_list_length_le hx))
    intro r hr
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
    have hD := Nat.size_le.mp (dueDate_size hx j)
    have hY := Nat.size_le.mp (positiveBound_size hx)
    have hlate' := hlate j
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hprec j
    change b j + (i.1.get j).1 ≤ c j at h₂
    change e j + (i.1.get j).2.1 ≤ f j at h₄
    apply times_encode_length
    all_goals
      apply Nat.size_le.mpr
      rw [show x.length + 2 = (x.length + 1) + 1 by omega, pow_succ]
      dsimp only [row]
      omega
  · intro p hp
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hp
    have hj : k < i.1.length := by simpa [List.length_zip, ← hlen] using hk
    let j : Job i := ⟨k, hj⟩
    rw [List.getElem_zip]
    simp only [ws, List.getElem_ofFn]
    change Local i.2 (i.1.get j) (row j)
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hprec j
    exact ⟨hrelease j, h₁, rfl, h₂, h₃, rfl, h₄, hlate j⟩
  · rw [List.pairwise_iff_getElem]
    intro j k hj hk hjk
    simp only [ws, List.getElem_ofFn]
    let u : Job i := ⟨j, by omega⟩
    let v : Job i := ⟨k, by omega⟩
    have hne : u ≠ v := fun h => (Nat.ne_of_lt hjk) (congrArg Fin.val h)
    change Compatible (row u) (row v)
    exact ⟨fun h => hne (ha h), fun h => hne (hc h), fun h => hne (hf h),
      (separated_iff _ _ _ _).mpr (hb _ _ hne), (separated_iff _ _ _ _).mpr (he _ _ hne),
      (separated_iff _ _ _ _).mpr (hbe _ _), (separated_iff _ _ _ _).mpr (hbe _ _)⟩

end Helpers

/-- **ROBOT FLOW SHOP, MAXIMUM LATENESS WITH RELEASE DATES `F3;R1|p_ij=1;t_ik;r_i|L_max` belongs
to NP.** A yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem robotFlowShopThreeMachinesUnitReleaseLateness_mem_NP :
    robotFlowShopThreeMachinesUnitReleaseLatenessDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.X * (Polynomial.C 26 * (Polynomial.X + Polynomial.C 2) + Polynomial.C 13),
    verify, polyVerify, fun x => ?_⟩
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  constructor
  · intro hx
    cases hd : BitstringEncoding.bitDecode
        (α := RobotFlowShopThreeMachinesUnitReleaseLatenessInstance) x with
    | none => simp [robotFlowShopThreeMachinesUnitReleaseLatenessDec, hd] at hx
    | some i =>
      have hi : WellFormed i ∧ RobotFlowShopThreeMachinesUnitReleaseLatenessFeasible i := by
        simpa only [robotFlowShopThreeMachinesUnitReleaseLatenessDec, hd, decide_eq_true_eq]
          using hx
      exact verify_complete hd hi.1 hi.2
  · rintro ⟨w, _, hw⟩
    obtain ⟨i, hi, hwell, hf⟩ := verify_sound hw
    simp [robotFlowShopThreeMachinesUnitReleaseLatenessDec, hi, hwell, hf]

end MetaMathlibExt.Complexity.NPComplete.RobotFlowShopThreeMachinesUnitReleaseLateness
