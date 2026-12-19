/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.IntegralFlowWithMultipliersDefs

import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumVerify
import CSLibExt.Computability.Complexity.PairProjection
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Tactic.Tauto
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# INTEGRAL FLOW WITH MULTIPLIERS belongs to NP

This module proves `integralFlowWithMultipliers_mem_NP`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.IntegralFlowWithMultipliers

section Helpers

open BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity
open Cslib.Complexity.FramedCNF (normalizeNat)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop

private abbrev Bits := List Bool

private theorem polyId : IsPolyTime (id : Bits → Bits) :=
  isPolyTime_dup.comp isPolyTime_fst

private theorem polyConst (a : Bits) : IsPolyTime (fun _ : Bits => a) := by
  let step (_ : Unit) (_ : Bool) : Unit × Bits := ((), [])
  have h (s : Bits) : scan step (fun _ => a) () s = a := by
    induction s with
    | nil => rfl
    | cons b s ih => simpa only [scan, step, List.nil_append] using ih
  exact (funext h) ▸ polyScan step (fun _ => a) ()

private abbrev pack (a b : Bits) : Bits := delimit a ++ b

private theorem polyPackEnd {f : Bits → Bits} (hf : IsPolyTime f) :
    IsPolyTime (fun s => pack (f s) []) :=
  polyPack hf (polyConst [])

private def state (c a x y : Bits) : Bits :=
  pack c (pack a (pack x (pack y [])))

private abbrev context := firstFrame
private abbrev accumulator (s : Bits) := firstFrame (afterFrame s)
private abbrev cursor₁ (s : Bits) := firstFrame (afterFrame (afterFrame s))
private abbrev cursor₂ (s : Bits) := firstFrame (afterFrame (afterFrame (afterFrame s)))

private theorem polyAccumulator : IsPolyTime accumulator := polyAfterFrame.comp polyFirstFrame

private theorem polyCursor₁ : IsPolyTime cursor₁ :=
  polyAfterFrame.comp polyAccumulator

private theorem polyCursor₂ : IsPolyTime cursor₂ :=
  polyAfterFrame.comp polyCursor₁

private theorem polyState {c a x y : Bits → Bits}
    (hc : IsPolyTime c) (ha : IsPolyTime a) (hx : IsPolyTime x) (hy : IsPolyTime y) :
    IsPolyTime (fun s => state (c s) (a s) (x s) (y s)) :=
  polyPack hc (polyPack ha (polyPack hx (polyPackEnd hy)))

private def advance (next₁ next₂ : Bits → Bits) (f : Bits → Bits → Bits → Bits → Bits)
    (s : Bits) : Bits :=
  state (context s) (f (context s) (accumulator s) (cursor₁ s) (cursor₂ s))
    (next₁ (cursor₁ s)) (next₂ (cursor₂ s))

private theorem advance_state (next₁ next₂ : Bits → Bits) (f : Bits → Bits → Bits → Bits → Bits)
    (c a x y : Bits) :
    advance next₁ next₂ f (state c a x y) = state c (f c a x y) (next₁ x) (next₂ y) := by
  simp only [advance, state, context, accumulator, cursor₁, cursor₂, firstFrame_delimit,
    afterFrame_delimit]

private theorem length_advance (next₁ next₂ : Bits → Bits) (f : Bits → Bits → Bits → Bits → Bits)
    (k : ℕ) (h : ∀ c a x y, (f c a x y).length + (next₁ x).length + (next₂ y).length ≤
      a.length + x.length + y.length + k) (s : Bits) :
    (bitEncode (advance next₁ next₂ f s)).length ≤ (bitEncode s).length + 6 * k + 12 := by
  have h₀ := length_frames s
  have h₁ := length_frames (afterFrame s)
  have h₂ := length_frames (afterFrame (afterFrame s))
  have h₃ := length_frames (afterFrame (afterFrame (afterFrame s)))
  have hf := h (context s) (accumulator s) (cursor₁ s) (cursor₂ s)
  simp only [length_bitEncode_bits, advance, state, List.length_append, length_delimit,
    List.length_nil, context, accumulator, cursor₁, cursor₂] at hf ⊢
  omega

private def runLoop (next₁ next₂ : Bits → Bits) (f : Bits → Bits → Bits → Bits → Bits)
    (c a x y : Bits) : Bits :=
  let s := state c a x y
  accumulator ((advance next₁ next₂ f)^[3 * s.length + 1] s)

private theorem polyRunLoop {next₁ next₂ : Bits → Bits} {f : Bits → Bits → Bits → Bits → Bits}
    (h₁ : IsPolyTime next₁) (h₂ : IsPolyTime next₂)
    (hf : IsPolyTime (fun s => f (context s) (accumulator s) (cursor₁ s) (cursor₂ s)))
    (k : ℕ) (h : ∀ c a x y, (f c a x y).length + (next₁ x).length + (next₂ y).length ≤
      a.length + x.length + y.length + k)
    {c a x y : Bits → Bits} (hc : IsPolyTime c) (ha : IsPolyTime a)
    (hx : IsPolyTime x) (hy : IsPolyTime y) :
    IsPolyTime (fun s => runLoop next₁ next₂ f (c s) (a s) (x s) (y s)) := by
  have hs : IsPolyTime (advance next₁ next₂ f) :=
    polyState polyFirstFrame hf (polyCursor₁.comp h₁) (polyCursor₂.comp h₂)
  have hl := hs.iterate (6 * k + 12) (length_advance next₁ next₂ f k h)
  have hpoly := ((polyState hc ha hx hy).comp hl).comp polyAccumulator
  change IsPolyTime (fun s => accumulator ((advance next₁ next₂ f)^[
    (bitEncode (state (c s) (a s) (x s) (y s))).length + 1]
      (state (c s) (a s) (x s) (y s)))) at hpoly
  simpa only [length_bitEncode_bits, runLoop] using hpoly

private def reverseStep (_ a x _ : Bits) : Bits :=
  if x.isEmpty then a else x.headD false :: a

private theorem polyReverseStep :
    IsPolyTime (fun s => reverseStep (context s) (accumulator s) (cursor₁ s) (cursor₂ s)) :=
  polyIte (polyCursor₁.comp polyIsEmpty) polyAccumulator
    (polyAppend ((polyHead polyCursor₁).comp isPolyTime_singleton) polyAccumulator)

private theorem reverse_run (c a x y : Bits) (n : ℕ) (h : x.length ≤ n) :
    (advance List.tail id reverseStep)^[n] (state c a x y) = state c (x.reverse ++ a) [] y := by
  induction n generalizing a x with
  | zero => simp_all [state, List.length_eq_zero_iff]
  | succ n ih =>
    rw [Function.iterate_succ_apply, advance_state]
    cases x with
    | nil => simpa [reverseStep] using ih a [] (by simp)
    | cons b x =>
      simpa [reverseStep, List.reverse_cons, List.append_assoc] using
        ih (b :: a) x (by simpa using h)

private theorem polyReverse : IsPolyTime (List.reverse : Bits → Bits) := by
  have h := polyRunLoop polyTail polyId polyReverseStep 1
    (fun _ _ x _ => by
      cases x with
      | nil => simp [reverseStep]
      | cons b bs => simp [reverseStep]; omega)
    (polyConst []) (polyConst []) polyId (polyConst [])
  convert h using 2 with x
  simp only [runLoop, id_eq]
  rw [reverse_run]
  · simp [state, accumulator]
  · simp [state, length_delimit]
    omega

private def bitValue : Bits → ℕ
  | [] => 0
  | b :: bs => b.toNat + 2 * bitValue bs

private theorem bitValue_encode (a : ℕ) : bitValue (encodeNat a) = a := by
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · rfl
    rw [MetaMathlibExt.TM2Recursive.encodeNat_eq_cons ha.ne', bitValue,
      ih _ (Nat.div_lt_self ha (by decide))]
    rcases Nat.mod_two_eq_zero_or_one a with h | h <;> simp [h] <;> omega

private theorem polyNormalize : IsPolyTime normalizeNat :=
  FramedCNF.NormalizeMachine.isPolyTime_normalizeNat

private theorem bitValue_normalize (b : Bits) : bitValue (normalizeNat b) = decodeNat b := by
  rw [FramedCNF.normalizeNat_eq_encode_decode, bitValue_encode]

private theorem normalize_length (b : Bits) : (normalizeNat b).length ≤ b.length + 1 :=
  FramedCNF.length_normalizeNat_le b

-- During addition the head of the accumulator is the carry, followed by the sum in reverse.
private def addStep (_ a x y : Bits) : Bits :=
  if x.isEmpty && y.isEmpty then a
  else
    let u := x.headD false
    let v := y.headD false
    let w := a.headD false
    ((u && v) || ((u || v) && w)) :: (xor (xor u v) w) :: a.tail

private theorem polyAddStep :
    IsPolyTime (fun s => addStep (context s) (accumulator s) (cursor₁ s) (cursor₂ s)) := by
  have hu := polyHead polyCursor₁
  have hv := polyHead polyCursor₂
  have hw := polyHead polyAccumulator
  have hc := combine Bool.or (combine Bool.and hu hv) (combine Bool.and (combine Bool.or hu hv) hw)
  have hb := combine xor (combine xor hu hv) hw
  exact polyIte (combine Bool.and (polyCursor₁.comp polyIsEmpty) (polyCursor₂.comp polyIsEmpty))
    polyAccumulator (polyAppend (hc.comp isPolyTime_singleton)
      (polyAppend (hb.comp isPolyTime_singleton) (polyAccumulator.comp polyTail)))

private theorem length_addStep (c a x y : Bits) :
    (addStep c a x y).length + x.tail.length + y.tail.length ≤
      a.length + x.length + y.length + 1 := by
  cases x <;> cases y <;> cases a <;> simp [addStep] <;> omega

private theorem bitValue_append (a b : Bits) :
    bitValue (a ++ b) = bitValue a + 2 ^ a.length * bitValue b := by
  induction a with
  | nil => simp [bitValue]
  | cons d a ih =>
    simp only [List.cons_append, bitValue, ih, List.length_cons, pow_succ]
    ring

private theorem bitValue_reverse_cons (a : Bits) (b : Bool) :
    bitValue ((b :: a).reverse) = bitValue a.reverse + 2 ^ a.length * b.toNat := by
  simp [List.reverse_cons, bitValue_append, bitValue]

private theorem add_invariant (c a x y : Bits) (carry : Bool) (n : ℕ)
    (h : max x.length y.length ≤ n) :
    ∃ b : Bits, (advance List.tail List.tail addStep)^[n]
      (state c (carry :: a) x y) = state c b [] [] ∧
      bitValue b.reverse = bitValue a.reverse +
        2 ^ a.length * (bitValue x + bitValue y + carry.toNat) := by
  induction n generalizing a x y carry with
  | zero =>
    have hx : x = [] := List.length_eq_zero_iff.mp (by omega)
    have hy : y = [] := List.length_eq_zero_iff.mp (by omega)
    subst x y
    exact ⟨carry :: a, rfl, by rw [bitValue_reverse_cons]; simp [bitValue]⟩
  | succ n ih =>
    by_cases hempty : x.isEmpty && y.isEmpty
    · have hx : x = [] := by simpa using (Bool.and_eq_true_iff.mp hempty).1
      have hy : y = [] := by simpa using (Bool.and_eq_true_iff.mp hempty).2
      subst x y
      rw [Function.iterate_succ_apply, advance_state]
      simpa [addStep] using ih a [] [] carry (by simp)
    · let u := x.headD false
      let v := y.headD false
      let w := (u && v) || ((u || v) && carry)
      let d := xor (xor u v) carry
      have hx : bitValue x = u.toNat + 2 * bitValue x.tail := by cases x <;> rfl
      have hy : bitValue y = v.toNat + 2 * bitValue y.tail := by cases y <;> rfl
      have hbits : u.toNat + v.toNat + carry.toNat = d.toNat + 2 * w.toNat := by
        dsimp [d, w]
        cases u <;> cases v <;> cases carry <;> decide
      have htail : max x.tail.length y.tail.length ≤ n := by
        simp only [List.length_tail]
        omega
      obtain ⟨b, hb, hv⟩ := ih (d :: a) x.tail y.tail w htail
      refine ⟨b, ?_, ?_⟩
      · rw [Function.iterate_succ_apply, advance_state]
        simpa only [addStep, ite_eq_right hempty, List.headD_cons, List.tail_cons, u, v, d, w]
          using hb
      · rw [hv, bitValue_reverse_cons, List.length_cons, pow_succ, hx, hy]
        rw [Nat.mul_assoc, Nat.add_assoc, ← Nat.mul_add]
        congr 2
        omega

private theorem raw_value_normalize (b : Bits) (h : b.getLast? = some true ∨ b = []) :
    decodeNat b = bitValue b := by
  have he := (Cslib.Complexity.Karp.SSVerify.encodeNat_decodeNat_iff b).mpr
    ((Cslib.Complexity.Karp.SSVerify.lastF_eq_false_iff false b).mpr (by simpa [or_comm] using h))
  calc
    decodeNat b = bitValue (encodeNat (decodeNat b)) := (bitValue_encode _).symm
    _ = bitValue b := congrArg bitValue he

private def stripStep (seen b : Bool) : Bool × Bits :=
  (seen || b, if seen || b then [b] else [])

private def strip := scan stripStep (fun _ => []) false

private theorem strip_cons (b : Bool) (bs : Bits) :
    strip (b :: bs) = if b then b :: bs else strip bs := by
  have keep (xs : Bits) : scan stripStep (fun _ => []) true xs = xs := by
    induction xs with
    | nil => rfl
    | cons a xs ih => simp [scan, stripStep, ih]
  cases b <;> simp [strip, scan, stripStep, keep]

private theorem strip_spec (x : Bits) :
    bitValue (strip x).reverse = bitValue x.reverse ∧
      ((strip x).reverse.getLast? = some true ∨ strip x = []) := by
  induction x with
  | nil => exact ⟨rfl, Or.inr rfl⟩
  | cons b x ih =>
    cases b
    · rw [bitValue_reverse_cons, strip_cons]
      simpa using ih
    · simp [strip_cons, List.reverse_cons]

private def canonicalize (x : Bits) : Bits := (strip x).reverse

private theorem canonicalize_eq (x : Bits) : canonicalize x = encodeNat (bitValue x.reverse) := by
  obtain ⟨hv, hc⟩ := strip_spec x
  have hb := raw_value_normalize (strip x).reverse (hc.imp_right (by simp +contextual))
  rw [← hv, ← hb]
  exact ((Cslib.Complexity.Karp.SSVerify.encodeNat_decodeNat_iff _).mpr
    ((Cslib.Complexity.Karp.SSVerify.lastF_eq_false_iff _ _).mpr (by
      rcases hc with h | h
      · exact Or.inr h
      · simp [canonicalize, h]))).symm

private def addBits (x y : Bits) : Bits :=
  canonicalize (runLoop List.tail List.tail addStep [] [false] x y)

private theorem addBits_eq (x y : Bits) :
    addBits x y = encodeNat (bitValue x + bitValue y) := by
  simp only [addBits, runLoop]
  obtain ⟨b, hb, hv⟩ := add_invariant [] [] x y false (3 * (state [] [false] x y).length + 1)
    (by simp [state, length_delimit]; omega)
  rw [hb, canonicalize_eq]
  simp only [state, accumulator, firstFrame_delimit, afterFrame_delimit]
  simpa [bitValue] using congrArg encodeNat hv

private theorem polyAddBits {x y : Bits → Bits} (hx : IsPolyTime x) (hy : IsPolyTime y) :
    IsPolyTime (fun s => addBits (x s) (y s)) :=
  ((polyRunLoop polyTail polyTail polyAddStep 1 length_addStep (polyConst [])
    (polyConst [false]) hx hy).comp (polyScan stripStep (fun _ => []) false)).comp polyReverse

private theorem bitValue_lt (x : Bits) : bitValue x < 2 ^ x.length := by
  induction x with
  | nil => decide
  | cons b x ih =>
    cases b <;> simp only [bitValue, Bool.toNat_true, Bool.toNat_false, List.length_cons, pow_succ]
      <;> omega

private theorem addBits_length (x y : Bits) :
    (addBits x y).length ≤ max x.length y.length + 1 := by
  rw [addBits_eq, BinaryNatEncoding.length_encodeNat, Nat.size_le]
  have hx := (bitValue_lt x).trans_le
    (Nat.pow_le_pow_right (by decide) (le_max_left x.length y.length))
  have hy := (bitValue_lt y).trans_le
    (Nat.pow_le_pow_right (by decide) (le_max_right x.length y.length))
  rw [pow_succ]
  omega

private def plus (x y : Bits) : Bits := addBits (normalizeNat x) (normalizeNat y)

private theorem plus_eq (x y : Bits) : plus x y = encodeNat (decodeNat x + decodeNat y) := by
  simp [plus, addBits_eq, bitValue_normalize]

private theorem polyPlus {x y : Bits → Bits} (hx : IsPolyTime x) (hy : IsPolyTime y) :
    IsPolyTime (fun s => plus (x s) (y s)) :=
  polyAddBits (hx.comp polyNormalize) (hy.comp polyNormalize)

private theorem plus_length (x y : Bits) : (plus x y).length ≤ x.length + y.length + 2 := by
  have h := addBits_length (normalizeNat x) (normalizeNat y)
  have hx := normalize_length x
  have hy := normalize_length y
  unfold plus
  omega

-- Horner's rule consumes the multiplier from its most-significant end.
private def mulStep (c a x _ : Bits) : Bits :=
  if x.isEmpty || decide (decodeNat a < decodeNat c) then a
  else addBits (false :: normalizeNat a) (if x.headD false then normalizeNat c else [])

private theorem polyMulStep :
    IsPolyTime (fun s => mulStep (context s) (accumulator s) (cursor₁ s) (cursor₂ s)) :=
  polyIte (combine Bool.or (polyCursor₁.comp polyIsEmpty)
    (polyNatLt polyAccumulator polyFirstFrame)) polyAccumulator (polyAddBits
      (polyAppend (polyConst [false]) (polyAccumulator.comp polyNormalize))
      (polyIte (polyHead polyCursor₁) (polyFirstFrame.comp polyNormalize) (polyConst [])))

private theorem length_mulStep (c a x y : Bits) :
    (mulStep c a x y).length + x.tail.length + y.length ≤ a.length + x.length + y.length + 3 := by
  unfold mulStep
  split
  · have hx : x.tail.length ≤ x.length := by simp
    omega
  · rename_i h
    have hca : decodeNat c ≤ decodeNat a := by
      by_contra h'
      exact h (by simp [Nat.lt_of_not_ge h'])
    have h₁ := addBits_length (false :: normalizeNat a)
      (if x.headD false then normalizeNat c else [])
    have h₂ : (normalizeNat c).length ≤ (normalizeNat a).length := by
      simpa [FramedCNF.normalizeNat_eq_encode_decode] using Nat.size_le_size hca
    have h₃ : (if x.headD false then normalizeNat c else []).length ≤ (normalizeNat a).length := by
      split <;> simp_all
    have h₄ := normalize_length a
    have h₅ : x.tail.length ≤ x.length := by simp
    simp only [List.length_cons] at h₁
    omega

private theorem mul_run (b a : ℕ) (x : Bits) (n : ℕ) (hn : x.length ≤ n) (hba : b ≤ a) :
    (advance List.tail id mulStep)^[n] (state (encodeNat b) (encodeNat a) x []) =
      state (encodeNat b) (encodeNat (2 ^ x.length * a + bitValue x.reverse * b)) [] [] := by
  induction n generalizing a x with
  | zero =>
    have hx : x = [] := List.length_eq_zero_iff.mp (by omega)
    subst x
    simp [bitValue]
  | succ n ih =>
    rw [Function.iterate_succ_apply, advance_state]
    cases x with
    | nil => simpa [mulStep, bitValue] using ih a [] (by simp) hba
    | cons d ds =>
      have hnext : b ≤ 2 * a + d.toNat * b := by omega
      have hmul :
          mulStep (encodeNat b) (encodeNat a) (d :: ds) [] =
            encodeNat (2 * a + d.toNat * b) := by
        have hnlt : ¬a < b := Nat.not_lt.mpr hba
        cases d <;> simp [mulStep, hnlt, addBits_eq, bitValue, bitValue_encode]
      rw [hmul]
      change (advance List.tail id mulStep)^[n]
          (state (encodeNat b) (encodeNat (2 * a + d.toNat * b)) ds []) = _
      rw [ih _ _ (by simpa using hn) hnext, bitValue_reverse_cons, List.length_cons, pow_succ]
      congr 2
      ring

private def times (x y : Bits) : Bits :=
  let xs := (normalizeNat x).reverse
  let b := normalizeNat y
  if xs.isEmpty then [] else runLoop List.tail id mulStep b b xs.tail []

private theorem polyTimes {x y : Bits → Bits} (hx : IsPolyTime x) (hy : IsPolyTime y) :
    IsPolyTime (fun s => times (x s) (y s)) := by
  have hxs := (hx.comp polyNormalize).comp polyReverse
  have hb := hy.comp polyNormalize
  exact polyIte (hxs.comp polyIsEmpty) (polyConst [])
    (polyRunLoop polyTail polyId polyMulStep 3 length_mulStep hb hb (hxs.comp polyTail)
      (polyConst []))

private theorem times_eq (x y : Bits) : times x y = encodeNat (decodeNat x * decodeNat y) := by
  let b := decodeNat y
  let xs := (normalizeNat x).reverse
  have hx : bitValue xs.reverse = decodeNat x := by simp [xs, bitValue_normalize]
  have hc := Cslib.Complexity.Karp.SSVerify.lastF_encodeNat (decodeNat x)
  rw [Cslib.Complexity.Karp.SSVerify.lastF_eq_false_iff,
    ← FramedCNF.normalizeNat_eq_encode_decode] at hc
  have hx' : xs = [] ∨ xs.head? = some true := by
    rcases hc with ⟨h, _⟩ | h
    · exact Or.inl (by simp [xs, h])
    · exact Or.inr (by simpa [xs] using h)
  change (if xs.isEmpty then [] else runLoop List.tail id mulStep (normalizeNat y)
    (normalizeNat y) xs.tail []) = _
  rcases xs with _ | ⟨d, ds⟩
  · change 0 = decodeNat x at hx
    rw [← hx, Nat.zero_mul]
    rfl
  · have hd : d = true := by simpa using hx'
    subst d
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons,
      FramedCNF.normalizeNat_eq_encode_decode, runLoop]
    have hr := mul_run b b ds (3 * (state (encodeNat b) (encodeNat b) ds []).length + 1)
      (by simp [state, length_delimit]; omega) le_rfl
    simp only [b] at hr
    rw [hr]
    simp only [state, accumulator, firstFrame_delimit, afterFrame_delimit]
    rw [bitValue_reverse_cons] at hx
    simp only [Bool.toNat_true, Nat.mul_one] at hx
    rw [← hx, Nat.add_mul, Nat.add_comm]

private def frames (xs : List Bits) : Bits := xs.flatMap delimit

private theorem frames_length (xs : List Bits) : xs.length ≤ (frames xs).length := by
  induction xs with
  | nil => simp [frames]
  | cons x xs ih =>
    change xs.length + 1 ≤ (pack x (frames xs)).length
    simp [length_delimit]
    omega

private def frameStep (f : Bits → Bits → Bits → Bits → Bits) (c a x y : Bits) : Bits :=
  if x.isEmpty then a else f c a x y

private theorem polyFrameRun {f : Bits → Bits → Bits → Bits → Bits}
    (hf : IsPolyTime (fun s => f (context s) (accumulator s) (cursor₁ s) (cursor₂ s)))
    (k : ℕ) (h : ∀ c a x y, (f c a x y).length ≤
      a.length + (firstFrame x).length + (firstFrame y).length + k)
    {c a x y : Bits → Bits} (hc : IsPolyTime c) (ha : IsPolyTime a)
    (hx : IsPolyTime x) (hy : IsPolyTime y) :
    IsPolyTime (fun s => runLoop afterFrame afterFrame (frameStep f) (c s) (a s) (x s) (y s)) :=
  polyRunLoop polyAfterFrame polyAfterFrame
    (polyIte (polyCursor₁.comp polyIsEmpty) polyAccumulator hf) k (by
      intro c a x y
      have hx := length_frames x
      have hy := length_frames y
      have hf := h c a x y
      unfold frameStep
      split <;> omega) hc ha hx hy

private def foldFrames (f : Bits → Bits → Bits → Bits → Bits) (c : Bits) :
    Bits → List Bits → Bits → Bits
  | a, [], _ => a
  | a, x :: xs, y => foldFrames f c (f c a (pack x (frames xs)) y) xs (afterFrame y)

private theorem frame_run (f : Bits → Bits → Bits → Bits → Bits) (c a y : Bits)
    (xs : List Bits) (n : ℕ) (hn : xs.length ≤ n) :
    accumulator ((advance afterFrame afterFrame (frameStep f))^[n]
      (state c a (frames xs) y)) = foldFrames f c a xs y := by
  induction n generalizing a xs y with
  | zero =>
    have hx : xs = [] := List.length_eq_zero_iff.mp (by omega)
    subst xs
    simp [state, accumulator, foldFrames]
  | succ n ih =>
    rw [Function.iterate_succ_apply, advance_state]
    cases xs with
    | nil =>
      simpa [frameStep, frames, foldFrames] using ih a (afterFrame y) [] (by simp)
    | cons b xs =>
      have hne : (pack b (frames xs)).isEmpty = false := by
        cases b <;> rfl
      change accumulator ((advance afterFrame afterFrame (frameStep f))^[n]
        (state c (frameStep f c a (pack b (frames xs)) y)
          (afterFrame (pack b (frames xs))) (afterFrame y))) = _
      simpa [frameStep, hne, foldFrames] using ih (f c a (pack b (frames xs)) y)
        (afterFrame y) xs (by simpa using hn)

private theorem runLoop_frames (f : Bits → Bits → Bits → Bits → Bits) (c a y : Bits)
    (xs : List Bits) :
    runLoop afterFrame afterFrame (frameStep f) c a (frames xs) y = foldFrames f c a xs y :=
  frame_run f c a y xs _ (by
    have := frames_length xs
    simp [state, length_delimit]
    omega)

private theorem decoded_frames {α : Type} [BitstringEncoding α] {x : Bits} {as : List α}
    (h : bitDecode x = some as) :
    ∃ bs, x = frames bs ∧ List.Forall₂ (fun b a => bitDecode (α := α) b = some a) bs as := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some as at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨bs, by simpa [frames, List.flatMap_def] using blocks_decode_sound hb,
    List.mapM_eq_some_iff_forall₂.mp hm⟩

private theorem decode_nat {x : Bits} {n : ℕ} (h : bitDecode x = some n) :
    decodeNat x = n :=
  Option.some.inj h

private abbrev Arc := ℕ × ℕ × ℕ

private abbrev second (s : Bits) := firstFrame (afterFrame s)
private abbrev third (s : Bits) := firstFrame (afterFrame (afterFrame s))
private abbrev fourth (s : Bits) := firstFrame (afterFrame (afterFrame (afterFrame s)))
private abbrev fifth (s : Bits) := firstFrame (afterFrame (afterFrame (afterFrame (afterFrame s))))
private abbrev suffix (s : Bits) := afterFrame (afterFrame (afterFrame (afterFrame (afterFrame s))))

private theorem polySuffix : IsPolyTime suffix :=
  polyAfterFrame.comp (polyAfterFrame.comp (polyAfterFrame.comp
    (polyAfterFrame.comp polyAfterFrame)))

private theorem polyAnd {f g : Bits → Bool} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun s => f s && g s) :=
  combine Bool.and hf hg

private theorem polyOr {f g : Bits → Bool} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun s => f s || g s) :=
  combine Bool.or hf hg

private theorem polyPos {f : Bits → Bits} (hf : IsPolyTime f) :
    IsPolyTime (fun s => decide (0 < decodeNat (f s))) :=
  polyNatLt (polyConst []) hf

private theorem polyFifth : IsPolyTime fifth := polyAfterFrame.comp polyCursor₂

private theorem instance_fields {s : Bits} {i : IntegralFlowWithMultipliersInstance}
    (h : bitDecode s = some i) :
    decodeNat (firstFrame s) = i.1 ∧ decodeNat (second s) = i.2.1 ∧
    decodeNat (third s) = i.2.2.1 ∧ bitDecode (fourth s) = some i.2.2.2.1 ∧
    bitDecode (fifth s) = some i.2.2.2.2.1 ∧ decodeNat (suffix s) = i.2.2.2.2.2 := by
  obtain ⟨n, src, dst, as, hs, r⟩ := i
  obtain ⟨hn, h⟩ := decode_pair_fields h
  obtain ⟨hsrc, h⟩ := decode_pair_fields h
  obtain ⟨hdst, h⟩ := decode_pair_fields h
  obtain ⟨has, h⟩ := decode_pair_fields h
  obtain ⟨hhs, hr⟩ := decode_pair_fields h
  exact ⟨decode_nat hn, decode_nat hsrc, decode_nat hdst, has, hhs, decode_nat hr⟩

private theorem arc_fields {s : Bits} {a : Arc} (h : bitDecode s = some a) :
    decodeNat (firstFrame s) = a.1 ∧ decodeNat (second s) = a.2.1 ∧
      decodeNat (afterFrame (afterFrame s)) = a.2.2 := by
  obtain ⟨u, v, k⟩ := a
  obtain ⟨hu, h⟩ := decode_pair_fields h
  obtain ⟨hv, hk⟩ := decode_pair_fields h
  exact ⟨decode_nat hu, decode_nat hv, decode_nat hk⟩

private def arcCheck (n a : Bits) : Bool :=
  decide (decodeNat (firstFrame a) < decodeNat n) &&
  decide (decodeNat (second a) < decodeNat n) &&
  !(decide (decodeNat (firstFrame a) = decodeNat (second a))) &&
  decide (0 < decodeNat (afterFrame (afterFrame a)))

private theorem polyArcCheck {n as : Bits → Bits} (hn : IsPolyTime n) (has : IsPolyTime as) :
    IsPolyTime (fun s => allF arcCheck (n s) (as s)) := by
  apply polyAllF _ hn has
  have hu := polyAfterFrame.comp polyFirstFrame
  have hv := polyAfterFrame.comp polyAccumulator
  have hk := polyAfterFrame.comp (polyAfterFrame.comp polyAfterFrame)
  exact polyAnd (polyAnd (polyAnd (polyNatLt hu polyFirstFrame) (polyNatLt hv polyFirstFrame))
    (polyNotB (polyNatEq hu hv))) (polyPos hk)

private def distinctEndpoints (a b : Bits) : Bool :=
  !(decide (decodeNat (firstFrame a) = decodeNat (firstFrame b)) &&
    decide (decodeNat (second a) = decodeNat (second b)))

private theorem polyDistinctEndpoints :
    IsPolyTime (fun s => distinctEndpoints (firstFrame s) (afterFrame s)) :=
  polyNotB (polyAnd (polyNatEq (polyFirstFrame.comp polyFirstFrame) polyAccumulator)
    (polyNatEq (polyFirstFrame.comp polyAccumulator) (polyAfterFrame.comp polyAccumulator)))

private def nodupStep (_ ok xs _ : Bits) : Bits :=
  [ok.headD false && allF distinctEndpoints (firstFrame xs) (afterFrame xs)]

private def nodupArcs (as : Bits) : Bool :=
  (runLoop afterFrame afterFrame (frameStep nodupStep) [] [true] as []).headD false

private theorem polyNodupArcs : IsPolyTime nodupArcs :=
  polyHead (polyFrameRun
    ((polyAnd (polyHead polyAccumulator)
      (polyAllF polyDistinctEndpoints (polyCursor₁.comp polyFirstFrame)
        (polyCursor₁.comp polyAfterFrame))).comp isPolyTime_singleton)
    1 (fun _ _ _ _ => by simp [nodupStep]) (polyConst []) (polyConst [true]) polyId (polyConst []))

private theorem nodupArcs_iff {as : Bits} {xs : List Arc}
    (h : bitDecode as = some xs) :
    nodupArcs as = true ↔ (xs.map fun a => (a.1, a.2.1)).Nodup := by
  have aux {bs : List Bits} {xs : List Arc}
      (hb : List.Forall₂ (fun b a => bitDecode (α := Arc) b = some a) bs xs) :
      ∀ ok y, (foldFrames nodupStep [] [ok] bs y).headD false = true ↔
        ok = true ∧ (xs.map fun a => (a.1, a.2.1)).Nodup := by
    induction hb with
    | nil => intro ok y; simp [foldFrames]
    | @cons a x bs xs ha hb ih =>
      intro ok y
      have ht : bitDecode (α := List Arc) (frames bs) = some xs := by
        change (undelimitBlocks (frames bs)).bind (List.mapM bitDecode) = _
        have hf : frames bs = (bs.map delimit).flatten := by simp [frames, List.flatMap_def]
        rw [hf, undelimitBlocks_flatten_delimit]
        exact List.mapM_eq_some_iff_forall₂.mpr hb
      have hd := allF_decode (P := distinctEndpoints)
        (Q := fun b => decide ((x.1, x.2.1) ≠ (b.1, b.2.1))) (c := a) ht (by
          intro b z hz
          obtain ⟨h₁, h₂, _⟩ := arc_fields ha
          obtain ⟨h₃, h₄, _⟩ := arc_fields hz
          simp [distinctEndpoints, h₁, h₂, h₃, h₄, Prod.mk.injEq])
      rw [foldFrames]
      simp only [nodupStep, List.headD_cons, firstFrame_delimit, afterFrame_delimit, hd]
      rw [ih]
      simp only [List.map_cons, List.nodup_cons, List.mem_map, List.all_eq_true,
        Bool.and_eq_true, decide_eq_true_eq]
      aesop
  obtain ⟨bs, hb, hbs⟩ := decoded_frames h
  unfold nodupArcs
  rw [hb, runLoop_frames]
  simpa using aux hbs true []

private def checkShape (i : Bits) : Bool :=
  let n := firstFrame i
  let src := second i
  let dst := third i
  let as := fourth i
  let hs := fifth i
  decide (decodeNat src < decodeNat n) &&
  decide (decodeNat dst < decodeNat n) &&
  !(decide (decodeNat src = decodeNat dst)) &&
  allF arcCheck n as &&
  nodupArcs as &&
  frameCountEq n hs &&
  decide (0 < decodeNat (suffix i))

private theorem polyCheckShape : IsPolyTime checkShape :=
  polyAnd (polyAnd (polyAnd (polyAnd (polyAnd (polyAnd
    (polyNatLt polyAccumulator polyFirstFrame) (polyNatLt polyCursor₁ polyFirstFrame))
    (polyNotB (polyNatEq polyAccumulator polyCursor₁)))
    (polyArcCheck polyFirstFrame polyCursor₂)) (polyCursor₂.comp polyNodupArcs))
    (polyFrameCountEq polyFirstFrame polyFifth)) (polyPos polySuffix)

private def capCheck (_ arc flow : Bits) : Bool :=
  !(decide (decodeNat (afterFrame (afterFrame arc)) < decodeNat flow))

private theorem polyCapCheck {as fs : Bits → Bits} (ha : IsPolyTime as) (hf : IsPolyTime fs) :
    IsPolyTime (fun s => all2 capCheck [] (as s) (fs s)) :=
  polyAll2 (polyNotB (polyNatLt (polyAccumulator.comp (polyAfterFrame.comp polyAfterFrame))
    (polyAfterFrame.comp polyAfterFrame))) (polyConst []) ha hf

private def endpoint (incoming : Bool) (a : Arc) : ℕ := if incoming then a.2.1 else a.1

private theorem endpoint_head (a : Arc) : endpoint true a = a.2.1 := rfl

private theorem endpoint_tail (a : Arc) : endpoint false a = a.1 := rfl

private def endpointBits (incoming : Bool) (a : Bits) : Bits :=
  if incoming then second a else firstFrame a

private theorem polyEndpoint (d : Bool) : IsPolyTime (endpointBits d) := by
  cases d
  · exact polyFirstFrame
  · exact polyAccumulator

private theorem decode_endpoint (d : Bool) {a : Arc} {b : Bits} (h : bitDecode b = some a) :
    decodeNat (endpointBits d b) = endpoint d a := by
  obtain ⟨h₁, h₂, _⟩ := arc_fields h
  cases d <;> assumption

private def sumStep (d : Bool) (v a xs ys : Bits) : Bits :=
  if decide (decodeNat (endpointBits d (firstFrame xs)) = decodeNat v) then
    plus a (firstFrame ys)
  else a

private def sumBits (d : Bool) (v as fs : Bits) : Bits :=
  runLoop afterFrame afterFrame (frameStep (sumStep d)) v [] as fs

private theorem polySum (d : Bool) {v as fs : Bits → Bits}
    (hv : IsPolyTime v) (ha : IsPolyTime as) (hf : IsPolyTime fs) :
    IsPolyTime (fun s => sumBits d (v s) (as s) (fs s)) :=
  polyFrameRun (polyIte
    (polyNatEq ((polyCursor₁.comp polyFirstFrame).comp (polyEndpoint d)) polyFirstFrame)
    (polyPlus polyAccumulator (polyCursor₂.comp polyFirstFrame)) polyAccumulator)
    2 (fun v a xs ys => by
      have h := plus_length a (firstFrame ys)
      unfold sumStep
      split <;> omega) hv (polyConst []) ha hf

private def arcSum (d : Bool) (v : ℕ) : List Arc → List ℕ → ℕ
  | a :: as, f :: fs => (if endpoint d a = v then f else 0) + arcSum d v as fs
  | _, _ => 0

private theorem foldFrames_sum (d : Bool) (v : Bits) {ab fb : List Bits}
    {as : List Arc} {fs : List ℕ}
    (ha : List.Forall₂ (fun b a => bitDecode (α := Arc) b = some a) ab as)
    (hf : List.Forall₂ (fun b f => bitDecode (α := ℕ) b = some f) fb fs)
    (h : as.length = fs.length) (a : Bits) :
    decodeNat (foldFrames (sumStep d) v a ab (frames fb)) =
      decodeNat a + arcSum d (decodeNat v) as fs := by
  induction ha generalizing fb fs a with
  | nil =>
    cases hf <;> simp_all [foldFrames, arcSum]
  | @cons b arc ab as hb ha ih =>
    cases hf with
    | nil => simp at h
    | @cons c f fb fs hc hf =>
      have hlen : as.length = fs.length := by simpa using h
      have hend := decode_endpoint d hb
      have hflow := decode_nat hc
      rw [foldFrames]
      change decodeNat (foldFrames (sumStep d) v
        (sumStep d v a (pack b (frames ab)) (pack c (frames fb))) ab
        (afterFrame (pack c (frames fb)))) = _
      rw [afterFrame_delimit, ih hf hlen]
      by_cases he : endpoint d arc = decodeNat v
      · simp [sumStep, arcSum, hend, hflow, plus_eq, he, Nat.add_assoc]
      · simp [sumStep, arcSum, hend, he]

private theorem sumBits_eq (d : Bool) (v : Bits) {as fs : Bits} {xs : List Arc} {ys : List ℕ}
    (ha : bitDecode as = some xs) (hf : bitDecode fs = some ys) (h : xs.length = ys.length) :
    decodeNat (sumBits d v as fs) = arcSum d (decodeNat v) xs ys := by
  obtain ⟨ab, hab, ha⟩ := decoded_frames ha
  obtain ⟨fb, hfb, hf⟩ := decoded_frames hf
  simpa only [sumBits, hab, hfb, runLoop_frames, show decodeNat [] = 0 from rfl, Nat.zero_add]
    using foldFrames_sum d v ha hf h []

private theorem arcSum_eq (d : Bool) (v : ℕ) (as : List Arc) (fs : List ℕ)
    (h : as.length = fs.length) :
    arcSum d v as fs =
      ∑ k ∈ (Finset.range as.length).filter (fun k => endpoint d (as.getD k (0, 0, 0)) = v),
        fs.getD k 0 := by
  rw [Finset.sum_filter]
  induction as generalizing fs with
  | nil => simp [arcSum]
  | cons a as ih =>
    cases fs with
    | nil => simp at h
    | cons f fs =>
      rw [List.length_cons, Finset.sum_range_succ']
      simp [arcSum, ih fs (by simpa using h), Nat.add_comm]

private def vertexCheck (p j m : Bits) : Bool :=
  let i := firstFrame p
  let w := afterFrame p
  let incoming := sumBits true j (fourth i) w
  let outgoing := sumBits false j (fourth i) w
  decide (decodeNat j = decodeNat (second i)) ||
    decide (decodeNat j = decodeNat (third i)) ||
    (decide (0 < decodeNat m) && decide (decodeNat (times m incoming) = decodeNat outgoing))

private theorem polyVertexCheck {p j m : Bits → Bits}
    (hp : IsPolyTime p) (hj : IsPolyTime j) (hm : IsPolyTime m) :
    IsPolyTime (fun s => vertexCheck (p s) (j s) (m s)) := by
  have hi := hp.comp polyFirstFrame
  have hw := hp.comp polyAfterFrame
  have ha := hi.comp polyCursor₂
  exact polyOr
    (polyOr (polyNatEq hj (hi.comp polyAccumulator)) (polyNatEq hj (hi.comp polyCursor₁)))
    (polyAnd (polyPos hm)
      (polyNatEq (polyTimes hm (polySum true hj ha hw)) (polySum false hj ha hw)))

private def vertexStep (p a xs _ : Bits) : Bits :=
  pack [(firstFrame a).headD false && vertexCheck p (afterFrame a) (firstFrame xs)]
    (plus (afterFrame a) [true])

private def checkVertices (p hs : Bits) : Bool :=
  (firstFrame (runLoop afterFrame afterFrame (frameStep vertexStep)
    p (pack [true] []) hs [])).headD false

private theorem polyCheckVertices {p hs : Bits → Bits}
    (hp : IsPolyTime p) (hh : IsPolyTime hs) :
    IsPolyTime (fun s => checkVertices (p s) (hs s)) := by
  unfold checkVertices
  have ha := polyAccumulator.comp polyAfterFrame
  apply polyHead
  have hok := polyAnd (polyHead (polyAccumulator.comp polyFirstFrame))
    (polyVertexCheck polyFirstFrame ha (polyCursor₁.comp polyFirstFrame))
  refine (polyFrameRun (f := vertexStep)
    (polyPack (hok.comp isPolyTime_singleton) (polyPlus ha (polyConst [true])))
    6 ?_ hp (polyConst (pack [true] [])) hh (polyConst [])).comp polyFirstFrame
  intro c a x y
  have h := plus_length (afterFrame a) [true]
  have ha := length_afterFrame_le a
  simp [vertexStep, length_delimit] at *
  omega

private def netCheck (p : Bits) : Bool :=
  let i := firstFrame p
  let w := afterFrame p
  let j := third i
  !(decide (decodeNat (sumBits true j (fourth i) w) <
    decodeNat (plus (suffix i) (sumBits false j (fourth i) w))))

private theorem polyNetCheck : IsPolyTime netCheck := by
  have hj := polyFirstFrame.comp polyCursor₁
  have ha := polyFirstFrame.comp polyCursor₂
  exact polyNotB (polyNatLt (polySum true hj ha polyAfterFrame)
    (polyPlus (polyFirstFrame.comp polySuffix) (polySum false hj ha polyAfterFrame)))

private def verifyRaw (p : Bits) : Bool :=
  let x := firstFrame p
  let w := afterFrame p
  (bitDecode (α := IntegralFlowWithMultipliersInstance) x).isSome &&
  (bitDecode (α := List ℕ) w).isSome &&
  checkShape x &&
  all2 capCheck [] (fourth x) w &&
  checkVertices p (fifth x) &&
  netCheck p

private theorem polyVerifyRaw : IsPolyTime verifyRaw := by
  have hn := polyDecodable_nat
  have hArc := polyDecodable_prod hn (polyDecodable_prod hn hn)
  have htail := polyDecodable_prod (polyDecodable_list hArc)
    (polyDecodable_prod (polyDecodable_list hn) hn)
  have hInstance : PolyDecodable IntegralFlowWithMultipliersInstance :=
    polyDecodable_prod hn (polyDecodable_prod hn (polyDecodable_prod hn htail))
  exact polyAnd (polyAnd (polyAnd (polyAnd (polyAnd (hInstance _ polyFirstFrame)
    (polyDecodable_list hn _ polyAfterFrame)) (polyFirstFrame.comp polyCheckShape))
    (polyCapCheck (polyFirstFrame.comp polyCursor₂) polyAfterFrame))
    (polyCheckVertices polyId (polyFirstFrame.comp polyFifth))) polyNetCheck

private def verify (q : Bits × Bits) : Bool := verifyRaw (pack q.1 q.2)

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks [] (fun b => [b]) (fun _ => [])
  let enc := Cslib.Complexity.DenseSAT.EncodeBits.computable
  have he : IsPolyTime (bitEncode (α := Bits × Bits)) :=
    ⟨{ enc with outputsFun := fun q => enc.outputsFun (bitEncode q) }⟩
  have hp : IsPolyTime (fun q : Bits × Bits => pack q.1 q.2) := by
    have h := he.comp (polyPack (polyFirstFrame.comp hu) (polyAfterFrame.comp hu))
    convert h using 2 with q
    rcases q with ⟨x, w⟩
    change pack x w = pack
      (unframeBits (firstFrame (pack (bitEncode x) (bitEncode w))))
      (unframeBits (afterFrame (pack (bitEncode x) (bitEncode w))))
    simp [unframeBits_encode]
  exact hp.comp polyVerifyRaw

private def balanced (i : IntegralFlowWithMultipliersInstance) (f : ℕ → ℕ) (j m : ℕ) :
    Prop :=
  j ≠ i.2.1 → j ≠ i.2.2.1 → 0 < m ∧ m * inflow i f j = outflow i f j

private theorem vertexCheck_iff {x w j m : Bits} {i : IntegralFlowWithMultipliersInstance}
    {fs : List ℕ} (hi : bitDecode x = some i) (hf : bitDecode w = some fs)
    (hlen : i.2.2.2.1.length = fs.length) :
    vertexCheck (pack x w) j m = true ↔ balanced i (fs.getD · 0) (decodeNat j) (decodeNat m) := by
  obtain ⟨_, hs, ht, ha, _, _⟩ := instance_fields hi
  unfold vertexCheck
  simp only [firstFrame_delimit, afterFrame_delimit, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, hs, ht, times_eq, decode_encodeNat,
    sumBits_eq true j ha hf hlen, sumBits_eq false j ha hf hlen, arcSum_eq _ _ _ _ hlen]
  simp only [balanced, endpoint_head, endpoint_tail, inflow,
    outflow]
  tauto

private theorem checkVertices_iff {x w : Bits} {i : IntegralFlowWithMultipliersInstance}
    {fs : List ℕ} (hi : bitDecode x = some i) (hf : bitDecode w = some fs)
    (hlen : i.2.2.2.1.length = fs.length) :
    checkVertices (pack x w) (fifth x) = true ↔
      ∀ j < i.2.2.2.2.1.length, balanced i (fs.getD · 0) j (i.2.2.2.2.1.getD j 0) := by
  have hh := (instance_fields hi).2.2.2.2.1
  obtain ⟨bs, hb, hbs⟩ := decoded_frames hh
  have aux {bs : List Bits} {ms : List ℕ}
      (hd : List.Forall₂ (fun b m => bitDecode (α := ℕ) b = some m) bs ms)
      (k : ℕ) (ok : Bool) (y : Bits) :
      (firstFrame (foldFrames vertexStep (pack x w) (pack [ok] (encodeNat k)) bs y)).headD
          false = true ↔
        ok = true ∧ ∀ j < ms.length, balanced i (fs.getD · 0) (k + j) (ms.getD j 0) := by
    induction hd generalizing k ok y with
    | nil => simp [foldFrames]
    | @cons b m bs ms h hd ih =>
      have hm := decode_nat h
      rw [foldFrames]
      change (firstFrame (foldFrames vertexStep (pack x w)
        (vertexStep (pack x w) (pack [ok] (encodeNat k)) (pack b (frames bs)) y) bs
        (afterFrame y))).headD false = true ↔ _
      simp only [vertexStep, firstFrame_delimit, afterFrame_delimit, List.headD_cons,
        plus_eq, decode_encodeNat, show decodeNat [true] = 1 by decide]
      rw [ih, Bool.and_eq_true, vertexCheck_iff hi hf hlen, decode_encodeNat, hm]
      constructor
      · rintro ⟨⟨ho, hzero⟩, htail⟩
        refine ⟨ho, fun j hj => ?_⟩
        cases j with
        | zero => simpa using hzero
        | succ j => simpa [Nat.add_assoc, Nat.add_comm 1] using htail j (by simpa using hj)
      · rintro ⟨ho, hall⟩
        exact ⟨⟨ho, by simpa using hall 0 (by simp)⟩,
          fun j hj => by simpa [Nat.add_assoc, Nat.add_comm 1] using hall (j + 1) (by simpa)⟩
  rw [checkVertices, hb, runLoop_frames]
  simpa [MetaMathlibExt.TM2Recursive.encodeNat_zero] using aux hbs 0 true []

private theorem checkShape_iff {x : Bits} {i : IntegralFlowWithMultipliersInstance}
    (hi : bitDecode x = some i) :
    checkShape x = true ↔
      i.2.1 < i.1 ∧ i.2.2.1 < i.1 ∧ i.2.1 ≠ i.2.2.1 ∧
      (∀ a ∈ i.2.2.2.1, a.1 < i.1 ∧ a.2.1 < i.1 ∧ a.1 ≠ a.2.1 ∧ 0 < a.2.2) ∧
      (i.2.2.2.1.map fun a => (a.1, a.2.1)).Nodup ∧
      i.2.2.2.2.1.length = i.1 ∧ 0 < i.2.2.2.2.2 := by
  obtain ⟨hn, hs, ht, ha, hh, hr⟩ := instance_fields hi
  have harr := allF_decode (P := arcCheck) (c := firstFrame x)
    (Q := fun a : Arc => decide (a.1 < i.1 ∧ a.2.1 < i.1 ∧ a.1 ≠ a.2.1 ∧ 0 < a.2.2))
    ha (by
      intro b a hb
      obtain ⟨h₁, h₂, h₃⟩ := arc_fields hb
      apply Bool.eq_iff_iff.mpr
      simp [arcCheck, hn, h₁, h₂, h₃, and_assoc])
  simp [checkShape, hn, hs, ht, hr, harr, List.all_eq_true,
    nodupArcs_iff ha, frameCountEq_decode hh, and_assoc]

private theorem zip_cap_iff (as : List Arc) (fs : List ℕ) (hle : as.length = fs.length) :
    (as.zip fs).all (fun p => decide (p.2 ≤ p.1.2.2)) = true ↔
      ∀ j < as.length, fs.getD j 0 ≤ (as.getD j (0, 0, 0)).2.2 := by
  induction as generalizing fs with
  | nil => simp
  | cons a as ih =>
    cases fs with
    | nil => simp at hle
    | cons f fs =>
      simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true, decide_eq_true_eq,
        ih fs (by simpa using hle)]
      constructor
      · rintro ⟨h₀, h₁⟩ j hj
        cases j with
        | zero => exact h₀
        | succ j => exact h₁ j (by simpa using hj)
      · intro h
        exact ⟨h 0 (by simp), fun j hj => h (j + 1) (by simpa)⟩

private theorem capCheck_iff {x w : Bits} {i : IntegralFlowWithMultipliersInstance}
    {fs : List ℕ} (hi : bitDecode x = some i) (hf : bitDecode w = some fs) :
    all2 capCheck [] (fourth x) w = true ↔
      i.2.2.2.1.length = fs.length ∧
        ∀ j < i.2.2.2.1.length, fs.getD j 0 ≤ (i.2.2.2.1.getD j (0, 0, 0)).2.2 := by
  have ha := (instance_fields hi).2.2.2.1
  rw [all2_decode (Q := fun a (f : ℕ) => decide (f ≤ (a : Arc).2.2)) ha hf (by
    intro b c a f hb hc
    apply Bool.eq_iff_iff.mpr
    simp [capCheck, (arc_fields hb).2.2, decode_nat hc])]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact and_congr_right (zip_cap_iff i.2.2.2.1 fs)

private theorem netCheck_iff {x w : Bits} {i : IntegralFlowWithMultipliersInstance}
    {fs : List ℕ} (hi : bitDecode x = some i) (hf : bitDecode w = some fs)
    (h : i.2.2.2.1.length = fs.length) :
    netCheck (pack x w) = true ↔
      (i.2.2.2.2.2 : ℤ) ≤
        (inflow i (fs.getD · 0) i.2.2.1 : ℤ) - outflow i (fs.getD · 0) i.2.2.1 := by
  obtain ⟨_, _, ht, ha, _, hr⟩ := instance_fields hi
  have hsum (d : Bool) : decodeNat (sumBits d (third x) (fourth x) w) =
      ∑ k ∈ (Finset.range i.2.2.2.1.length).filter
        (fun k => endpoint d (i.2.2.2.1.getD k (0, 0, 0)) = i.2.2.1), fs.getD k 0 := by
    rw [sumBits_eq d _ ha hf h, ht, arcSum_eq d _ _ _ h]
  have hin : decodeNat (sumBits true (third x) (fourth x) w) = inflow i (fs.getD · 0) i.2.2.1 :=
    hsum true
  have hout : decodeNat (sumBits false (third x) (fourth x) w) = outflow i (fs.getD · 0) i.2.2.1 :=
    hsum false
  simp only [netCheck, firstFrame_delimit, afterFrame_delimit, Bool.not_eq_true',
    decide_eq_false_iff_not, not_lt, plus_eq, decode_encodeNat, hr, hin, hout]
  generalize inflow i (fs.getD · 0) i.2.2.1 = incoming
  generalize outflow i (fs.getD · 0) i.2.2.1 = outgoing
  omega

private theorem verify_iff {x w : Bits} {i : IntegralFlowWithMultipliersInstance} {fs : List ℕ}
    (hi : bitDecode x = some i) (hf : bitDecode w = some fs) :
    verify (x, w) = true ↔
      WellFormed i ∧ i.2.2.2.1.length = fs.length ∧
      (∀ j < i.2.2.2.1.length, fs.getD j 0 ≤ (i.2.2.2.1.getD j (0, 0, 0)).2.2) ∧
      (∀ j < i.1, j ≠ i.2.1 → j ≠ i.2.2.1 →
        i.2.2.2.2.1.getD j 0 * inflow i (fs.getD · 0) j = outflow i (fs.getD · 0) j) ∧
      (i.2.2.2.2.2 : ℤ) ≤
        (inflow i (fs.getD · 0) i.2.2.1 : ℤ) - outflow i (fs.getD · 0) i.2.2.1 := by
  simp only [verify, verifyRaw, firstFrame_delimit, afterFrame_delimit, hi, hf, Option.isSome_some,
    Bool.true_and, Bool.and_eq_true, checkShape_iff hi, capCheck_iff hi hf]
  constructor
  · rintro ⟨⟨⟨⟨hs, ht, hst, ha, hn, hl, hr⟩, hlen, hc⟩, hv⟩, hnet⟩
    have hb := (checkVertices_iff hi hf hlen).mp hv
    rw [hl] at hb
    exact ⟨⟨hs, ht, hst, ha, hn, hl, fun j hj hs ht => (hb j hj hs ht).1, hr⟩,
      hlen, hc, fun j hj hs ht => (hb j hj hs ht).2, (netCheck_iff hi hf hlen).mp hnet⟩
  · rintro ⟨⟨hs, ht, hst, ha, hn, hl, hm, hr⟩, hlen, hc, hb, hnet⟩
    refine ⟨⟨⟨⟨hs, ht, hst, ha, hn, hl, hr⟩, hlen, hc⟩, ?_⟩,
      (netCheck_iff hi hf hlen).mpr hnet⟩
    apply (checkVertices_iff hi hf hlen).mpr
    rw [hl]
    exact fun j hj hs ht => ⟨hm j hj hs ht, hb j hj hs ht⟩

private theorem capacity_size {x : Bits} {i : IntegralFlowWithMultipliersInstance}
    (hi : bitDecode x = some i) {a : Arc} (ha : a ∈ i.2.2.2.1) :
    a.2.2.size ≤ x.length + 1 := by
  have hd := (instance_fields hi).2.2.2.1
  have hsum := sum_le_of_decode (fun a : Arc => a.2.2.size - 1) (by
    intro b a hb
    have hn := normalize_length (afterFrame (afterFrame b))
    have hl₁ := length_afterFrame_le b
    have hl₂ := length_afterFrame_le (afterFrame b)
    rw [FramedCNF.normalizeNat_eq_encode_decode, (arc_fields hb).2.2,
      BinaryNatEncoding.length_encodeNat] at hn
    omega) hd
  have ham : a.2.2.size - 1 ∈ i.2.2.2.1.map (fun a => a.2.2.size - 1) :=
    List.mem_map_of_mem ha
  have ha' : a.2.2.size ≤ (i.2.2.2.1.map (fun a => a.2.2.size - 1)).sum + 1 := by
    have hle : a.2.2.size - 1 ≤ (i.2.2.2.1.map (fun a => a.2.2.size - 1)).sum :=
      List.le_sum_of_mem ham
    omega
  refine ha'.trans (Nat.add_le_add_right (hsum.trans ?_) 1)
  have h₁ := length_frames x
  have h₂ := length_frames (afterFrame x)
  have h₃ := length_frames (afterFrame (afterFrame x))
  have h₄ := length_frames (afterFrame (afterFrame (afterFrame x)))
  dsimp only [fourth]
  omega

private theorem arcs_length {x : Bits} {i : IntegralFlowWithMultipliersInstance}
    (hi : bitDecode x = some i) : i.2.2.2.1.length ≤ x.length := by
  have hl := decoded_list_length_le (instance_fields hi).2.2.2.1
  have h₁ := length_frames x
  have h₂ := length_frames (afterFrame x)
  have h₃ := length_frames (afterFrame (afterFrame x))
  have h₄ := length_frames (afterFrame (afterFrame (afterFrame x)))
  dsimp only [fourth] at hl
  omega

private noncomputable def witnessBound : Polynomial ℕ :=
  Polynomial.X * (2 * (Polynomial.X + 1) + 1)

private theorem bounded_certificate {x : Bits} {i : IntegralFlowWithMultipliersInstance}
    (hi : bitDecode x = some i) (hw : WellFormed i) (h : IntegralFlowWithMultipliersFeasible i) :
    ∃ w : Bits, w.length ≤ witnessBound.eval x.length ∧ verify (x, w) = true := by
  obtain ⟨f, hc, hv, hn⟩ := h
  let fs := List.ofFn (fun j : Fin i.2.2.2.1.length => f j)
  have hlen : i.2.2.2.1.length = fs.length := by simp [fs]
  have hget (j : ℕ) (hj : j < i.2.2.2.1.length) : fs.getD j 0 = f j := by
    rw [List.getD_eq_getElem _ _ (by omega)]
    simp [fs]
  have hflow (g : ℕ → ℕ → ℕ) (v : ℕ) :
      (∑ k ∈ (Finset.range i.2.2.2.1.length).filter (fun k => g k v = v), fs.getD k 0) =
      ∑ k ∈ (Finset.range i.2.2.2.1.length).filter (fun k => g k v = v), f k := by
    apply Finset.sum_congr rfl
    intro k hk
    exact hget k (Finset.mem_range.mp (Finset.mem_filter.mp hk).1)
  have hin (v : ℕ) : inflow i (fs.getD · 0) v = inflow i f v :=
    hflow (fun k _ => (i.2.2.2.1.getD k (0, 0, 0)).2.1) v
  have hout (v : ℕ) : outflow i (fs.getD · 0) v = outflow i f v :=
    hflow (fun k _ => (i.2.2.2.1.getD k (0, 0, 0)).1) v
  refine ⟨bitEncode fs, ?_, (verify_iff hi (bitDecode_bitEncode fs)).mpr
    ⟨hw, hlen, fun j hj => by rw [hget j hj]; exact hc j hj,
      fun j hj hs ht => by rw [hin, hout]; exact hv j hj hs ht,
      by rw [hin, hout]; exact hn⟩⟩
  have hsize (a : ℕ) (ha : a ∈ fs) : a.size ≤ x.length + 1 := by
    obtain ⟨j, hj⟩ := List.mem_ofFn.mp ha
    rw [← hj]
    have hk := hc j j.isLt
    have hamem : i.2.2.2.1.getD j (0, 0, 0) ∈ i.2.2.2.1 := by
      rw [List.getD_eq_getElem _ _ j.isLt]
      exact List.getElem_mem _
    exact (Nat.size_le_size hk).trans (capacity_size hi hamem)
  have hbits := list_nat_encode_length_le fs (x.length + 1) hsize
  simpa [witnessBound] using hbits.trans (Nat.mul_le_mul_right _ (hlen ▸ arcs_length hi))

private theorem verify_sound {x w : Bits} (h : verify (x, w) = true) :
    integralFlowWithMultipliersDec x = true := by
  classical
  cases hi : bitDecode (α := IntegralFlowWithMultipliersInstance) x with
  | none => simp [verify, verifyRaw, hi] at h
  | some i =>
    cases hf : bitDecode (α := List ℕ) w with
    | none => simp [verify, verifyRaw, hi, hf] at h
    | some fs =>
      obtain ⟨hw, _, hc, hv, hn⟩ := (verify_iff hi hf).mp h
      simp only [integralFlowWithMultipliersDec, hi, decide_eq_true_eq]
      exact ⟨hw, (fs.getD · 0), hc, hv, hn⟩

end Helpers

/-- **INTEGRAL FLOW WITH MULTIPLIERS belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem integralFlowWithMultipliers_mem_NP :
    integralFlowWithMultipliersDec ∈ Cslib.Complexity.NP
    := by
  classical
  refine ⟨witnessBound, verify, polyVerify, fun x => ⟨?_, ?_⟩⟩
  · intro h
    cases hi : BitstringEncoding.bitDecode (α := IntegralFlowWithMultipliersInstance) x with
    | none => simp [integralFlowWithMultipliersDec, hi] at h
    | some i =>
      simp only [integralFlowWithMultipliersDec, hi, decide_eq_true_eq] at h
      exact bounded_certificate hi h.1 h.2
  · rintro ⟨w, _, hw⟩
    exact verify_sound hw

end MetaMathlibExt.Complexity.NPComplete.IntegralFlowWithMultipliers
