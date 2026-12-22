/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import Mathlib.Algebra.Order.Round
public import Mathlib.Data.Rat.Floor

import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import MathlibExt.Computability.TuringMachine.Iteration
import MathlibExt.Computability.TuringMachine.Recursive.OfTM2

/-!
# Good Simultaneous Diophantine Approximation belongs to NP

This module proves `simultaneousDiophantineApproximation_mem_NP`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.SimultaneousDiophantineApproximation

/-- A rational number: the positive and negative parts of its numerator, and its denominator. -/
abbrev RatCode := (ℕ × ℕ) × ℕ

/-- The value of a rational code. -/
def RatCode.val (q : RatCode) : ℚ := ((q.1.1 : ℤ) - q.1.2 : ℤ) / (q.2 : ℚ)

/-- An instance: the rationals `α₁, …, αₙ`, the bound `N`, and `ε = s₁/s₂` as `(s₁, s₂)`. -/
abbrev SimultaneousDiophantineApproximationInstance := List RatCode × ℕ × (ℕ × ℕ)

/-- Well-formedness: the dimension `n` is at least `1` (the maximum ranges over
`i = 1, …, n`), every denominator is positive, and `ε = s₁/s₂` is a positive rational. -/
def WellFormed (i : SimultaneousDiophantineApproximationInstance) : Prop :=
  i.1 ≠ [] ∧ (∀ a ∈ i.1, 0 < a.2) ∧ 0 < i.2.2.1 ∧ 0 < i.2.2.2

/-- Some `Q ∈ {1, …, N}` puts every `Q αᵢ` within `ε` of its closest integer. -/
def SimultaneousDiophantineApproximationFeasible
    (i : SimultaneousDiophantineApproximationInstance) : Prop :=
  ∃ Q : ℕ, 1 ≤ Q ∧ Q ≤ i.2.1 ∧
    ∀ a ∈ i.1, |(round ((Q : ℚ) * a.val) : ℚ) - (Q : ℚ) * a.val| ≤ (i.2.2.1 : ℚ) / i.2.2.2

open Classical in
/-- GOOD SIMULTANEOUS DIOPHANTINE APPROXIMATION as a decision problem over bitstrings. -/
noncomputable def simultaneousDiophantineApproximationDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := SimultaneousDiophantineApproximationInstance) x with
  | some i => decide (WellFormed i ∧ SimultaneousDiophantineApproximationFeasible i)
  | none => false

section Helpers

open MetaMathlibExt BitstringEncoding ComplexityTheory Computability
open MetaMathlibExt.TM2Recursive (bitsVal bitsVal_encodeNat encodeNat_eq_cons)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyLengthLe)
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.FramedCNF (normalizeNat normalizeNat_eq_encode_decode
  length_normalizeNat_le)
open Cslib.Complexity.FramedCNF.NormalizeMachine (isPolyTime_normalizeNat)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private abbrev Bits := List Bool

private theorem bitsVal_cons (b : Bool) (a : Bits) :
    bitsVal (b :: a) = 2 * bitsVal a + b.toNat := by
  cases b <;> rfl

private theorem bitsVal_head_tail (a : Bits) :
    bitsVal a = 2 * bitsVal a.tail + (a.headD false).toNat := by
  cases a with
  | nil => rfl
  | cons b a => exact bitsVal_cons b a

private theorem bitsVal_normalize (a : Bits) : bitsVal (normalizeNat a) = decodeNat a := by
  rw [normalizeNat_eq_encode_decode, bitsVal_encodeNat]

private theorem polyIterate {f : Bits → Bits} (hf : IsPolyTime f) (c : ℕ)
    (h : ∀ s, (f s).length ≤ s.length + c) :
    IsPolyTime (fun s => f^[(bitEncode s).length + 1] s) := by
  apply IsPolyTime.iterate hf (3 * c)
  intro s
  simp only [length_bitEncode_bits]
  have hs := h s
  omega

private def carry (a b c : Bool) : Bool := (a && b) || ((a || b) && c)

private def digit (a b c : Bool) : Bool := (a ^^ b) ^^ c

private theorem digit_carry (a b c : Bool) :
    (digit a b c).toNat + 2 * (carry a b c).toNat = a.toNat + b.toNat + c.toNat := by
  cases a <;> cases b <;> cases c <;> rfl

-- The two unread operands are followed by the carry and the digits already emitted.
private def addState (a b : Bits) (c : Bool) (out : Bits) : Bits :=
  delimit a ++ (delimit b ++ c :: out)

private def addStep (s : Bits) : Bits :=
  let a := firstFrame s
  let b := firstFrame (afterFrame s)
  let rest := afterFrame (afterFrame s)
  let c := rest.headD false
  let out := rest.tail
  if a.isEmpty && b.isEmpty then addState a b c out
  else addState a.tail b.tail (carry (a.headD false) (b.headD false) c)
    (out ++ [digit (a.headD false) (b.headD false) c])

private theorem polyAddStep : IsPolyTime addStep := by
  have ha := polyFirstFrame
  have hb := polyAfterFrame.comp polyFirstFrame
  have hr := polyAfterFrame.comp polyAfterFrame
  have hc := polyHead hr
  have hd := combine Bool.xor (combine Bool.xor (polyHead ha) (polyHead hb)) hc
  have hcarry := combine Bool.or (combine Bool.and (polyHead ha) (polyHead hb))
    (combine Bool.and (combine Bool.or (polyHead ha) (polyHead hb)) hc)
  have hg := combine Bool.and (ha.comp polyIsEmpty) (hb.comp polyIsEmpty)
  have hbase := polyPack ha (polyPack hb
    (polyAppend (hc.comp isPolyTime_singleton) (hr.comp polyTail)))
  have hstep := polyPack (ha.comp polyTail) (polyPack (hb.comp polyTail)
    (polyAppend (hcarry.comp isPolyTime_singleton)
      (polyAppend (hr.comp polyTail) (hd.comp isPolyTime_singleton))))
  change IsPolyTime (fun s => addStep s)
  simpa only [addStep, addState, carry, digit, Function.comp_def, List.singleton_append] using
    polyIte hg hbase hstep

private theorem addStep_length (s : Bits) : (addStep s).length ≤ s.length + 4 := by
  have h₁ := length_frames s
  have h₂ := length_frames (afterFrame s)
  unfold addStep
  dsimp only
  split <;> simp only [addState, List.length_append, List.length_cons, List.length_nil,
    length_delimit, List.length_tail] <;> omega

private def addDigits : ℕ → Bits → Bits → Bool → Bits
  | 0, _, _, c => [c]
  | k + 1, a, b, c =>
    if a.isEmpty && b.isEmpty then [c]
    else digit (a.headD false) (b.headD false) c ::
      addDigits k a.tail b.tail (carry (a.headD false) (b.headD false) c)

private def addOutput (s : Bits) : Bits :=
  let r := afterFrame (afterFrame s)
  r.tail ++ [r.headD false]

private theorem add_iterate (k : ℕ) (a b : Bits) (c : Bool) (out : Bits) :
    addOutput (addStep^[k] (addState a b c out)) = out ++ addDigits k a b c := by
  induction k generalizing a b c out with
  | zero => simp [addOutput, addState, addDigits]
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    simp only [addStep, addState, firstFrame_delimit, afterFrame_delimit, List.headD_cons,
      List.tail_cons, addDigits]
    split
    · rename_i h
      obtain ⟨rfl, rfl⟩ := (Bool.and_eq_true_iff.mp h).imp
        List.isEmpty_iff.mp List.isEmpty_iff.mp
      have he : addDigits k [] [] c = [c] := by cases k <;> rfl
      simpa [he, addState] using ih [] [] c out
    · simpa only [addState, List.append_assoc, List.singleton_append] using
        ih a.tail b.tail (carry (a.headD false) (b.headD false) c)
          (out ++ [digit (a.headD false) (b.headD false) c])

private theorem addDigits_length (k : ℕ) (a b : Bits) (c : Bool)
    (ha : a.length ≤ k) (hb : b.length ≤ k) :
    (addDigits k a b c).length = max a.length b.length + 1 := by
  induction k generalizing a b c with
  | zero =>
    rw [List.eq_nil_of_length_eq_zero (by omega : a.length = 0),
      List.eq_nil_of_length_eq_zero (by omega : b.length = 0)]
    rfl
  | succ k ih =>
    rw [addDigits]
    split
    · rename_i h
      obtain ⟨rfl, rfl⟩ := (Bool.and_eq_true_iff.mp h).imp
        List.isEmpty_iff.mp List.isEmpty_iff.mp
      rfl
    · rename_i h
      rw [List.length_cons, ih _ _ _ (by rw [List.length_tail]; omega)
        (by rw [List.length_tail]; omega)]
      cases a <;> cases b <;> simp_all

private theorem addDigits_value (k : ℕ) (a b : Bits) (c : Bool)
    (ha : a.length ≤ k) (hb : b.length ≤ k) :
    bitsVal (addDigits k a b c) = bitsVal a + bitsVal b + c.toNat := by
  induction k generalizing a b c with
  | zero =>
    rw [List.eq_nil_of_length_eq_zero (by omega : a.length = 0),
      List.eq_nil_of_length_eq_zero (by omega : b.length = 0)]
    rw [addDigits, bitsVal_cons]
    rfl
  | succ k ih =>
    rw [addDigits]
    split
    · rename_i h
      obtain ⟨rfl, rfl⟩ := (Bool.and_eq_true_iff.mp h).imp
        List.isEmpty_iff.mp List.isEmpty_iff.mp
      rw [bitsVal_cons]
      rfl
    · rw [bitsVal_cons, ih _ _ _ (by simp; omega) (by simp; omega)]
      conv_rhs => rw [bitsVal_head_tail a, bitsVal_head_tail b]
      have := digit_carry (a.headD false) (b.headD false) c
      omega

private def addRaw (s : Bits) : Bits :=
  let t := addState (firstFrame s) (afterFrame s) false []
  addOutput (addStep^[(bitEncode t).length + 1] t)

private theorem polyAddRaw : IsPolyTime addRaw := by
  have hi := polyPack polyFirstFrame (polyPack polyAfterFrame (polyConst [false]))
  have hr := polyAfterFrame.comp polyAfterFrame
  have ho := polyAppend (hr.comp polyTail) ((polyHead hr).comp isPolyTime_singleton)
  exact (hi.comp (polyIterate polyAddStep 4 addStep_length)).comp ho

private theorem addRaw_spec (a b : Bits) :
    (addRaw (delimit a ++ b)).length = max a.length b.length + 1 ∧
      bitsVal (addRaw (delimit a ++ b)) = bitsVal a + bitsVal b := by
  simp only [addRaw, firstFrame_delimit, afterFrame_delimit, add_iterate, List.nil_append]
  have h (l : Bits) (hl : l.length ≤ a.length + b.length) :
      l.length ≤ (bitEncode (addState a b false [])).length + 1 := by
    simp only [length_bitEncode_bits, addState, List.length_append, length_delimit,
      List.length_cons, List.length_nil]
    omega
  have ha := h a (by omega)
  have hb := h b (by omega)
  exact ⟨addDigits_length _ _ _ _ ha hb, by
    simpa using addDigits_value _ _ _ false ha hb⟩

private theorem polyAdd {f g : Bits → Bits} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun s => addRaw (delimit (f s) ++ g s)) :=
  (polyPack hf hg).comp polyAddRaw

private def zeroBits (a : Bits) : Bits := a.map (fun _ => false)

private theorem polyZeroBits : IsPolyTime zeroBits := by
  let step (_ : Unit) (_ : Bool) : Unit × Bits := ((), [false])
  have h (a : Bits) : scan step (fun _ => []) () a = zeroBits a := by
    induction a with
    | nil => rfl
    | cons b a ih =>
      change false :: scan step (fun _ => []) () a = false :: zeroBits a
      rw [ih]
  rw [← funext h]
  exact polyScan step (fun _ => []) ()

private theorem zeroBits_value (a : Bits) : bitsVal (zeroBits a) = 0 := by
  induction a with
  | nil => rfl
  | cons b a ih =>
    change bitsVal (false :: zeroBits a) = 0
    rw [bitsVal_cons, ih]
    rfl

-- Read the multiplier from its low end and double the multiplicand at each step.
-- Padding the accumulator to the multiplicand's width bounds each step's space growth.
private def mulState (a b out : Bits) : Bits := delimit a ++ (delimit b ++ out)

private def mulStep (s : Bits) : Bits :=
  let a := firstFrame s
  let b := firstFrame (afterFrame s)
  let out := afterFrame (afterFrame s)
  if b.isEmpty || decide (out.length < a.length) then mulState a b out
  else mulState (false :: a) b.tail
    (if b.headD false then addRaw (delimit a ++ out) else out ++ [false])

private theorem polyMulStep : IsPolyTime mulStep := by
  have ha := polyFirstFrame
  have hb := polyAfterFrame.comp polyFirstFrame
  have ho := polyAfterFrame.comp polyAfterFrame
  have hguard := combine Bool.or (hb.comp polyIsEmpty)
    (polyNotB ((polyPair ho ha).comp polyLengthLe))
  have hstep := polyPack (polyAppend (polyConst [false]) ha) (polyPack (hb.comp polyTail)
    (polyIte (polyHead hb) (polyAdd ha ho) (polyAppend ho (polyConst [false]))))
  have h := polyIte hguard (polyPack ha (polyPack hb ho)) hstep
  change IsPolyTime (fun s => mulStep s)
  simpa [mulStep, mulState, Function.comp_def, Nat.not_le] using h

private theorem mulStep_length (s : Bits) : (mulStep s).length ≤ s.length + 5 := by
  have h₁ := length_frames s
  have h₂ := length_frames (afterFrame s)
  have ht : (firstFrame (afterFrame s)).tail.length ≤ (firstFrame (afterFrame s)).length := by
    simp [List.length_tail]
  unfold mulStep
  dsimp only
  split
  · simp only [mulState, List.length_append, length_delimit]
    omega
  · rename_i h
    have hle : (firstFrame s).length ≤ (afterFrame (afterFrame s)).length := by
      by_contra! hn
      simp [hn] at h
    simp only [mulState, List.length_append, length_delimit, List.length_cons]
    split
    · rw [(addRaw_spec _ _).1, max_eq_right hle]
      omega
    · simp only [List.length_append, List.length_cons, List.length_nil]
      omega

private theorem bitsVal_append_false (a : Bits) : bitsVal (a ++ [false]) = bitsVal a := by
  induction a with
  | nil => rfl
  | cons b a ih => simp only [List.cons_append, bitsVal_cons, ih]

private theorem mul_iterate (k : ℕ) (a b out : Bits)
    (hb : b.length ≤ k) (ha : a.length ≤ out.length) :
    bitsVal (afterFrame (afterFrame (mulStep^[k] (mulState a b out)))) =
      bitsVal out + bitsVal a * bitsVal b := by
  induction k generalizing a b out with
  | zero =>
    rw [List.eq_nil_of_length_eq_zero (by omega : b.length = 0)]
    simp [mulState, bitsVal]
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    cases b with
    | nil =>
      have he : mulStep (mulState a [] out) = mulState a [] out := by simp [mulStep, mulState]
      rw [he, ih a [] out (Nat.zero_le _) ha]
    | cons bit b =>
      have hb' : b.length ≤ k := by simpa using hb
      have he : mulStep (mulState a (bit :: b) out) = mulState (false :: a) b
          (if bit then addRaw (delimit a ++ out) else out ++ [false]) := by
        simp [mulStep, mulState, not_lt.mpr ha]
      rw [he]
      cases bit
      · change bitsVal (afterFrame (afterFrame
            (mulStep^[k] (mulState (false :: a) b (out ++ [false]))))) = _
        rw [ih _ _ _ hb' (by simpa using ha), bitsVal_append_false, bitsVal_cons false a,
          bitsVal_cons false b]
        simp only [Bool.toNat_false, Nat.add_zero]
        ring
      · change bitsVal (afterFrame (afterFrame
            (mulStep^[k] (mulState (false :: a) b (addRaw (delimit a ++ out)))))) = _
        rw [ih _ _ _ hb' (by rw [(addRaw_spec _ _).1, max_eq_right ha]; simpa using ha),
          (addRaw_spec _ _).2, bitsVal_cons false a, bitsVal_cons true b]
        simp only [Bool.toNat_false, Bool.toNat_true, Nat.add_zero]
        ring

private def mulRaw (s : Bits) : Bits :=
  let a := firstFrame s
  let t := mulState a (afterFrame s) (zeroBits a)
  afterFrame (afterFrame (mulStep^[(bitEncode t).length + 1] t))

private theorem polyMulRaw : IsPolyTime mulRaw := by
  have hi := polyPack polyFirstFrame
    (polyPack polyAfterFrame (polyFirstFrame.comp polyZeroBits))
  exact (hi.comp (polyIterate polyMulStep 5 mulStep_length)).comp
    (polyAfterFrame.comp polyAfterFrame)

private theorem mulRaw_value (a b : Bits) :
    bitsVal (mulRaw (delimit a ++ b)) = bitsVal a * bitsVal b := by
  simp only [mulRaw, firstFrame_delimit, afterFrame_delimit]
  rw [mul_iterate, zeroBits_value, Nat.zero_add]
  · simp only [length_bitEncode_bits, mulState, List.length_append, length_delimit]
    omega
  · simp [zeroBits]

private theorem polyMul {f g : Bits → Bits} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun s => mulRaw (delimit (f s) ++ g s)) :=
  (polyPack hf hg).comp polyMulRaw

-- Appending a high one lets the canonical decoder compare zero-padded words
-- of the same width without changing their relative order.
private theorem bitsVal_append_one (a : Bits) :
    bitsVal (a ++ [true]) = bitsVal a + 2 ^ a.length := by
  induction a with
  | nil => rfl
  | cons b a ih =>
    simp only [List.cons_append, List.length_cons, bitsVal_cons, ih, pow_succ]
    omega

private theorem encode_bitsVal_append_one (a : Bits) :
    encodeNat (bitsVal (a ++ [true])) = a ++ [true] := by
  induction a with
  | nil => rfl
  | cons b a ih =>
    have h : 0 < bitsVal (a ++ [true]) := by rw [bitsVal_append_one]; positivity
    simp only [List.cons_append, bitsVal_cons]
    have hne : 2 * bitsVal (a ++ [true]) + b.toNat ≠ 0 := by omega
    rw [encodeNat_eq_cons hne]
    have hdiv : (2 * bitsVal (a ++ [true]) + b.toNat) / 2 = bitsVal (a ++ [true]) := by
      have hbit : b.toNat ≤ 1 := by cases b <;> decide
      omega
    rw [hdiv, ih]
    cases b <;> simp

private theorem decode_append_one (a : Bits) :
    decodeNat (a ++ [true]) = bitsVal a + 2 ^ a.length := by
  rw [← encode_bitsVal_append_one a, decode_encodeNat, bitsVal_append_one]

private def pad (a b : Bits) : Bits := addRaw (delimit a ++ zeroBits b)

private theorem pad_value (a b : Bits) : bitsVal (pad a b) = bitsVal a := by
  rw [pad, (addRaw_spec _ _).2, zeroBits_value, Nat.add_zero]

private theorem pad_length (a b : Bits) : (pad a b).length = max a.length b.length + 1 := by
  rw [pad, (addRaw_spec _ _).1]
  simp [zeroBits]

private theorem decode_pad_le (a b : Bits) :
    decodeNat (pad a b ++ [true]) ≤ decodeNat (pad b a ++ [true]) ↔ bitsVal a ≤ bitsVal b := by
  rw [decode_append_one, decode_append_one, pad_value, pad_value, pad_length, pad_length,
    max_comm b.length a.length, Nat.add_le_add_iff_right]

private theorem polyBitsLe {f g : Bits → Bits} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun s => decide (bitsVal (f s) ≤ bitsVal (g s))) := by
  have ha := polyAppend (polyAdd hf (hg.comp polyZeroBits)) (polyConst [true])
  have hb := polyAppend (polyAdd hg (hf.comp polyZeroBits)) (polyConst [true])
  convert polyNotB (polyNatLt hb ha) using 2 with s
  simp only [Function.comp_apply, ← decide_not, not_lt, decide_eq_decide]
  exact (decode_pad_le (f s) (g s)).symm

private abbrev Certificate := ℕ × List (ℕ × ℕ)

private def coordinate (c a z : Bits) : Bool :=
  let Q := normalizeNat (firstFrame c)
  let s₁ := normalizeNat (firstFrame (afterFrame c))
  let s₂ := normalizeNat (afterFrame (afterFrame c))
  let p := normalizeNat (firstFrame (firstFrame a))
  let n := normalizeNat (afterFrame (firstFrame a))
  let d := normalizeNat (afterFrame a)
  let u := normalizeNat (firstFrame z)
  let v := normalizeNat (afterFrame z)
  let prod := fun x y => mulRaw (delimit x ++ y)
  let sum := fun x y => addRaw (delimit x ++ y)
  let A := prod (sum (prod u d) (prod Q n)) s₂
  let B := prod (sum (prod v d) (prod Q p)) s₂
  let E := prod d s₁
  !d.isEmpty && decide (bitsVal A ≤ bitsVal (sum B E)) &&
    decide (bitsVal B ≤ bitsVal (sum A E))

private theorem polyCoordinate :
    IsPolyTime (fun s => coordinate (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s))) := by
  have hc := polyFirstFrame
  have ha := polyAfterFrame.comp polyFirstFrame
  have hz := polyAfterFrame.comp polyAfterFrame
  have hf := polyFirstFrame
  have hr := polyAfterFrame
  have hn := isPolyTime_normalizeNat
  have hQ := hc.comp (hf.comp hn)
  have hs₁ := hc.comp (hr.comp (hf.comp hn))
  have hs₂ := hc.comp (hr.comp (hr.comp hn))
  have hp := ha.comp (hf.comp (hf.comp hn))
  have hm := ha.comp (hf.comp (hr.comp hn))
  have hd := ha.comp (hr.comp hn)
  have hu := hz.comp (hf.comp hn)
  have hv := hz.comp (hr.comp hn)
  have hA := polyMul (polyAdd (polyMul hu hd) (polyMul hQ hm)) hs₂
  have hB := polyMul (polyAdd (polyMul hv hd) (polyMul hQ hp)) hs₂
  have hE := polyMul hd hs₁
  exact combine Bool.and
    (combine Bool.and (polyNotB (hd.comp polyIsEmpty)) (polyBitsLe hA (polyAdd hB hE)))
    (polyBitsLe hB (polyAdd hA hE))

private def close (Q s₁ s₂ : ℕ) (a : RatCode) (z : ℕ × ℕ) : Prop :=
  |(((z.1 : ℤ) - z.2 : ℤ) : ℚ) - (Q : ℚ) * a.val| ≤ (s₁ : ℚ) / s₂

private theorem close_iff (Q s₁ s₂ : ℕ) (a : RatCode) (z : ℕ × ℕ)
    (hd : 0 < a.2) (hs : 0 < s₂) :
    close Q s₁ s₂ a z ↔
      (z.1 * a.2 + Q * a.1.2) * s₂ ≤ (z.2 * a.2 + Q * a.1.1) * s₂ + a.2 * s₁ ∧
      (z.2 * a.2 + Q * a.1.1) * s₂ ≤ (z.1 * a.2 + Q * a.1.2) * s₂ + a.2 * s₁ := by
  have hd' : (0 : ℚ) < a.2 := by exact_mod_cast hd
  have hs' : (0 : ℚ) < s₂ := by exact_mod_cast hs
  have hds : (0 : ℚ) < a.2 * s₂ := mul_pos hd' hs'
  have habs (q : ℚ) : |q * ((a.2 : ℚ) * s₂)| = |q| * ((a.2 : ℚ) * s₂) := by
    rw [abs_mul, abs_of_pos hds]
  have he : (((↑((z.1 : ℤ) - z.2) : ℚ) - (Q : ℚ) * a.val) * ((a.2 : ℚ) * s₂)) =
      ((z.1 : ℚ) * a.2 + (Q : ℚ) * a.1.2) * s₂ -
        ((z.2 : ℚ) * a.2 + (Q : ℚ) * a.1.1) * s₂ := by
    simp only [RatCode.val, Int.cast_sub, Int.cast_natCast]
    field_simp
    ring
  have he' : (s₁ : ℚ) / s₂ * ((a.2 : ℚ) * s₂) = (a.2 : ℚ) * s₁ := by
    field_simp
  rw [close, ← mul_le_mul_iff_left₀ hds, ← habs, he, he', abs_le]
  constructor
  · rintro ⟨h₁, h₂⟩
    constructor
    · exact_mod_cast (show ((z.1 : ℚ) * a.2 + (Q : ℚ) * a.1.2) * s₂ ≤
        ((z.2 : ℚ) * a.2 + (Q : ℚ) * a.1.1) * s₂ + (a.2 : ℚ) * s₁ by linarith)
    · exact_mod_cast (show ((z.2 : ℚ) * a.2 + (Q : ℚ) * a.1.1) * s₂ ≤
        ((z.1 : ℚ) * a.2 + (Q : ℚ) * a.1.2) * s₂ + (a.2 : ℚ) * s₁ by linarith)
  · rintro ⟨h₁, h₂⟩
    have h₁' : ((z.1 : ℚ) * a.2 + (Q : ℚ) * a.1.2) * s₂ ≤
        ((z.2 : ℚ) * a.2 + (Q : ℚ) * a.1.1) * s₂ + (a.2 : ℚ) * s₁ := by exact_mod_cast h₁
    have h₂' : ((z.2 : ℚ) * a.2 + (Q : ℚ) * a.1.1) * s₂ ≤
        ((z.1 : ℚ) * a.2 + (Q : ℚ) * a.1.2) * s₂ + (a.2 : ℚ) * s₁ := by exact_mod_cast h₂
    constructor <;> linarith

open Classical in
private theorem coordinate_spec {c a z : Bits} {Q s₁ s₂ : ℕ} {r : RatCode} {k : ℕ × ℕ}
    (hc : bitDecode c = some (Q, s₁, s₂)) (ha : bitDecode a = some r)
    (hz : bitDecode z = some k) (hs : 0 < s₂) :
    coordinate c a z = decide (0 < r.2 ∧ close Q s₁ s₂ r k) := by
  have ⟨hQ, hrest⟩ := decode_pair_fields hc
  have ⟨hs₁, hs₂⟩ := decode_pair_fields hrest
  have ⟨hnum, hd⟩ := decode_pair_fields ha
  have ⟨hp, hn⟩ := decode_pair_fields hnum
  have ⟨hu, hv⟩ := decode_pair_fields hz
  have hval {s : Bits} {n : ℕ} (h : bitDecode s = some n) :
      bitsVal (normalizeNat s) = n := (bitsVal_normalize s).trans (Option.some.inj h)
  have hpos : (normalizeNat (afterFrame a)).isEmpty = decide (r.2 = 0) := by
    rw [normalizeNat_eq_encode_decode, Option.some.inj hd]
    cases r.2 with
    | zero => rfl
    | succ n =>
      rw [encodeNat_eq_cons (Nat.succ_ne_zero n)]
      rfl
  apply Bool.eq_iff_iff.mpr
  simp only [coordinate, mulRaw_value, (addRaw_spec _ _).2, hval hQ, hval hs₁, hval hs₂,
    hval hp, hval hn, hval hd, hval hu, hval hv, hpos, Bool.and_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  by_cases hr : 0 < r.2
  · simp [hr, hr.ne', ← close_iff Q s₁ s₂ r k hr hs]
  · have he : r.2 = 0 := by omega
    simp [he]

private def verifyRaw (s : Bits) : Bool :=
  let x := firstFrame s
  let w := afterFrame s
  let xs := firstFrame x
  let n := firstFrame (afterFrame x)
  let eps := afterFrame (afterFrame x)
  let Q := firstFrame w
  let zs := afterFrame w
  (bitDecode (α := SimultaneousDiophantineApproximationInstance) x).isSome &&
    (bitDecode (α := Certificate) w).isSome &&
    frameLt [] xs && !(firstFrame eps).isEmpty && !(afterFrame eps).isEmpty &&
    !Q.isEmpty && !(decide (decodeNat n < decodeNat Q)) &&
    all2 coordinate (delimit Q ++ eps) xs zs

private theorem polyVerifyRaw : IsPolyTime verifyRaw := by
  have hx := polyFirstFrame
  have hw := polyAfterFrame
  have hxs := hx.comp polyFirstFrame
  have hn := hx.comp (polyAfterFrame.comp polyFirstFrame)
  have he := hx.comp (polyAfterFrame.comp polyAfterFrame)
  have hQ := hw.comp polyFirstFrame
  have hzs := hw.comp polyAfterFrame
  have hn₀ := polyDecodable_nat
  have hpair := polyDecodable_prod hn₀ hn₀
  have hrat := polyDecodable_prod hpair hn₀
  have hi := polyDecodable_prod (polyDecodable_list hrat) (polyDecodable_prod hn₀ hpair)
  have hc := polyDecodable_prod hn₀ (polyDecodable_list hpair)
  have h₁ := combine Bool.and (hi _ hx) (hc _ hw)
  have h₂ := combine Bool.and h₁ (polyFrameLt (polyConst []) hxs)
  have h₃ := combine Bool.and h₂ (polyNotB ((he.comp polyFirstFrame).comp polyIsEmpty))
  have h₄ := combine Bool.and h₃ (polyNotB ((he.comp polyAfterFrame).comp polyIsEmpty))
  have h₅ := combine Bool.and h₄ (polyNotB (hQ.comp polyIsEmpty))
  have h₆ := combine Bool.and h₅ (polyNotB (polyNatLt hn hQ))
  exact combine Bool.and h₆ (polyAll2 polyCoordinate (polyPack hQ he) hxs hzs)

private def verify (q : Bits × Bits) : Bool := verifyRaw (delimit q.1 ++ q.2)

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hp := ((polyPack (polyFirstFrame.comp hu) (polyAfterFrame.comp hu)).comp
    polyVerifyRaw).comp isPolyTime_singleton
  apply polyEncoded hp
  rintro ⟨x, w⟩
  change [verifyRaw (delimit (unframeBits (firstFrame (delimit (bitEncode x) ++ bitEncode w))) ++
    unframeBits (afterFrame (delimit (bitEncode x) ++ bitEncode w)))] = [verify (x, w)]
  simp [verify, unframeBits_encode]

private theorem nat_empty_iff {b : Bits} {n : ℕ} (h : bitDecode b = some n) :
    b.isEmpty = false ↔ 0 < n := by
  have hv : decodeNat b = n := Option.some.inj h
  have hz : n = 0 ↔ b = [] := by rw [← hv, decodeNat_eq_zero_iff]
  rw [List.isEmpty_eq_false_iff, Nat.pos_iff_ne_zero]
  exact not_congr hz.symm

private theorem decode_pair_append {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {p r : Bits} {a : α} {b : β} (hp : bitDecode p = some a) (hr : bitDecode r = some b) :
    bitDecode (delimit p ++ r) = some (a, b) := by
  change (match undelimit (delimit p ++ r) with
    | none => none
    | some (x, y) => match bitDecode (α := α) x, bitDecode (α := β) y with
      | some a, some b => some (a, b)
      | _, _ => none) = _
  simp only [undelimit_delimit, hp, hr]

private theorem verify_spec {x w : Bits} {i : SimultaneousDiophantineApproximationInstance}
    {cert : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some cert) :
    verify (x, w) = true ↔
      i.1 ≠ [] ∧ 0 < i.2.2.1 ∧ 0 < i.2.2.2 ∧ 1 ≤ cert.1 ∧ cert.1 ≤ i.2.1 ∧
      i.1.length = cert.2.length ∧
      ∀ p ∈ i.1.zip cert.2, 0 < p.1.2 ∧ close cert.1 i.2.2.1 i.2.2.2 p.1 p.2 := by
  classical
  obtain ⟨as, N, s₁, s₂⟩ := i
  obtain ⟨Q, zs⟩ := cert
  have ⟨has, hr⟩ := decode_pair_fields hx
  have ⟨hN, he⟩ := decode_pair_fields hr
  have ⟨hs₁, hs₂⟩ := decode_pair_fields he
  have ⟨hQ, hzs⟩ := decode_pair_fields hw
  have hc : bitDecode (delimit (firstFrame w) ++ afterFrame (afterFrame x)) =
      some (Q, s₁, s₂) := decode_pair_append hQ he
  have eN : decodeNat (firstFrame (afterFrame x)) = N := Option.some.inj hN
  have eQ : decodeNat (firstFrame w) = Q := Option.some.inj hQ
  have hzero : decodeNat ([] : Bits) = 0 := rfl
  simp only [verify, verifyRaw, firstFrame_delimit, afterFrame_delimit, hx, hw,
    Option.isSome_some, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, not_lt, eN, eQ, nat_empty_iff hs₁, nat_empty_iff hs₂,
    nat_empty_iff hQ, frameLt_decode has, hzero, decide_eq_true_eq]
  by_cases hs : 0 < s₂
  · rw [all2_decode has hzs (fun a z r k ha hz => coordinate_spec hc ha hz hs)]
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.length_pos_iff,
      Nat.succ_le_iff]
    tauto
  · simp [hs]

private def nearest (Q : ℕ) (a : RatCode) : ℕ × ℕ :=
  let z := round ((Q : ℚ) * a.val)
  (z.toNat, (-z).toNat)

private theorem close_nearest {Q s₁ s₂ : ℕ} {a : RatCode}
    (h : |(round ((Q : ℚ) * a.val) : ℚ) - (Q : ℚ) * a.val| ≤ (s₁ : ℚ) / s₂) :
    close Q s₁ s₂ a (nearest Q a) := by
  simpa only [nearest, close, Int.toNat_sub_toNat_neg] using h

private theorem close_round {Q s₁ s₂ : ℕ} {a : RatCode} {z : ℕ × ℕ}
    (h : close Q s₁ s₂ a z) :
    |(round ((Q : ℚ) * a.val) : ℚ) - (Q : ℚ) * a.val| ≤ (s₁ : ℚ) / s₂ := by
  unfold close at h
  rw [abs_sub_comm] at h ⊢
  exact (round_le _ _).trans h

private theorem decoded_size {b : Bits} {n : ℕ} (h : bitDecode b = some n) :
    n.size ≤ b.length + 1 := by
  have hv : decodeNat b = n := Option.some.inj h
  rw [← BinaryNatEncoding.length_encodeNat, ← hv, ← normalizeNat_eq_encode_decode]
  exact length_normalizeNat_le b

private theorem numerator_size {b : Bits} {a : RatCode} (h : bitDecode b = some a) :
    max a.1.1.size a.1.2.size ≤ b.length := by
  have ⟨hnum, _⟩ := decode_pair_fields h
  have ⟨hp, hn⟩ := decode_pair_fields hnum
  have hp' := decoded_size hp
  have hn' := decoded_size hn
  obtain ⟨num, rest, h₁, hnum', _⟩ := decoded_pair_parts h
  obtain ⟨pos, neg, h₂, _, _⟩ := decoded_pair_parts hnum'
  rw [h₁, firstFrame_delimit, h₂, firstFrame_delimit] at hp'
  rw [h₁, firstFrame_delimit, h₂, afterFrame_delimit] at hn'
  rw [h₁, h₂]
  apply max_le
  · apply hp'.trans
    simp only [List.length_append, length_delimit]
    omega
  · apply hn'.trans
    simp only [List.length_append, length_delimit]
    omega

private theorem nearest_size {n Q : ℕ} {a : RatCode} (hd : 0 < a.2)
    (hQ : Q.size ≤ n) (hp : a.1.1.size ≤ n) (hm : a.1.2.size ≤ n) :
    (nearest Q a).1.size ≤ 2 * n + 1 ∧ (nearest Q a).2.size ≤ 2 * n + 1 := by
  let B : ℕ := 2 ^ n
  have hB : 0 < B := by positivity
  have hq : (Q : ℚ) ≤ B := by exact_mod_cast (Nat.size_le.mp hQ).le
  have hp' : (a.1.1 : ℚ) ≤ B := by exact_mod_cast (Nat.size_le.mp hp).le
  have hm' : (a.1.2 : ℚ) ≤ B := by exact_mod_cast (Nat.size_le.mp hm).le
  have hd' : (1 : ℚ) ≤ a.2 := by exact_mod_cast hd
  have ha : |a.val| ≤ (B : ℚ) := by
    simp only [RatCode.val, Int.cast_sub, Int.cast_natCast]
    rw [abs_div, abs_of_nonneg (show (0 : ℚ) ≤ a.2 by positivity)]
    apply (div_le_iff₀ (show (0 : ℚ) < a.2 by positivity)).2
    have hnum : |(a.1.1 : ℚ) - (a.1.2 : ℚ)| ≤ B := by
      rw [abs_le]
      constructor <;> linarith [Nat.cast_nonneg (α := ℚ) a.1.1,
        Nat.cast_nonneg (α := ℚ) a.1.2]
    exact hnum.trans (le_mul_of_one_le_right (by positivity) hd')
  let y := (Q : ℚ) * a.val
  let z := round y
  have hy : |y| ≤ (B : ℚ) * B := by
    rw [show y = (Q : ℚ) * a.val from rfl, abs_mul, abs_of_nonneg (Nat.cast_nonneg Q)]
    exact mul_le_mul hq ha (abs_nonneg _) (by positivity)
  have hz : |(z : ℚ)| ≤ (B : ℚ) * B + 1 / 2 := by
    have ht := abs_add_le ((z : ℚ) - y) y
    rw [sub_add_cancel] at ht
    have he := abs_sub_round y
    rw [abs_sub_comm] at he
    linarith
  have hz' : |(z : ℚ)| < ((2 ^ (2 * n + 1) : ℕ) : ℚ) := by
    push_cast
    rw [pow_add, pow_one, two_mul, pow_add]
    have hcast : (B : ℚ) = (2 : ℚ) ^ n := by simp [B]
    rw [← hcast]
    have hb : (1 : ℚ) ≤ B := by exact_mod_cast hB
    nlinarith
  obtain ⟨hl, hu⟩ := abs_lt.mp hz'
  have hl' : -(↑(2 ^ (2 * n + 1) : ℕ) : ℤ) < z := by exact_mod_cast hl
  have hu' : z < (↑(2 ^ (2 * n + 1) : ℕ) : ℤ) := by exact_mod_cast hu
  have hpow : 0 < (2 : ℕ) ^ (2 * n + 1) := by positivity
  change z.toNat.size ≤ _ ∧ (-z).toNat.size ≤ _
  exact ⟨Nat.size_le.mpr (by omega), Nat.size_le.mpr (by omega)⟩

private theorem encode_list_bound (zs : List (ℕ × ℕ)) (m : ℕ)
    (h : ∀ z ∈ zs, z.1.size ≤ m ∧ z.2.size ≤ m) :
    (bitEncode zs).length ≤ zs.length * (6 * m + 3) := by
  induction zs with
  | nil => exact Nat.zero_le _
  | cons z zs ih =>
    have hz := h z (by simp)
    have ht := ih (fun v hv => h v (by simp [hv]))
    change (delimit (bitEncode z) ++ bitEncode zs).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.bitEncode_pair_nat_length,
      List.length_cons, Nat.add_mul]
    omega

private theorem certificate_length {x : Bits} {i : SimultaneousDiophantineApproximationInstance}
    (hx : bitDecode x = some i) (hf : WellFormed i) {Q : ℕ} (hQ : Q ≤ i.2.1) :
    (bitEncode (Q, i.1.map (nearest Q))).length ≤ 30 * (x.length + 1) ^ 2 := by
  obtain ⟨as, N, s₁, s₂⟩ := i
  have ⟨ha, hr⟩ := decode_pair_fields hx
  have ⟨hN, _⟩ := decode_pair_fields hr
  have h₁ := length_frames x
  have h₂ := length_frames (afterFrame x)
  have hQs : Q.size ≤ x.length + 1 :=
    (Nat.size_le_size hQ).trans ((decoded_size hN).trans (by omega))
  have hsum := sum_le_of_decode (fun a : RatCode => max a.1.1.size a.1.2.size)
    (fun _ _ h => numerator_size h) ha
  have hsize (a : RatCode) (ha' : a ∈ as) : max a.1.1.size a.1.2.size ≤ x.length + 1 := by
    have hmem : max a.1.1.size a.1.2.size ∈
        as.map (fun p => max p.1.1.size p.1.2.size) := List.mem_map_of_mem ha'
    have hm := List.single_le_sum (fun k _ => Nat.zero_le k) _ hmem
    omega
  have hlen := encode_list_bound (as.map (nearest Q)) (2 * (x.length + 1) + 1) (by
    intro z hz
    obtain ⟨a, hmem, rfl⟩ := List.mem_map.mp hz
    have hs := hsize a hmem
    exact nearest_size (hf.2.1 _ hmem) hQs ((le_max_left _ _).trans hs)
      ((le_max_right _ _).trans hs))
  have hcount : as.length ≤ x.length := decoded_fst_list_length_le hx
  rw [List.length_map] at hlen
  have ht := hlen.trans (Nat.mul_le_mul_right (6 * (2 * (x.length + 1) + 1) + 3) hcount)
  change (delimit (bitEncode Q) ++ bitEncode (as.map (nearest Q))).length ≤ _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  nlinarith

private theorem accepted_iff (x : Bits) :
    simultaneousDiophantineApproximationDec x = true ↔
      ∃ w : Bits, w.length ≤ 30 * (x.length + 1) ^ 2 ∧ verify (x, w) = true := by
  classical
  have hx' (w : Bits) (h : verify (x, w) = true) :
      (bitDecode (α := SimultaneousDiophantineApproximationInstance) x).isSome = true ∧
      (bitDecode (α := Certificate) w).isSome = true := by
    simp only [verify, verifyRaw, firstFrame_delimit, afterFrame_delimit, Bool.and_eq_true] at h
    tauto
  cases hx : bitDecode (α := SimultaneousDiophantineApproximationInstance) x with
  | none =>
    simp only [simultaneousDiophantineApproximationDec, hx, Bool.false_eq_true, false_iff]
    rintro ⟨w, -, hw⟩
    simpa [hx] using (hx' w hw).1
  | some i =>
    simp only [simultaneousDiophantineApproximationDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hf, Q, hpos, hQ, hclose⟩
      let cert : Certificate := (Q, i.1.map (nearest Q))
      refine ⟨bitEncode cert, certificate_length hx hf hQ, ?_⟩
      apply (verify_spec hx (bitDecode_bitEncode cert)).2
      refine ⟨hf.1, hf.2.2.1, hf.2.2.2, hpos, hQ, by simp [cert], ?_⟩
      intro p hp
      change p ∈ i.1.zip (i.1.map (nearest Q)) at hp
      have hz := List.zip_map' (f := id) (g := nearest Q) (l := i.1)
      rw [List.map_id] at hz
      rw [hz] at hp
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hp
      exact ⟨hf.2.1 _ ha, close_nearest (hclose _ ha)⟩
    · rintro ⟨w, -, hw⟩
      obtain ⟨cert, hc⟩ := Option.isSome_iff_exists.mp (hx' w hw).2
      obtain ⟨hne, h₁, h₂, hq, hN, hlen, hall⟩ := (verify_spec hx hc).mp hw
      have hmem (a : RatCode) (ha : a ∈ i.1) :
          ∃ z, (a, z) ∈ i.1.zip cert.2 := by
        rw [← List.map_fst_zip hlen.le] at ha
        obtain ⟨⟨a', z⟩, hp, he⟩ := List.mem_map.mp ha
        exact ⟨z, he ▸ hp⟩
      refine ⟨⟨hne, ?_, h₁, h₂⟩, cert.1, hq, hN, ?_⟩
      · intro a ha
        obtain ⟨z, hz⟩ := hmem a ha
        exact (hall (a, z) hz).1
      · intro a ha
        obtain ⟨z, hz⟩ := hmem a ha
        exact close_round (hall (a, z) hz).2

end Helpers

/-- **GOOD SIMULTANEOUS DIOPHANTINE APPROXIMATION belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem simultaneousDiophantineApproximation_mem_NP :
    simultaneousDiophantineApproximationDec ∈ Cslib.Complexity.NP
    := by
  refine ⟨Polynomial.C 30 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  simpa using accepted_iff x

end MetaMathlibExt.Complexity.NPComplete.SimultaneousDiophantineApproximation
