/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.CookLevin
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumDigits
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Iteration
import MathlibExt.Computability.TuringMachine.Recursive.OfTM2

/-!
# Polynomial-time raw binary arithmetic and suffix loops

Internal polynomial-time raw bit-string operations built on
`Cslib.Complexity.PolynomialEncoding.FrameLoop` and
`MetaMathlibExt.ComplexityTheory.IsPolyTime.iterate`, without constructing new Turing machines:

* bit-string reversal (`polyReverse`), binary addition (`addRaw`, `polyAdd`) and binary
  multiplication (`mulRaw`, `polyMul`) matching `Computability.decodeNat` and
  `Computability.encodeNat`;
* suffix iteration and last-frame extraction over lists of self-delimiting frames (`allSuffixes`,
  `lastFrame`);
* exact coordinate equality, orientation sign and proper segment-crossing predicates on pairs of
  differences of binary natural numbers, used to check general-position planar triangulations in
  polynomial time.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Internal.RawArith

open MetaMathlibExt ComplexityTheory BitstringEncoding Computability
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.FramedCNF (normalizeNat normalizeNat_eq_encode_decode)
open Cslib.Complexity.FramedCNF.NormalizeMachine (isPolyTime_normalizeNat)
open Cslib.Complexity.Karp.EmitSS
  (bitsVal_nil bitsVal_cons bitsVal_append bitsVal_eq_zero encodeNat_bitsVal_rev)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyLengthLe)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.TM2Recursive (bitsVal bitsVal_encodeNat)

/-! ### Bit-string reversal and zero stripping -/

private theorem polyId : IsPolyTime (fun x : List Bool => x) :=
  ⟨Turing.idComputableInPolyTime bitEncode⟩

private def stepRev (s : List Bool) : List Bool :=
  let a := firstFrame s
  let acc := afterFrame s
  if a.isEmpty then delimit [] ++ acc
  else delimit a.tail ++ (a.headD false :: acc)

private theorem length_stepRev (s : List Bool) : (stepRev s).length ≤ s.length + 1 := by
  have h := length_frames s
  simp only [stepRev]
  split_ifs with he
  · simp only [List.length_append, length_delimit, List.length_nil]
    omega
  · have hpos : 1 ≤ (firstFrame s).length := by
      cases ha : firstFrame s with
      | nil => simp [ha] at he
      | cons _ _ => simp
    simp only [List.length_append, length_delimit, List.length_tail, List.length_cons]
    omega

private theorem stepRev_iterate : ∀ (k : ℕ) (a acc : List Bool), a.length ≤ k →
    stepRev^[k] (delimit a ++ acc) = delimit [] ++ (a.reverse ++ acc) := by
  intro k
  induction k with
  | zero =>
    intro a acc ha
    rw [List.eq_nil_of_length_eq_zero (by omega : a.length = 0)]
    simp
  | succ k ih =>
    intro a acc ha
    rw [Function.iterate_succ_apply]
    cases a with
    | nil =>
      have hs : stepRev (delimit [] ++ acc) = delimit [] ++ acc := by
        simp [stepRev]
      rw [hs]
      simpa using ih [] acc (by simp)
    | cons b a =>
      have hs : stepRev (delimit (b :: a) ++ acc) = delimit a ++ (b :: acc) := by
        simp [stepRev]
      rw [hs, ih a (b :: acc) (by simp at ha; omega)]
      simp

private theorem polyStepRev : IsPolyTime stepRev := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  exact polyIte (hF.comp polyIsEmpty) (polyPack (polyConst []) hA)
    (polyPack (hF.comp polyTail) (polyAppend ((polyHead hF).comp isPolyTime_singleton) hA))

-- Reversing a raw bit string is polynomial-time.
theorem polyReverse : IsPolyTime (List.reverse : List Bool → List Bool) := by
  have hinit : IsPolyTime fun x : List Bool => delimit x ++ [] :=
    polyPack polyId (polyConst [])
  have hiter := IsPolyTime.iterate polyStepRev 3 fun t => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := length_stepRev t
    omega
  have h := (hinit.comp hiter).comp polyAfterFrame
  refine Eq.mp (congrArg IsPolyTime (funext fun x => ?_)) h
  simp only [Function.comp_apply]
  rw [stepRev_iterate]
  · simp
  · rw [length_bitEncode_bits]
    simp only [List.append_nil, length_delimit]
    omega

private def dropFalseStep : Bool → Bool → Bool × List Bool
  | false, false => (false, [])
  | false, true => (true, [true])
  | true, b => (true, [b])

private def dropLeadingFalse : List Bool → List Bool :=
  scan dropFalseStep (fun _ => []) false

private theorem polyDropLeadingFalse : IsPolyTime dropLeadingFalse :=
  polyScan dropFalseStep (fun _ => []) false

private theorem scan_dropFalse_true (x : List Bool) :
    scan dropFalseStep (fun _ => []) true x = x := by
  induction x with
  | nil => rfl
  | cons b x ih => simp [scan, dropFalseStep, ih]

private theorem dropLeadingFalse_eq (x : List Bool) :
    dropLeadingFalse x = x.dropWhile (!·) := by
  induction x with
  | nil => rfl
  | cons b x ih =>
    cases b with
    | false => simpa [dropLeadingFalse, scan, dropFalseStep] using ih
    | true => simp [dropLeadingFalse, scan, dropFalseStep, scan_dropFalse_true]

private theorem polyEncodeBitsVal : IsPolyTime fun x : List Bool => encodeNat (bitsVal x) := by
  have h := (polyReverse.comp polyDropLeadingFalse).comp polyReverse
  refine Eq.mp (congrArg IsPolyTime (funext fun x => ?_)) h
  simp only [Function.comp_apply, dropLeadingFalse_eq, encodeNat_bitsVal_rev]

/-! ### Binary addition on raw bit strings -/

private def incBits : Bool → List Bool → List Bool
  | false, l => l
  | true, [] => [true]
  | true, b :: l => (!b) :: incBits b l

private def addBits : Bool → List Bool → List Bool → List Bool
  | c, [], b => incBits c b
  | c, a :: as, [] => incBits c (a :: as)
  | c, a :: as, b :: bs =>
      xor (xor a b) c :: addBits ((a && b) || (a && c) || (b && c)) as bs

private theorem addBits_nil_right (c : Bool) (a : List Bool) :
    addBits c a [] = incBits c a := by
  cases a <;> rfl

private theorem addBits_step (c : Bool) (a b : List Bool)
    (h : !(a.isEmpty && b.isEmpty && !c)) :
    addBits c a b =
      xor (xor (a.headD false) (b.headD false)) c ::
        addBits ((a.headD false && b.headD false) || (a.headD false && c) ||
          (b.headD false && c)) a.tail b.tail := by
  cases a with
  | nil =>
    cases b with
    | nil =>
      cases c with
      | false => simp at h
      | true => rfl
    | cons y ys =>
      cases c <;> cases y <;> simp [addBits, incBits]
  | cons x xs =>
    cases b with
    | nil =>
      cases c <;> cases x <;> simp [addBits, incBits, addBits_nil_right]
    | cons y ys =>
      simp [addBits]

private theorem bitsVal_incBits (c : Bool) (l : List Bool) :
    bitsVal (incBits c l) = bitsVal l + c.toNat := by
  induction l generalizing c with
  | nil => cases c <;> rfl
  | cons b l ih =>
    cases c with
    | false => simp [incBits]
    | true =>
      simp only [incBits, bitsVal_cons, ih]
      cases b <;> simp <;> omega

private theorem bitsVal_addBits (c : Bool) (a b : List Bool) :
    bitsVal (addBits c a b) = bitsVal a + bitsVal b + c.toNat := by
  induction a generalizing c b with
  | nil =>
    simp only [addBits, bitsVal_incBits, bitsVal_nil, zero_add]
  | cons x xs ih =>
    cases b with
    | nil =>
      simp only [addBits, bitsVal_incBits, bitsVal_nil, add_zero]
    | cons y ys =>
      simp only [addBits, bitsVal_cons, ih]
      cases x <;> cases y <;> cases c <;> simp <;> omega

private theorem length_incBits_bounds (c : Bool) (l : List Bool) :
    l.length ≤ (incBits c l).length ∧ (incBits c l).length ≤ l.length + 1 := by
  induction l generalizing c with
  | nil => cases c <;> simp [incBits]
  | cons b l ih =>
    cases c with
    | false => simp [incBits]
    | true =>
      have ⟨h1, h2⟩ := ih b
      simp only [incBits, List.length_cons]
      omega

private theorem length_addBits_bounds (c : Bool) (a b : List Bool) :
    max a.length b.length ≤ (addBits c a b).length ∧
      (addBits c a b).length ≤ max a.length b.length + 1 := by
  induction a generalizing c b with
  | nil => simpa [addBits] using length_incBits_bounds c b
  | cons x xs ih =>
    cases b with
    | nil => simpa [addBits] using length_incBits_bounds c (x :: xs)
    | cons y ys =>
      have ⟨h1, h2⟩ := ih ((x && y) || (x && c) || (y && c)) ys
      simp only [addBits, List.length_cons]
      omega

private def stepAdd (s : List Bool) : List Bool :=
  let a := firstFrame s
  let b := firstFrame (afterFrame s)
  let c := (firstFrame (afterFrame (afterFrame s))).headD false
  let acc := afterFrame (afterFrame (afterFrame s))
  if a.isEmpty && b.isEmpty && !c then
    delimit [] ++ (delimit [] ++ (delimit [false] ++ acc))
  else
    let ba := a.headD false
    let bb := b.headD false
    let bit := xor (xor ba bb) c
    let c' := (ba && bb) || (ba && c) || (bb && c)
    delimit a.tail ++ (delimit b.tail ++ (delimit [c'] ++ (bit :: acc)))

private theorem length_stepAdd (s : List Bool) : (stepAdd s).length ≤ s.length + 6 := by
  have h1 := length_frames s
  have h2 := length_frames (afterFrame s)
  have h3 := length_frames (afterFrame (afterFrame s))
  simp only [stepAdd]
  split_ifs
  · simp only [List.length_append, length_delimit, List.length_nil, List.length_cons]
    omega
  · simp only [List.length_append, length_delimit, List.length_tail, List.length_cons,
      List.length_nil]
    omega

private theorem stepAdd_iterate : ∀ (k : ℕ) (a b : List Bool) (c : Bool) (acc : List Bool),
    max a.length b.length + (if a.isEmpty && b.isEmpty then c.toNat else 1) ≤ k →
      stepAdd^[k] (delimit a ++ (delimit b ++ (delimit [c] ++ acc))) =
        delimit [] ++ (delimit [] ++ (delimit [false] ++ ((addBits c a b).reverse ++ acc))) := by
  intro k
  induction k with
  | zero =>
    intro a b c acc h
    have ha : a = [] := by cases a <;> simp at h ⊢
    have hb : b = [] := by cases b <;> simp at h ⊢
    subst ha hb
    have hc : c = false := by cases c <;> simp at h ⊢
    subst hc
    simp [addBits, incBits]
  | succ k ih =>
    intro a b c acc h
    rw [Function.iterate_succ_apply]
    cases hdone : (a.isEmpty && b.isEmpty && !c) with
    | true =>
      have ha : a = [] := by cases a <;> simp at hdone ⊢
      have hb : b = [] := by cases b <;> simp at hdone ⊢
      have hc : c = false := by cases c <;> simp at hdone ⊢
      subst ha hb hc
      have hs : stepAdd (delimit [] ++ (delimit [] ++ (delimit [false] ++ acc))) =
          delimit [] ++ (delimit [] ++ (delimit [false] ++ acc)) := by
        simp [stepAdd]
      rw [hs]
      simpa [addBits, incBits] using ih [] [] false acc (by simp)
    | false =>
      have hne : (!(a.isEmpty && b.isEmpty && !c)) = true := by
        rw [hdone]; rfl
      have hs : stepAdd (delimit a ++ (delimit b ++ (delimit [c] ++ acc))) =
          delimit a.tail ++ (delimit b.tail ++
            (delimit [(a.headD false && b.headD false) || (a.headD false && c) ||
              (b.headD false && c)] ++
              (xor (xor (a.headD false) (b.headD false)) c :: acc))) := by
        simp only [stepAdd, firstFrame_delimit, afterFrame_delimit, List.headD_cons, hdone,
          Bool.false_eq_true, ite_false]
      rw [hs]
      have hle : max a.tail.length b.tail.length +
          (if a.tail.isEmpty && b.tail.isEmpty then
            ((a.headD false && b.headD false) || (a.headD false && c) ||
              (b.headD false && c)).toNat else 1) ≤ k := by
        have hbt : ∀ u : Bool, u.toNat ≤ 1 := fun u => by cases u <;> decide
        have hc' := hbt ((a.headD false && b.headD false) || (a.headD false && c) ||
          (b.headD false && c))
        have hite : (if a.tail.isEmpty && b.tail.isEmpty then
            ((a.headD false && b.headD false) || (a.headD false && c) ||
              (b.headD false && c)).toNat else 1) ≤ 1 := by
          split_ifs <;> omega
        cases a with
        | nil =>
          cases b with
          | nil =>
            cases c with
            | false => simp at hdone
            | true => simp
          | cons y ys =>
            simp only [List.isEmpty_nil, List.isEmpty_cons, Bool.and_false, Bool.false_eq_true,
              ite_false, List.length_nil, List.length_cons, Nat.zero_max, List.tail_nil,
              List.tail_cons] at h hite ⊢
            omega
        | cons x xs =>
          cases b with
          | nil =>
            simp only [List.isEmpty_cons, Bool.false_and, Bool.false_eq_true, ite_false,
              List.length_cons, List.length_nil, Nat.max_zero, List.tail_cons, List.tail_nil]
              at h hite ⊢
            omega
          | cons y ys =>
            simp only [List.isEmpty_cons, Bool.false_and, Bool.false_eq_true, ite_false,
              List.length_cons, List.tail_cons] at h hite ⊢
            omega
      rw [ih _ _ _ _ hle, addBits_step c a b hne]
      simp

private theorem polyStepAdd : IsPolyTime stepAdd := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hb := hA.comp hF
  have hc := polyHead ((hA.comp hA).comp hF)
  have hacc := (hA.comp hA).comp hA
  have hdone := combine Bool.and (combine Bool.and (hF.comp polyIsEmpty) (hb.comp polyIsEmpty))
    (polyNotB hc)
  have hba := polyHead hF
  have hbb := polyHead hb
  have hbit := combine xor (combine xor hba hbb) hc
  have hc' := combine Bool.or (combine Bool.or (combine Bool.and hba hbb) (combine Bool.and hba hc))
    (combine Bool.and hbb hc)
  exact polyIte hdone
    (polyPack (polyConst []) (polyPack (polyConst []) (polyPack (polyConst [false]) hacc)))
    (polyPack (hF.comp polyTail) (polyPack (hb.comp polyTail)
      (polyPack (hc'.comp isPolyTime_singleton)
        (polyAppend (hbit.comp isPolyTime_singleton) hacc))))

private theorem polyAddBitsRaw :
    IsPolyTime fun s => addBits false (firstFrame s) (afterFrame s) := by
  have hinit : IsPolyTime fun s =>
      delimit (firstFrame s) ++ (delimit (afterFrame s) ++ (delimit [false] ++ [])) :=
    polyPack polyFirstFrame (polyPack polyAfterFrame (polyPack (polyConst [false]) (polyConst [])))
  have hiter := IsPolyTime.iterate polyStepAdd 18 fun t => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := length_stepAdd t
    omega
  have h := (((hinit.comp hiter).comp polyAfterFrame).comp polyAfterFrame).comp
    (polyAfterFrame.comp polyReverse)
  refine Eq.mp (congrArg IsPolyTime (funext fun s => ?_)) h
  simp only [Function.comp_apply]
  rw [stepAdd_iterate]
  · simp
  · rw [length_bitEncode_bits]
    simp only [List.length_append, length_delimit, List.length_cons, List.length_nil,
      Bool.toNat_false]
    split_ifs <;> omega

-- Canonical binary sum of two raw natural-number payloads.
def addRaw (a b : List Bool) : List Bool :=
  encodeNat (decodeNat a + decodeNat b)

-- Decoding `addRaw` returns the sum of the decoded naturals.
theorem decodeNat_addRaw (a b : List Bool) :
    decodeNat (addRaw a b) = decodeNat a + decodeNat b :=
  decode_encodeNat _

-- Raw binary addition on polynomial-time arguments is polynomial-time.
theorem polyAdd {f g : List Bool → List Bool} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime fun s => addRaw (f s) (g s) := by
  have h := ((polyPack (hf.comp isPolyTime_normalizeNat)
    (hg.comp isPolyTime_normalizeNat)).comp polyAddBitsRaw).comp polyEncodeBitsVal
  refine Eq.mp (congrArg IsPolyTime (funext fun s => ?_)) h
  simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit, bitsVal_addBits,
    Bool.toNat_false, Nat.add_zero, normalizeNat_eq_encode_decode, bitsVal_encodeNat, addRaw]

/-! ### Binary multiplication on raw bit strings -/

private def zerosLike : List Bool → List Bool :=
  scan (fun (_ : Unit) (_ : Bool) => ((), [false])) (fun _ => [false]) ()

private theorem zerosLike_eq (a : List Bool) :
    zerosLike a = List.replicate (a.length + 1) false := by
  induction a with
  | nil => rfl
  | cons _ a ih => simpa [zerosLike, scan, List.replicate_succ] using ih

private theorem polyZerosLike : IsPolyTime zerosLike :=
  polyScan _ _ _

private def stepMul (s : List Bool) : List Bool :=
  let b := firstFrame s
  let a := firstFrame (afterFrame s)
  let acc := afterFrame (afterFrame s)
  if b.isEmpty then delimit [] ++ (delimit a ++ acc)
  else if decide (a.length ≤ acc.length) then
    let d := false :: acc
    let acc' := if b.headD false then addBits false a d else d
    delimit b.tail ++ (delimit a ++ acc')
  else s

private theorem length_stepMul (s : List Bool) : (stepMul s).length ≤ s.length + 4 := by
  have h1 := length_frames s
  have h2 := length_frames (afterFrame s)
  simp only [stepMul]
  by_cases he : (firstFrame s).isEmpty = true
  · simp only [he, ite_true, List.length_append, length_delimit, List.length_nil]
    omega
  · simp only [he]
    by_cases hle : (firstFrame (afterFrame s)).length ≤ (afterFrame (afterFrame s)).length
    · simp only [hle, decide_true, ite_true]
      have hadd := (length_addBits_bounds false (firstFrame (afterFrame s))
        (false :: afterFrame (afterFrame s))).2
      simp only [List.length_cons] at hadd
      cases (firstFrame s).headD false <;>
        simp only [Bool.false_eq_true, ite_false, ite_true, List.length_append, length_delimit,
          List.length_tail, List.length_cons] <;> omega
    · simp only [hle, decide_false, Bool.false_eq_true, ite_false]
      omega

private theorem polyStepMul : IsPolyTime stepMul := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have ha := hA.comp hF
  have hacc := hA.comp hA
  have hlen : IsPolyTime fun s =>
      decide ((firstFrame (afterFrame s)).length ≤ (afterFrame (afterFrame s)).length) :=
    (polyPair hacc ha).comp polyLengthLe
  have hd : IsPolyTime fun s => false :: afterFrame (afterFrame s) :=
    polyAppend (polyConst [false]) hacc
  have hadd : IsPolyTime fun s =>
      addBits false (firstFrame (afterFrame s)) (false :: afterFrame (afterFrame s)) := by
    have h := (polyPack ha hd).comp polyAddBitsRaw
    refine Eq.mp (congrArg IsPolyTime (funext fun s => ?_)) h
    simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit]
  have hacc' := polyIte (polyHead hF) hadd hd
  exact polyIte (hF.comp polyIsEmpty)
    (polyPack (polyConst []) (polyPack ha hacc))
    (polyIte hlen (polyPack (hF.comp polyTail) (polyPack ha hacc')) polyId)

private theorem stepMul_iterate : ∀ (k : ℕ) (b a acc : List Bool),
    b.length ≤ k → a.length ≤ acc.length →
      ∃ r, stepMul^[k] (delimit b ++ (delimit a ++ acc)) = delimit [] ++ (delimit a ++ r) ∧
        bitsVal r = bitsVal acc * 2 ^ b.length + bitsVal b.reverse * bitsVal a := by
  intro k
  induction k with
  | zero =>
    intro b a acc hb _
    have hb0 : b = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hb0
    exact ⟨acc, by simp, by simp [bitsVal_nil]⟩
  | succ k ih =>
    intro b a acc hb hlen
    rw [Function.iterate_succ_apply]
    cases b with
    | nil =>
      have hs : stepMul (delimit [] ++ (delimit a ++ acc)) =
          delimit [] ++ (delimit a ++ acc) := by
        simp [stepMul]
      rw [hs]
      obtain ⟨r, hr, hval⟩ := ih [] a acc (by simp) hlen
      exact ⟨r, hr, by simpa using hval⟩
    | cons bit b =>
      let d := false :: acc
      let acc' := if bit then addBits false a d else d
      have hs : stepMul (delimit (bit :: b) ++ (delimit a ++ acc)) =
          delimit b ++ (delimit a ++ acc') := by
        simp [stepMul, hlen, d, acc']
      have hlen' : a.length ≤ acc'.length := by
        cases bit with
        | false => simp [acc', d]; omega
        | true =>
          have h1 := (length_addBits_bounds false a d).1
          simp only [acc', ite_true, d, List.length_cons] at h1 ⊢
          omega
      have hval' : bitsVal acc' = 2 * bitsVal acc + bit.toNat * bitsVal a := by
        cases bit with
        | false =>
          simp only [acc', Bool.false_eq_true, ite_false, d, bitsVal_cons, Bool.toNat_false,
            zero_add, zero_mul, add_zero]
        | true =>
          simp only [acc', ite_true, bitsVal_addBits, Bool.toNat_false, Nat.add_zero, d,
            bitsVal_cons, zero_add, Bool.toNat_true, one_mul]
          omega
      have hrev : bitsVal (bit :: b).reverse = bit.toNat * 2 ^ b.length + bitsVal b.reverse := by
        rw [List.reverse_cons, bitsVal_append, List.length_reverse, bitsVal_cons, bitsVal_nil]
        ring
      rw [hs]
      obtain ⟨r, hr, hvr⟩ := ih b a acc' (by simp at hb; omega) hlen'
      refine ⟨r, hr, ?_⟩
      rw [hvr, hval', hrev]
      simp only [List.length_cons, pow_succ]
      ring

-- Canonical binary product of two raw natural-number payloads.
def mulRaw (a b : List Bool) : List Bool :=
  encodeNat (decodeNat a * decodeNat b)

-- Decoding `mulRaw` returns the product of the decoded naturals.
theorem decodeNat_mulRaw (a b : List Bool) :
    decodeNat (mulRaw a b) = decodeNat a * decodeNat b :=
  decode_encodeNat _

private theorem polyMulRaw :
    IsPolyTime fun s => mulRaw (firstFrame s) (afterFrame s) := by
  have hna := polyFirstFrame.comp isPolyTime_normalizeNat
  have hnb := (polyAfterFrame.comp isPolyTime_normalizeNat).comp polyReverse
  have hinit := polyPack hnb (polyPack hna (hna.comp polyZerosLike))
  have hiter := IsPolyTime.iterate polyStepMul 12 fun t => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := length_stepMul t
    omega
  have h := (((hinit.comp hiter).comp polyAfterFrame).comp polyAfterFrame).comp polyEncodeBitsVal
  refine Eq.mp (congrArg IsPolyTime (funext fun s => ?_)) h
  simp only [Function.comp_apply]
  set na := normalizeNat (firstFrame s)
  set nb := normalizeNat (afterFrame s)
  have hlen : na.length ≤ (zerosLike na).length := by
    rw [zerosLike_eq, List.length_replicate]
    omega
  have hk : nb.reverse.length ≤
      (bitEncode (delimit nb.reverse ++ (delimit na ++ zerosLike na))).length + 1 := by
    rw [length_bitEncode_bits]
    simp only [List.length_append, length_delimit]
    omega
  obtain ⟨r, hr, hval⟩ := stepMul_iterate _ nb.reverse na (zerosLike na) hk hlen
  have hzero : bitsVal (zerosLike na) = 0 := by
    rw [zerosLike_eq]
    exact bitsVal_eq_zero fun _ hb => (List.mem_replicate.mp hb).2
  rw [hr, afterFrame_delimit, afterFrame_delimit, hval, hzero, zero_mul, zero_add,
    List.reverse_reverse]
  simp only [na, nb, normalizeNat_eq_encode_decode, bitsVal_encodeNat, mul_comm, mulRaw]

-- Raw binary multiplication on polynomial-time arguments is polynomial-time.
theorem polyMul {f g : List Bool → List Bool} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime fun s => mulRaw (f s) (g s) := by
  have h := (polyPack hf hg).comp polyMulRaw
  refine Eq.mp (congrArg IsPolyTime (funext fun s => ?_)) h
  simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit]

/-! ### Suffix iteration and last frame -/

-- Recursive check of `P c` on every element paired with the encoded tail after it.
def suffixCheck (P : List Bool → List Bool → List Bool → Bool) (c : List Bool) :
    List (List Bool) → Bool
  | [] => true
  | b :: bs => P c b ((bs.map delimit).flatten) && suffixCheck P c bs

-- Check `P c` on every frame payload paired with the raw suffix of remaining frames.
def allSuffixes (P : List Bool → List Bool → List Bool → Bool) (c xs : List Bool) : Bool :=
  match undelimitBlocks xs with
  | some bs => suffixCheck P c bs
  | none => false

private def stepSuf (P : List Bool → List Bool → List Bool → Bool) (s : List Bool) : List Bool :=
  let v := s.headD false
  let c := firstFrame s.tail
  let xs := afterFrame s.tail
  if xs.isEmpty then [v] ++ (delimit c ++ [])
  else [v && P c (firstFrame xs) (afterFrame xs)] ++ (delimit c ++ afterFrame xs)

private theorem length_stepSuf (P : List Bool → List Bool → List Bool → Bool) (s : List Bool) :
    (stepSuf P s).length ≤ s.length + 2 := by
  have h1 := length_frames s.tail
  have h2 := length_afterFrame_le (afterFrame s.tail)
  have ht : s.tail.length ≤ s.length := by simp
  simp only [stepSuf]
  split_ifs <;>
    simp only [List.length_append, List.length_cons, List.length_nil, length_delimit] <;> omega

private theorem frames_cons_isEmpty (b : List Bool) (bs : List (List Bool)) :
    (((b :: bs).map delimit).flatten).isEmpty = false := by
  cases b <;> rfl

private theorem stepSuf_iterate (P : List Bool → List Bool → List Bool → Bool) (c : List Bool) :
    ∀ (k : ℕ) (v : Bool) (bs : List (List Bool)), bs.length ≤ k →
      (stepSuf P)^[k] ([v] ++ (delimit c ++ (bs.map delimit).flatten)) =
        [v && suffixCheck P c bs] ++ (delimit c ++ []) := by
  intro k
  induction k with
  | zero =>
    intro v bs h
    have hbs : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hbs
    simp [suffixCheck]
  | succ k ih =>
    intro v bs h
    rw [Function.iterate_succ_apply]
    cases bs with
    | nil =>
      have hs : stepSuf P ([v] ++ (delimit c ++ [])) = [v] ++ (delimit c ++ []) := by
        simp only [stepSuf, List.singleton_append, List.headD_cons, List.tail_cons,
          firstFrame_delimit, afterFrame_delimit, List.isEmpty_nil, ite_true]
      rw [List.map_nil, List.flatten_nil, hs]
      simpa [suffixCheck] using ih v [] (by simp)
    | cons b bs =>
      have hne : (delimit b ++ (bs.map delimit).flatten).isEmpty = false := by
        simpa [List.map_cons, List.flatten_cons] using frames_cons_isEmpty b bs
      have hs : stepSuf P ([v] ++ (delimit c ++ ((b :: bs).map delimit).flatten)) =
          [v && P c b ((bs.map delimit).flatten)] ++ (delimit c ++ (bs.map delimit).flatten) := by
        simp only [stepSuf, List.singleton_append, List.headD_cons, List.tail_cons,
          firstFrame_delimit, afterFrame_delimit, List.map_cons, List.flatten_cons, hne,
          Bool.false_eq_true, ite_false]
      rw [hs, ih _ bs (by simp at h; omega)]
      simp [suffixCheck, Bool.and_assoc]

private theorem polyStepSuf {P : List Bool → List Bool → List Bool → Bool}
    (hP : IsPolyTime fun s => P (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s))) : IsPolyTime (stepSuf P) := by
  have hv := polyHead polyId
  have hc := polyTail.comp polyFirstFrame
  have hxs := polyTail.comp polyAfterFrame
  have hcall : IsPolyTime fun (s : List Bool) => P (firstFrame s.tail)
      (firstFrame (afterFrame s.tail)) (afterFrame (afterFrame s.tail)) := by
    have h := (polyPack hc hxs).comp hP
    refine Eq.mp (congrArg IsPolyTime (funext fun s => ?_)) h
    simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit]
  exact polyIte (hxs.comp polyIsEmpty)
    (polyAppend (hv.comp isPolyTime_singleton) (polyPack hc (polyConst [])))
    (polyAppend ((combine Bool.and hv hcall).comp isPolyTime_singleton)
      (polyPack hc (hxs.comp polyAfterFrame)))

private theorem polyAllSuffixesRaw {P : List Bool → List Bool → List Bool → Bool}
    (hP : IsPolyTime fun s => P (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s))) :
    IsPolyTime fun s => allSuffixes P (firstFrame s) (afterFrame s) := by
  have hinit : IsPolyTime fun s => [true] ++ (delimit (firstFrame s) ++ afterFrame s) :=
    polyAppend (polyConst [true]) (polyPack polyFirstFrame polyAfterFrame)
  have hiter := IsPolyTime.iterate (polyStepSuf hP) 6 fun t => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := length_stepSuf P t
    omega
  have hrun := polyHead (hinit.comp hiter)
  have hgood := combine Bool.and (polyAfterFrame.comp polyUndelimitBlocksIsSome) hrun
  convert hgood using 2 with s
  simp only [allSuffixes, Function.comp_apply]
  cases hx : undelimitBlocks (afterFrame s) with
  | none => simp
  | some bs =>
    have heq := Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hx
    have hlen := Cslib.Complexity.PolynomialEncoding.blocks_length_le hx
    simp only [Option.isSome_some, Bool.true_and]
    rw [heq, stepSuf_iterate]
    · simp
    · rw [length_bitEncode_bits, ← heq]
      simp only [List.length_append, List.length_cons, List.length_nil, length_delimit]
      omega

-- Checking `P` on every frame and its remaining suffix is polynomial-time.
theorem polyAllSuffixes {P : List Bool → List Bool → List Bool → Bool}
    (hP : IsPolyTime fun s => P (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)))
    {c xs : List Bool → List Bool} (hc : IsPolyTime c) (hxs : IsPolyTime xs) :
    IsPolyTime fun s => allSuffixes P (c s) (xs s) := by
  have h := (polyPack hc hxs).comp (polyAllSuffixesRaw hP)
  refine Eq.mp (congrArg IsPolyTime (funext fun s => ?_)) h
  simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit]

-- Recursive check of `Q` on every element of a decoded list paired with its tail.
def listSuffixCheck {α : Type} (Q : α → List α → Bool) : List α → Bool
  | [] => true
  | a :: as => Q a as && listSuffixCheck Q as

-- Indexed characterization of `listSuffixCheck`.
theorem listSuffixCheck_eq_true_iff {α : Type} {Q : α → List α → Bool} :
    ∀ as : List α, listSuffixCheck Q as = true ↔
      ∀ (i : ℕ) (hi : i < as.length), Q as[i] (as.drop (i + 1)) = true
  | [] => by simp [listSuffixCheck]
  | a :: as => by
    simp only [listSuffixCheck, Bool.and_eq_true, listSuffixCheck_eq_true_iff as]
    constructor
    · rintro ⟨ha, hrec⟩ i hi
      cases i with
      | zero => exact ha
      | succ i => exact hrec i (by simpa using hi)
    · intro h
      exact ⟨h 0 (by simp), fun i hi => h (i + 1) (by simpa using hi)⟩

-- Evaluating `allSuffixes` on an encoded list matches `listSuffixCheck` on the decoded list.
theorem allSuffixes_decode {α : Type} [BitstringEncoding α]
    {P : List Bool → List Bool → List Bool → Bool} {Q : α → List α → Bool}
    {c x : List Bool} {as : List α} (h : bitDecode (α := List α) x = some as)
    (hPQ : ∀ b r a rs, bitDecode (α := α) b = some a → bitDecode (α := List α) r = some rs →
      P c b r = Q a rs) :
    allSuffixes P c x = listSuffixCheck Q as := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some as at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  have hfa := List.mapM_eq_some_iff_forall₂.mp hm
  simp only [allSuffixes, hb]
  clear h hb hm
  induction hfa with
  | nil => rfl
  | @cons b a bs as hba hrest ih =>
    have hdec : bitDecode (α := List α) ((bs.map delimit).flatten) = some as := by
      change (undelimitBlocks ((bs.map delimit).flatten)).bind (List.mapM bitDecode) = some as
      rw [undelimitBlocks_flatten_delimit, Option.bind_some]
      exact List.mapM_eq_some_iff_forall₂.mpr hrest
    simp [suffixCheck, listSuffixCheck, hPQ _ _ _ _ hba hdec, ih]

private def stepLast (s : List Bool) : List Bool :=
  if (afterFrame s).isEmpty then s else afterFrame s

private theorem length_stepLast (s : List Bool) : (stepLast s).length ≤ s.length := by
  simp only [stepLast]
  split_ifs
  · exact le_rfl
  · exact length_afterFrame_le s

private theorem polyStepLast : IsPolyTime stepLast :=
  polyIte (polyAfterFrame.comp polyIsEmpty) polyId polyAfterFrame

private theorem stepLast_iterate : ∀ (k : ℕ) (b : List Bool) (bs : List (List Bool)),
    bs.length ≤ k →
      stepLast^[k] (((b :: bs).map delimit).flatten) =
        delimit ((b :: bs).getLast (List.cons_ne_nil b bs)) := by
  intro k
  induction k with
  | zero =>
    intro b bs h
    have hbs : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hbs
    simp
  | succ k ih =>
    intro b bs h
    rw [Function.iterate_succ_apply]
    cases bs with
    | nil =>
      have hs : stepLast (delimit b) = delimit b := by
        have ha : afterFrame (delimit b) = [] := by
          simpa using afterFrame_delimit b []
        simp [stepLast, ha]
      simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
        List.append_nil, hs]
      simpa using ih b [] (by simp)
    | cons b' bs =>
      have hne : (delimit b' ++ (bs.map delimit).flatten).isEmpty = false := by
        simpa [List.map_cons, List.flatten_cons] using frames_cons_isEmpty b' bs
      have hs : stepLast (((b :: b' :: bs).map delimit).flatten) =
          (((b' :: bs).map delimit).flatten) := by
        simp only [List.map_cons, List.flatten_cons, stepLast, afterFrame_delimit, hne,
          Bool.false_eq_true, ite_false]
      rw [hs, ih b' bs (by simp at h; omega)]
      simp

-- Payload of the last frame of a raw list of self-delimiting frames, or `[]` if empty or invalid.
-- Not a validity check: `[]` is returned for empty input, for malformed frame sequences, and for a
-- valid nonempty list whose final frame has empty payload (such as `[0]` encoded as `delimit []`).
-- Callers must establish `bitDecode` validity and nonemptiness separately before applying
-- `lastFrame_decode`.
def lastFrame (x : List Bool) : List Bool :=
  match undelimitBlocks x with
  | some bs => bs.getLastD []
  | none => []

-- Extracting the last frame payload is polynomial-time.
theorem polyLastFrame : IsPolyTime lastFrame := by
  have hiter := IsPolyTime.iterate polyStepLast 0 fun t => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := length_stepLast t
    omega
  have h := polyIte polyUndelimitBlocksIsSome (hiter.comp polyFirstFrame) (polyConst [])
  refine Eq.mp (congrArg IsPolyTime (funext fun x => ?_)) h
  simp only [lastFrame, Function.comp_apply]
  cases hx : undelimitBlocks x with
  | none => simp
  | some bs =>
    simp only [Option.isSome_some, ite_true]
    have heq := Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hx
    have hlen := Cslib.Complexity.PolynomialEncoding.blocks_length_le hx
    cases bs with
    | nil =>
      simp only [List.map_nil, List.flatten_nil] at heq
      subst heq
      have hfix : stepLast [] = [] := by simp [stepLast]
      rw [Function.iterate_fixed hfix]
      rfl
    | cons b bs =>
      have hstep : stepLast^[(bitEncode x).length + 1] x =
          delimit ((b :: bs).getLast (List.cons_ne_nil b bs)) := by
        conv_lhs => rw [heq]
        apply stepLast_iterate
        rw [length_bitEncode_bits, ← heq]
        simp only [List.length_cons] at hlen
        omega
      rw [hstep]
      have hfd : firstFrame (delimit ((b :: bs).getLast (List.cons_ne_nil b bs))) =
          (b :: bs).getLast (List.cons_ne_nil b bs) := by
        simpa using firstFrame_delimit ((b :: bs).getLast (List.cons_ne_nil b bs)) []
      rw [hfd, List.getLastD_eq_getLast?]
      simp [List.getLast?_eq_some_getLast (List.cons_ne_nil b bs)]

-- Decoding `lastFrame` of a nonempty encoded list returns its last element.
theorem lastFrame_decode {α : Type} [BitstringEncoding α] {x : List Bool} {as : List α}
    (h : bitDecode (α := List α) x = some as) (hne : as ≠ []) :
    bitDecode (α := α) (lastFrame x) = some (as.getLast hne) := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some as at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  have hfa := List.mapM_eq_some_iff_forall₂.mp hm
  cases hfa with
  | nil => exact (hne rfl).elim
  | @cons b a bs as hba hrest =>
    simp only [lastFrame, hb, List.getLastD_eq_getLast?,
      List.getLast?_eq_some_getLast (List.cons_ne_nil b bs), Option.getD_some]
    have hfa' : List.Forall₂ (fun b a => bitDecode (α := α) b = some a) (b :: bs) (a :: as) :=
      List.Forall₂.cons hba hrest
    have hl : (b :: bs).length = (a :: as).length := hfa'.length_eq
    have hget := (List.forall₂_iff_get.mp hfa').2 ((b :: bs).length - 1) (by simp)
      (by rw [← hl]; simp)
    simpa only [List.getLast_eq_getElem, List.get_eq_getElem, hl] using hget

/-! ### Exact integer coordinates, orientation and crossing on raw bit strings -/

-- Integer coordinates represented by a pair of differences of natural numbers.
def coordOf (p : (ℕ × ℕ) × (ℕ × ℕ)) : ℤ × ℤ :=
  ((p.1.1 : ℤ) - p.1.2, (p.2.1 : ℤ) - p.2.2)

-- Twice the signed area of the triangle `(a, b, c)`: `(b - a) × (c - a)`.
def orientInt (a b c : ℤ × ℤ) : ℤ :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

-- Whether two segments `[a, b]` and `[c, d]` cross properly (orientation-straddling test).
def crossesInt (a b c d : ℤ × ℤ) : Bool :=
  let o1 := orientInt c d a
  let o2 := orientInt c d b
  let o3 := orientInt a b c
  let o4 := orientInt a b d
  ((decide (0 < o1) && decide (o2 < 0)) || (decide (o1 < 0) && decide (0 < o2))) &&
    ((decide (0 < o3) && decide (o4 < 0)) || (decide (o3 < 0) && decide (0 < o4)))

-- Raw coordinate equality on two encoded coordinate pairs `((p₁, q₁), (r₁, s₁))`.
-- Precondition: not a validity check. `firstFrame` and `afterFrame` do not validate frames: a
-- missing sub-frame reads as `[]` (value `0`) and a truncated one as its partial payload (e.g.
-- `firstFrame [true, true] = [true]`, so `coordEqRaw [true, true, true, true] [] = false`, while
-- `coordEqRaw [] [] = true` even though neither `[]` nor `[true, true, true, true]` decodes as a
-- point `((ℕ × ℕ) × (ℕ × ℕ))`). Callers must establish `bitDecode p = some a` and
-- `bitDecode q = some b` before using `coordEqRaw_eq`.
def coordEqRaw (p q : List Bool) : Bool :=
  let px := firstFrame p
  let py := afterFrame p
  let qx := firstFrame q
  let qy := afterFrame q
  decide (decodeNat (addRaw (firstFrame px) (afterFrame qx)) =
      decodeNat (addRaw (afterFrame px) (firstFrame qx))) &&
    decide (decodeNat (addRaw (firstFrame py) (afterFrame qy)) =
      decodeNat (addRaw (afterFrame py) (firstFrame qy)))

-- Correctness of `coordEqRaw` on decoded coordinate pairs.
theorem coordEqRaw_eq {p q : List Bool} {a b : (ℕ × ℕ) × (ℕ × ℕ)}
    (hp : bitDecode p = some a) (hq : bitDecode q = some b) :
    coordEqRaw p q = decide (coordOf a = coordOf b) := by
  obtain ⟨hpx, hpy⟩ := decode_pair_fields hp
  obtain ⟨hqx, hqy⟩ := decode_pair_fields hq
  obtain ⟨hp1, hp2⟩ := decode_pair_fields hpx
  obtain ⟨hp3, hp4⟩ := decode_pair_fields hpy
  obtain ⟨hq1, hq2⟩ := decode_pair_fields hqx
  obtain ⟨hq3, hq4⟩ := decode_pair_fields hqy
  have e1 : decodeNat (firstFrame (firstFrame p)) = a.1.1 := Option.some.inj hp1
  have e2 : decodeNat (afterFrame (firstFrame p)) = a.1.2 := Option.some.inj hp2
  have e3 : decodeNat (firstFrame (afterFrame p)) = a.2.1 := Option.some.inj hp3
  have e4 : decodeNat (afterFrame (afterFrame p)) = a.2.2 := Option.some.inj hp4
  have f1 : decodeNat (firstFrame (firstFrame q)) = b.1.1 := Option.some.inj hq1
  have f2 : decodeNat (afterFrame (firstFrame q)) = b.1.2 := Option.some.inj hq2
  have f3 : decodeNat (firstFrame (afterFrame q)) = b.2.1 := Option.some.inj hq3
  have f4 : decodeNat (afterFrame (afterFrame q)) = b.2.2 := Option.some.inj hq4
  simp only [coordEqRaw, decodeNat_addRaw, e1, e2, e3, e4, f1, f2, f3, f4, coordOf]
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq, Prod.mk.injEq]
  omega

-- Raw coordinate equality on polynomial-time arguments is polynomial-time.
theorem polyCoordEq {f g : List Bool → List Bool} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime fun s => coordEqRaw (f s) (g s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hpx := hf.comp hF
  have hpy := hf.comp hA
  have hqx := hg.comp hF
  have hqy := hg.comp hA
  have h := combine Bool.and
    (polyNatEq (polyAdd (hpx.comp hF) (hqx.comp hA)) (polyAdd (hpx.comp hA) (hqx.comp hF)))
    (polyNatEq (polyAdd (hpy.comp hF) (hqy.comp hA)) (polyAdd (hpy.comp hA) (hqy.comp hF)))
  refine Eq.mp (congrArg IsPolyTime (funext fun s => ?_)) h
  rfl

-- Positive terms of the expanded orientation determinant `(b - a) × (c - a)`.
-- Precondition: not a validity check; callers must establish `bitDecode` of all three points
-- before using the orientation predicates below.
def orientPosSum (a b c : List Bool) : List Bool :=
  let ax := firstFrame a; let ay := afterFrame a
  let bx := firstFrame b; let by_ := afterFrame b
  let cx := firstFrame c; let cy := afterFrame c
  let dxp := addRaw (firstFrame bx) (afterFrame ax)
  let dxm := addRaw (afterFrame bx) (firstFrame ax)
  let dyp := addRaw (firstFrame by_) (afterFrame ay)
  let dym := addRaw (afterFrame by_) (firstFrame ay)
  let exp := addRaw (firstFrame cx) (afterFrame ax)
  let exm := addRaw (afterFrame cx) (firstFrame ax)
  let eyp := addRaw (firstFrame cy) (afterFrame ay)
  let eym := addRaw (afterFrame cy) (firstFrame ay)
  addRaw (addRaw (mulRaw dxp eyp) (mulRaw dxm eym)) (addRaw (mulRaw dyp exm) (mulRaw dym exp))

-- Negative terms of the expanded orientation determinant `(b - a) × (c - a)`.
-- Precondition: not a validity check; callers must establish `bitDecode` of all three points.
def orientNegSum (a b c : List Bool) : List Bool :=
  let ax := firstFrame a; let ay := afterFrame a
  let bx := firstFrame b; let by_ := afterFrame b
  let cx := firstFrame c; let cy := afterFrame c
  let dxp := addRaw (firstFrame bx) (afterFrame ax)
  let dxm := addRaw (afterFrame bx) (firstFrame ax)
  let dyp := addRaw (firstFrame by_) (afterFrame ay)
  let dym := addRaw (afterFrame by_) (firstFrame ay)
  let exp := addRaw (firstFrame cx) (afterFrame ax)
  let exm := addRaw (afterFrame cx) (firstFrame ax)
  let eyp := addRaw (firstFrame cy) (afterFrame ay)
  let eym := addRaw (afterFrame cy) (firstFrame ay)
  addRaw (addRaw (mulRaw dxp eym) (mulRaw dxm eyp)) (addRaw (mulRaw dyp exp) (mulRaw dym exm))

private theorem orientSums_diff {a b c : List Bool} {pa pb pc : (ℕ × ℕ) × (ℕ × ℕ)}
    (ha : bitDecode a = some pa) (hb : bitDecode b = some pb) (hc : bitDecode c = some pc) :
    (decodeNat (orientPosSum a b c) : ℤ) - (decodeNat (orientNegSum a b c) : ℤ) =
      orientInt (coordOf pa) (coordOf pb) (coordOf pc) := by
  obtain ⟨hax, hay⟩ := decode_pair_fields ha
  obtain ⟨hbx, hby⟩ := decode_pair_fields hb
  obtain ⟨hcx, hcy⟩ := decode_pair_fields hc
  obtain ⟨ha1, ha2⟩ := decode_pair_fields hax; obtain ⟨ha3, ha4⟩ := decode_pair_fields hay
  obtain ⟨hb1, hb2⟩ := decode_pair_fields hbx; obtain ⟨hb3, hb4⟩ := decode_pair_fields hby
  obtain ⟨hc1, hc2⟩ := decode_pair_fields hcx; obtain ⟨hc3, hc4⟩ := decode_pair_fields hcy
  have ea1 : decodeNat (firstFrame (firstFrame a)) = pa.1.1 := Option.some.inj ha1
  have ea2 : decodeNat (afterFrame (firstFrame a)) = pa.1.2 := Option.some.inj ha2
  have ea3 : decodeNat (firstFrame (afterFrame a)) = pa.2.1 := Option.some.inj ha3
  have ea4 : decodeNat (afterFrame (afterFrame a)) = pa.2.2 := Option.some.inj ha4
  have eb1 : decodeNat (firstFrame (firstFrame b)) = pb.1.1 := Option.some.inj hb1
  have eb2 : decodeNat (afterFrame (firstFrame b)) = pb.1.2 := Option.some.inj hb2
  have eb3 : decodeNat (firstFrame (afterFrame b)) = pb.2.1 := Option.some.inj hb3
  have eb4 : decodeNat (afterFrame (afterFrame b)) = pb.2.2 := Option.some.inj hb4
  have ec1 : decodeNat (firstFrame (firstFrame c)) = pc.1.1 := Option.some.inj hc1
  have ec2 : decodeNat (afterFrame (firstFrame c)) = pc.1.2 := Option.some.inj hc2
  have ec3 : decodeNat (firstFrame (afterFrame c)) = pc.2.1 := Option.some.inj hc3
  have ec4 : decodeNat (afterFrame (afterFrame c)) = pc.2.2 := Option.some.inj hc4
  simp only [orientPosSum, orientNegSum, decodeNat_addRaw, decodeNat_mulRaw,
    ea1, ea2, ea3, ea4, eb1, eb2, eb3, eb4, ec1, ec2, ec3, ec4, orientInt, coordOf]
  push_cast
  ring

-- `orientPosSum` on polynomial-time arguments is polynomial-time.
theorem polyOrientPosSum {fa fb fc : List Bool → List Bool} (ha : IsPolyTime fa)
    (hb : IsPolyTime fb) (hc : IsPolyTime fc) :
    IsPolyTime fun s => orientPosSum (fa s) (fb s) (fc s) := by
  have hF := polyFirstFrame; have hA := polyAfterFrame
  have hax := ha.comp hF; have hay := ha.comp hA
  have hbx := hb.comp hF; have hby := hb.comp hA
  have hcx := hc.comp hF; have hcy := hc.comp hA
  have hdxp := polyAdd (hbx.comp hF) (hax.comp hA)
  have hdxm := polyAdd (hbx.comp hA) (hax.comp hF)
  have hdyp := polyAdd (hby.comp hF) (hay.comp hA)
  have hdym := polyAdd (hby.comp hA) (hay.comp hF)
  have hexp := polyAdd (hcx.comp hF) (hax.comp hA)
  have hexm := polyAdd (hcx.comp hA) (hax.comp hF)
  have heyp := polyAdd (hcy.comp hF) (hay.comp hA)
  have heym := polyAdd (hcy.comp hA) (hay.comp hF)
  have h := polyAdd (polyAdd (polyMul hdxp heyp) (polyMul hdxm heym))
    (polyAdd (polyMul hdyp hexm) (polyMul hdym hexp))
  refine Eq.mp (congrArg IsPolyTime (funext fun s => ?_)) h
  rfl

-- `orientNegSum` on polynomial-time arguments is polynomial-time.
theorem polyOrientNegSum {fa fb fc : List Bool → List Bool} (ha : IsPolyTime fa)
    (hb : IsPolyTime fb) (hc : IsPolyTime fc) :
    IsPolyTime fun s => orientNegSum (fa s) (fb s) (fc s) := by
  have hF := polyFirstFrame; have hA := polyAfterFrame
  have hax := ha.comp hF; have hay := ha.comp hA
  have hbx := hb.comp hF; have hby := hb.comp hA
  have hcx := hc.comp hF; have hcy := hc.comp hA
  have hdxp := polyAdd (hbx.comp hF) (hax.comp hA)
  have hdxm := polyAdd (hbx.comp hA) (hax.comp hF)
  have hdyp := polyAdd (hby.comp hF) (hay.comp hA)
  have hdym := polyAdd (hby.comp hA) (hay.comp hF)
  have hexp := polyAdd (hcx.comp hF) (hax.comp hA)
  have hexm := polyAdd (hcx.comp hA) (hax.comp hF)
  have heyp := polyAdd (hcy.comp hF) (hay.comp hA)
  have heym := polyAdd (hcy.comp hA) (hay.comp hF)
  have h := polyAdd (polyAdd (polyMul hdxp heym) (polyMul hdxm heyp))
    (polyAdd (polyMul hdyp hexp) (polyMul hdym hexm))
  refine Eq.mp (congrArg IsPolyTime (funext fun s => ?_)) h
  rfl

-- Raw test for `orientInt a b c = 0`.
-- Precondition: not a validity check; callers must establish `bitDecode` on `a`, `b`, and `c`
-- before applying `orientZeroRaw_eq`.
def orientZeroRaw (a b c : List Bool) : Bool :=
  decide (decodeNat (orientPosSum a b c) = decodeNat (orientNegSum a b c))

-- Raw test for `0 < orientInt a b c`.
-- Precondition: not a validity check; callers must establish `bitDecode` on `a`, `b`, and `c`
-- before applying `orientPosRaw_eq`.
def orientPosRaw (a b c : List Bool) : Bool :=
  decide (decodeNat (orientNegSum a b c) < decodeNat (orientPosSum a b c))

-- Raw test for `orientInt a b c < 0`.
-- Precondition: not a validity check; callers must establish `bitDecode` on `a`, `b`, and `c`
-- before applying `orientNegRaw_eq`.
def orientNegRaw (a b c : List Bool) : Bool :=
  decide (decodeNat (orientPosSum a b c) < decodeNat (orientNegSum a b c))

-- Raw strict segment-crossing test for `[a, b]` and `[c, d]`: checks that endpoints strictly
-- straddle each other's supporting lines (`orientInt` signs strictly opposite in both directions).
-- Preconditions: (1) not a validity check; callers must establish `bitDecode` of all four points
-- before applying `crossesRaw_eq`; (2) this tests strict crossing only, not the full permitted
-- intersection condition (`SegmentsMeetAtEndpoints`). Degenerate non-endpoint intersections like a
-- T-junction (one endpoint lying on the interior of the other segment) or collinear overlap return
-- `false`. Callers must independently establish general position (distinct points, no three
-- collinear) to equate `¬ crossesInt` with permitted endpoint-only segment intersections.
def crossesRaw (a b c d : List Bool) : Bool :=
  ((orientPosRaw c d a && orientNegRaw c d b) || (orientNegRaw c d a && orientPosRaw c d b)) &&
    ((orientPosRaw a b c && orientNegRaw a b d) || (orientNegRaw a b c && orientPosRaw a b d))

-- Correctness of `orientZeroRaw` on decoded coordinates.
theorem orientZeroRaw_eq {a b c : List Bool} {pa pb pc : (ℕ × ℕ) × (ℕ × ℕ)}
    (ha : bitDecode a = some pa) (hb : bitDecode b = some pb) (hc : bitDecode c = some pc) :
    orientZeroRaw a b c = decide (orientInt (coordOf pa) (coordOf pb) (coordOf pc) = 0) := by
  have hd := orientSums_diff ha hb hc
  simp only [orientZeroRaw]
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq]
  omega

-- Correctness of `orientPosRaw` on decoded coordinates.
theorem orientPosRaw_eq {a b c : List Bool} {pa pb pc : (ℕ × ℕ) × (ℕ × ℕ)}
    (ha : bitDecode a = some pa) (hb : bitDecode b = some pb) (hc : bitDecode c = some pc) :
    orientPosRaw a b c = decide (0 < orientInt (coordOf pa) (coordOf pb) (coordOf pc)) := by
  have hd := orientSums_diff ha hb hc
  simp only [orientPosRaw]
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq]
  omega

-- Correctness of `orientNegRaw` on decoded coordinates.
theorem orientNegRaw_eq {a b c : List Bool} {pa pb pc : (ℕ × ℕ) × (ℕ × ℕ)}
    (ha : bitDecode a = some pa) (hb : bitDecode b = some pb) (hc : bitDecode c = some pc) :
    orientNegRaw a b c = decide (orientInt (coordOf pa) (coordOf pb) (coordOf pc) < 0) := by
  have hd := orientSums_diff ha hb hc
  simp only [orientNegRaw]
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq]
  omega

-- Correctness of `crossesRaw` on decoded coordinates.
theorem crossesRaw_eq {a b c d : List Bool} {pa pb pc pd : (ℕ × ℕ) × (ℕ × ℕ)}
    (ha : bitDecode a = some pa) (hb : bitDecode b = some pb)
    (hc : bitDecode c = some pc) (hd : bitDecode d = some pd) :
    crossesRaw a b c d = crossesInt (coordOf pa) (coordOf pb) (coordOf pc) (coordOf pd) := by
  simp only [crossesRaw, crossesInt, orientPosRaw_eq hc hd ha, orientNegRaw_eq hc hd ha,
    orientPosRaw_eq hc hd hb, orientNegRaw_eq hc hd hb, orientPosRaw_eq ha hb hc,
    orientNegRaw_eq ha hb hc, orientPosRaw_eq ha hb hd, orientNegRaw_eq ha hb hd]

-- `orientZeroRaw` on polynomial-time arguments is polynomial-time.
theorem polyOrientZero {fa fb fc : List Bool → List Bool} (ha : IsPolyTime fa)
    (hb : IsPolyTime fb) (hc : IsPolyTime fc) :
    IsPolyTime fun s => orientZeroRaw (fa s) (fb s) (fc s) :=
  polyNatEq (polyOrientPosSum ha hb hc) (polyOrientNegSum ha hb hc)

-- `orientPosRaw` on polynomial-time arguments is polynomial-time.
theorem polyOrientPos {fa fb fc : List Bool → List Bool} (ha : IsPolyTime fa)
    (hb : IsPolyTime fb) (hc : IsPolyTime fc) :
    IsPolyTime fun s => orientPosRaw (fa s) (fb s) (fc s) :=
  polyNatLt (polyOrientNegSum ha hb hc) (polyOrientPosSum ha hb hc)

-- `orientNegRaw` on polynomial-time arguments is polynomial-time.
theorem polyOrientNeg {fa fb fc : List Bool → List Bool} (ha : IsPolyTime fa)
    (hb : IsPolyTime fb) (hc : IsPolyTime fc) :
    IsPolyTime fun s => orientNegRaw (fa s) (fb s) (fc s) :=
  polyNatLt (polyOrientPosSum ha hb hc) (polyOrientNegSum ha hb hc)

-- `crossesRaw` on polynomial-time arguments is polynomial-time.
theorem polyCrosses {fa fb fc fd : List Bool → List Bool} (ha : IsPolyTime fa)
    (hb : IsPolyTime fb) (hc : IsPolyTime fc) (hd : IsPolyTime fd) :
    IsPolyTime fun s => crossesRaw (fa s) (fb s) (fc s) (fd s) :=
  combine Bool.and
    (combine Bool.or
      (combine Bool.and (polyOrientPos hc hd ha) (polyOrientNeg hc hd hb))
      (combine Bool.and (polyOrientNeg hc hd ha) (polyOrientPos hc hd hb)))
    (combine Bool.or
      (combine Bool.and (polyOrientPos ha hb hc) (polyOrientNeg ha hb hd))
      (combine Bool.and (polyOrientNeg ha hb hc) (polyOrientPos ha hb hd)))

end MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Internal.RawArith
