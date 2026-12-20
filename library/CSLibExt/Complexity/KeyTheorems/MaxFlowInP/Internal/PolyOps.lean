/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
public import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
public import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.SequencingToMinimizeMaximumCumulativeCostHardness
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumDigits
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# Polynomial-time combinators for bounded loops and natural-number subtraction
-/

public section

namespace MetaMathlibExt.Complexity.KeyTheorems.MaxFlowInP.Internal

open MetaMathlibExt BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse
  (Bits polyConst polyEncode polyLengthLe)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open Cslib.Complexity.FramedCNF (normalizeNat normalizeNat_eq_encode_decode length_normalizeNat_le)
open Cslib.Complexity.FramedCNF.NormalizeMachine (isPolyTime_normalizeNat)
open Cslib.Complexity.Karp.EmitSS (bitsVal_nil bitsVal_cons encodeNat_bitsVal_rev)
open MetaMathlibExt.TM2Recursive (bitsVal bitsVal_encodeNat)
open MetaMathlibExt.Complexity.NPComplete.SequencingToMinimizeMaximumCumulativeCost (polyDrop)

-- Identity on raw bit strings.
theorem polyId : IsPolyTime (fun s : Bits => s) :=
  ⟨Turing.idComputableInPolyTime bitEncode⟩

-- Non-strict comparison of decoded binary naturals.
theorem polyNatLe {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => decide (decodeNat (a s) ≤ decodeNat (b s)) := by
  have h := polyNotB (polyNatLt hb ha)
  convert h using 2 with s
  rw [Bool.eq_iff_iff]
  simp

-- Minimum of two decoded binary naturals, canonically encoded.
theorem polyMinNat {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => encodeNat (min (decodeNat (a s)) (decodeNat (b s))) := by
  have ha' : IsPolyTime fun s => encodeNat (decodeNat (a s)) := by
    simpa only [Function.comp_def, normalizeNat_eq_encode_decode] using
      ha.comp isPolyTime_normalizeNat
  have hb' : IsPolyTime fun s => encodeNat (decodeNat (b s)) := by
    simpa only [Function.comp_def, normalizeNat_eq_encode_decode] using
      hb.comp isPolyTime_normalizeNat
  have h := polyIte (polyNatLe ha hb) ha' hb'
  convert h using 2 with s
  by_cases hle : decodeNat (a s) ≤ decodeNat (b s) <;> simp [hle, Nat.min_def]

/-! ### Bounded fixed-point iteration with a padded capacity frame -/

private def padState (cap st : Bits) : Bits :=
  delimit cap ++ (delimit st ++ cap.drop (delimit st).length)

private theorem length_padState {cap st : Bits} (h : (delimit st).length ≤ cap.length) :
    (padState cap st).length = (delimit cap).length + cap.length := by
  simp only [padState, List.length_append, List.length_drop]
  omega

private def guardedStep (step : Bits → Bits) (s : Bits) : Bits :=
  let cap := firstFrame s
  let st := firstFrame (afterFrame s)
  let nxt := padState cap (step st)
  if decide (nxt.length ≤ s.length) then nxt else s

private theorem length_guardedStep_le (step : Bits → Bits) (s : Bits) :
    (guardedStep step s).length ≤ s.length := by
  simp only [guardedStep]
  split
  · next h => exact of_decide_eq_true h
  · exact le_rfl

private theorem polyGuardedStep {step : Bits → Bits} (hstep : IsPolyTime step) :
    IsPolyTime (guardedStep step) := by
  have hcap := polyFirstFrame
  have hst := polyAfterFrame.comp polyFirstFrame
  have hnextSt := hst.comp hstep
  have hdel := hnextSt.comp polyDelimit
  have hnxt : IsPolyTime fun s => padState (firstFrame s) (step (firstFrame (afterFrame s))) :=
    polyPack hcap (polyAppend hdel (polyDrop hdel hcap))
  exact polyIte ((polyPair polyId hnxt).comp polyLengthLe) hnxt polyId

private theorem guardedStep_iterate (step : Bits → Bits) (cap st : Bits) (k : ℕ)
    (hb : ∀ i ≤ k, (delimit (step^[i] st)).length ≤ cap.length) :
    (guardedStep step)^[k] (padState cap st) = padState cap (step^[k] st) := by
  induction k generalizing st with
  | zero => rfl
  | succ k ih =>
    have h0 : (delimit st).length ≤ cap.length := hb 0 (Nat.zero_le _)
    have h1 : (delimit (step st)).length ≤ cap.length := by
      simpa using hb 1 (Nat.succ_le_succ (Nat.zero_le k))
    have hlen : (padState cap (step st)).length ≤ (padState cap st).length := by
      rw [length_padState h0, length_padState h1]
    have hstep : guardedStep step (padState cap st) = padState cap (step st) := by
      simp only [guardedStep, padState, firstFrame_delimit, afterFrame_delimit]
      exact ite_eq_left (decide_eq_true hlen)
    rw [Function.iterate_succ_apply, hstep, Function.iterate_succ_apply]
    exact ih (step st) fun i hi => by
      have := hb (i + 1) (Nat.succ_le_succ hi)
      rwa [Function.iterate_succ_apply] at this

def boundedIter (step : Bits → Bits) (cap st : Bits) : Bits :=
  let s₀ := padState cap st
  firstFrame (afterFrame ((guardedStep step)^[(bitEncode s₀).length + 1] s₀))

theorem polyBoundedIter {step cap init : Bits → Bits} (hstep : IsPolyTime step)
    (hcap : IsPolyTime cap) (hinit : IsPolyTime init) :
    IsPolyTime fun s => boundedIter step (cap s) (init s) := by
  have hdel := hinit.comp polyDelimit
  have hs0 : IsPolyTime fun s => padState (cap s) (init s) :=
    polyPack hcap (polyAppend hdel (polyDrop hdel hcap))
  have hiter := (polyGuardedStep hstep).iterate 0 fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := length_guardedStep_le step s
    omega
  exact (hs0.comp hiter).comp (polyAfterFrame.comp polyFirstFrame)

theorem boundedIter_fixed (step : Bits → Bits) (cap st : Bits) (T : ℕ)
    (hT : T ≤ cap.length) (hfix : step (step^[T] st) = step^[T] st)
    (hb : ∀ i ≤ T, (delimit (step^[i] st)).length ≤ cap.length) :
    boundedIter step cap st = step^[T] st := by
  have hall : ∀ i, (delimit (step^[i] st)).length ≤ cap.length := by
    intro i
    by_cases hi : i ≤ T
    · exact hb i hi
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show T ≤ i by omega)
      rw [Nat.add_comm, Function.iterate_add_apply, Function.iterate_fixed hfix]
      exact hb T le_rfl
  set k := (bitEncode (padState cap st)).length + 1
  have hkT : T ≤ k := by
    simp only [k, length_bitEncode_bits, padState, List.length_append, length_delimit]
    omega
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hkT
  unfold boundedIter
  change firstFrame (afterFrame ((guardedStep step)^[k] (padState cap st))) = _
  rw [guardedStep_iterate step cap st k (fun i _ => hall i)]
  simp only [padState, firstFrame_delimit, afterFrame_delimit]
  rw [hd, Nat.add_comm, Function.iterate_add_apply, Function.iterate_fixed hfix]

/-! ### Folding over a binary natural range `0, ..., n - 1` -/

def foldNatState (ctx i n acc : Bits) : Bits :=
  delimit ctx ++ (delimit i ++ (delimit n ++ acc))

theorem foldNatState_eq (ctx i n acc : Bits) :
    foldNatState ctx i n acc = delimit ctx ++ (delimit i ++ (delimit n ++ acc)) := by rfl

private def foldNatStep (body : Bits → Bits → Bits → Bits) (s : Bits) : Bits :=
  let ctx := firstFrame s
  let i := firstFrame (afterFrame s)
  let n := firstFrame (afterFrame (afterFrame s))
  let acc := afterFrame (afterFrame (afterFrame s))
  if decide (decodeNat i < decodeNat n) then
    foldNatState ctx (encodeNat (decodeNat i + 1)) n (body ctx i acc)
  else s

def foldNat (body : Bits → Bits → Bits → Bits) (cap ctx n init : Bits) : Bits :=
  afterFrame (afterFrame (afterFrame
    (boundedIter (foldNatStep body) cap (foldNatState ctx [] n init))))

theorem polyFoldNat {body : Bits → Bits → Bits → Bits}
    (hbody : IsPolyTime fun s => body (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)))
    {cap ctx n init : Bits → Bits} (hcap : IsPolyTime cap) (hctx : IsPolyTime ctx)
    (hn : IsPolyTime n) (hinit : IsPolyTime init) :
    IsPolyTime fun s => foldNat body (cap s) (ctx s) (n s) (init s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hctxS := hF
  have hiS := hA.comp hF
  have hnS := (hA.comp hA).comp hF
  have haccS := (hA.comp hA).comp hA
  have hinc : IsPolyTime fun s => encodeNat (decodeNat (firstFrame (afterFrame s)) + 1) := by
    have h := polyEncodeAdd hiS (polyConst [true])
    simpa only [Function.comp_apply, show decodeNat [true] = 1 from rfl] using h
  have hbodyS : IsPolyTime fun s => body (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame (afterFrame s))) := by
    have h := (polyPack hctxS (polyPack hiS haccS)).comp hbody
    simpa only [Function.comp_def, firstFrame_delimit, afterFrame_delimit] using h
  have hstep : IsPolyTime (foldNatStep body) :=
    polyIte (polyNatLt hiS hnS) (polyPack hctxS (polyPack hinc (polyPack hnS hbodyS))) polyId
  have hs0 : IsPolyTime fun s => foldNatState (ctx s) [] (n s) (init s) :=
    polyPack hctx (polyPack (polyConst []) (polyPack hn hinit))
  exact (polyBoundedIter hstep hcap hs0).comp (hA.comp (hA.comp hA))

private theorem foldNatStep_iterate (body : Bits → Bits → Bits → Bits) (ctx n init : Bits)
    (m : ℕ) (hm : m ≤ decodeNat n) :
    (foldNatStep body)^[m] (foldNatState ctx [] n init) =
      foldNatState ctx (encodeNat m) n
        ((List.range m).foldl (fun acc j => body ctx (encodeNat j) acc) init) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih (by omega), List.range_succ, List.foldl_append,
      List.foldl_cons, List.foldl_nil]
    simp only [foldNatStep, foldNatState, firstFrame_delimit, afterFrame_delimit, decode_encodeNat]
    have hlt : m < decodeNat n := by omega
    simp [hlt]

theorem foldNat_spec (body : Bits → Bits → Bits → Bits) (cap ctx n init : Bits)
    (hN : decodeNat n ≤ cap.length)
    (hb : ∀ m ≤ decodeNat n,
      (delimit (foldNatState ctx (encodeNat m) n
        ((List.range m).foldl (fun acc j => body ctx (encodeNat j) acc) init))).length ≤
          cap.length) :
    foldNat body cap ctx n init =
      (List.range (decodeNat n)).foldl (fun acc j => body ctx (encodeNat j) acc) init := by
  have hfix : foldNatStep body ((foldNatStep body)^[decodeNat n] (foldNatState ctx [] n init)) =
      (foldNatStep body)^[decodeNat n] (foldNatState ctx [] n init) := by
    rw [foldNatStep_iterate body ctx n init (decodeNat n) le_rfl]
    simp [foldNatStep, foldNatState]
  have hbd : ∀ i ≤ decodeNat n,
      (delimit ((foldNatStep body)^[i] (foldNatState ctx [] n init))).length ≤ cap.length := by
    intro i hi
    rw [foldNatStep_iterate body ctx n init i hi]
    exact hb i hi
  unfold foldNat
  rw [boundedIter_fixed (foldNatStep body) cap _ (decodeNat n) hN hfix hbd,
    foldNatStep_iterate body ctx n init (decodeNat n) le_rfl]
  simp [foldNatState]

/-! ### Folding over a sequence of self-delimiting frames -/

def foldFramesState (ctx xs acc : Bits) : Bits :=
  delimit ctx ++ (delimit xs ++ acc)

theorem foldFramesState_eq (ctx xs acc : Bits) :
    foldFramesState ctx xs acc = delimit ctx ++ (delimit xs ++ acc) := by rfl

private def foldFramesStep (body : Bits → Bits → Bits → Bits) (s : Bits) : Bits :=
  let ctx := firstFrame s
  let xs := firstFrame (afterFrame s)
  let acc := afterFrame (afterFrame s)
  if xs.isEmpty then s
  else foldFramesState ctx (afterFrame xs) (body ctx (firstFrame xs) acc)

def foldFrames (body : Bits → Bits → Bits → Bits) (cap ctx xs init : Bits) : Bits :=
  afterFrame (afterFrame (boundedIter (foldFramesStep body) cap (foldFramesState ctx xs init)))

theorem polyFoldFrames {body : Bits → Bits → Bits → Bits}
    (hbody : IsPolyTime fun s => body (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)))
    {cap ctx xs init : Bits → Bits} (hcap : IsPolyTime cap) (hctx : IsPolyTime ctx)
    (hxs : IsPolyTime xs) (hinit : IsPolyTime init) :
    IsPolyTime fun s => foldFrames body (cap s) (ctx s) (xs s) (init s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hctxS := hF
  have hxsS := hA.comp hF
  have haccS := hA.comp hA
  have hbodyS : IsPolyTime fun s => body (firstFrame s) (firstFrame (firstFrame (afterFrame s)))
      (afterFrame (afterFrame s)) := by
    have h := (polyPack hctxS (polyPack (hxsS.comp hF) haccS)).comp hbody
    simpa only [Function.comp_def, firstFrame_delimit, afterFrame_delimit] using h
  have hstep : IsPolyTime (foldFramesStep body) :=
    polyIte (hxsS.comp polyIsEmpty) polyId
      (polyPack hctxS (polyPack (hxsS.comp hA) hbodyS))
  have hs0 : IsPolyTime fun s => foldFramesState (ctx s) (xs s) (init s) :=
    polyPack hctx (polyPack hxs hinit)
  exact (polyBoundedIter hstep hcap hs0).comp (hA.comp hA)

private theorem foldFramesStep_iterate (body : Bits → Bits → Bits → Bits) (ctx : Bits)
    (bs : List Bits) (init : Bits) (k : ℕ) (hk : k ≤ bs.length) :
    (foldFramesStep body)^[k] (foldFramesState ctx (bs.map delimit).flatten init) =
      foldFramesState ctx ((bs.drop k).map delimit).flatten
        ((bs.take k).foldl (fun acc b => body ctx b acc) init) := by
  induction k generalizing bs init with
  | zero => simp
  | succ k ih =>
    cases bs with
    | nil => simp at hk
    | cons b bs =>
      have hne : (delimit b ++ (bs.map delimit).flatten).isEmpty = false := by
        cases b <;> simp [delimit]
      have hs : foldFramesStep body (foldFramesState ctx ((b :: bs).map delimit).flatten init) =
          foldFramesState ctx (bs.map delimit).flatten (body ctx b init) := by
        simp only [foldFramesStep, foldFramesState, List.map_cons, List.flatten_cons,
          firstFrame_delimit, afterFrame_delimit, hne, Bool.false_eq_true, ↓reduceIte]
      rw [Function.iterate_succ_apply, hs, ih bs (body ctx b init) (by simpa using hk)]
      simp

theorem foldFrames_spec (body : Bits → Bits → Bits → Bits) (cap ctx : Bits)
    (bs : List Bits) (init : Bits) (hN : bs.length ≤ cap.length)
    (hb : ∀ k ≤ bs.length,
      (delimit (foldFramesState ctx ((bs.drop k).map delimit).flatten
        ((bs.take k).foldl (fun acc b => body ctx b acc) init))).length ≤ cap.length) :
    foldFrames body cap ctx (bs.map delimit).flatten init =
      bs.foldl (fun acc b => body ctx b acc) init := by
  have hfix : foldFramesStep body
      ((foldFramesStep body)^[bs.length] (foldFramesState ctx (bs.map delimit).flatten init)) =
      (foldFramesStep body)^[bs.length] (foldFramesState ctx (bs.map delimit).flatten init) := by
    rw [foldFramesStep_iterate body ctx bs init bs.length le_rfl]
    simp [foldFramesStep, foldFramesState]
  have hbd : ∀ i ≤ bs.length,
      (delimit ((foldFramesStep body)^[i]
        (foldFramesState ctx (bs.map delimit).flatten init))).length ≤ cap.length := by
    intro i hi
    rw [foldFramesStep_iterate body ctx bs init i hi]
    exact hb i hi
  unfold foldFrames
  rw [boundedIter_fixed (foldFramesStep body) cap _ bs.length hN hfix hbd,
    foldFramesStep_iterate body ctx bs init bs.length le_rfl]
  simp [foldFramesState]

/-! ### Binary subtraction of natural numbers -/

private def rawSub : Bits → Bits → Bool → Bits
  | [], _, _ => []
  | x :: ar, br, c =>
    let y := br.headD false
    let d := xor x (xor y c)
    let c' := (!x && (y || c)) || (y && c)
    d :: rawSub ar br.tail c'

private theorem bitsVal_head_tail (l : Bits) :
    bitsVal l = (l.headD false).toNat + 2 * bitsVal l.tail := by
  cases l with
  | nil => rfl
  | cons b l => simp [bitsVal_cons]

private theorem bitsVal_rawSub : ∀ (ar br : Bits) (c : Bool),
    br.length ≤ ar.length → bitsVal br + c.toNat ≤ bitsVal ar →
    bitsVal (rawSub ar br c) = bitsVal ar - (bitsVal br + c.toNat)
  | [], br, c, hlen, hle => by
    obtain rfl : br = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
    cases c <;> simp [rawSub] at hle ⊢
  | x :: ar, br, c, hlen, hle => by
    have hbr := bitsVal_head_tail br
    have hlen' : br.tail.length ≤ ar.length := by
      simp only [List.length_cons, List.length_tail] at hlen ⊢
      omega
    have hbits : ∀ x y c : Bool,
        x.toNat + 2 * ((!x && (y || c)) || (y && c)).toNat =
          y.toNat + c.toNat + (xor x (xor y c)).toNat := by
      decide
    have hbit := hbits x (br.headD false) c
    have hd_le : (xor x (xor (br.headD false) c)).toNat ≤ 1 := by
      cases xor x (xor (br.headD false) c) <;> decide
    have hle' : bitsVal br.tail + ((!x && (br.headD false || c)) || (br.headD false && c)).toNat ≤
        bitsVal ar := by
      rw [bitsVal_cons, hbr] at hle
      omega
    have ih := bitsVal_rawSub ar br.tail _ hlen' hle'
    simp only [rawSub, bitsVal_cons]
    rw [ih, hbr]
    omega

private def subState (ar br : Bits) (c : Bool) (acc : Bits) : Bits :=
  delimit ar ++ (delimit br ++ (delimit [c] ++ acc))

private def subStep (s : Bits) : Bits :=
  let ar := firstFrame s
  let br := firstFrame (afterFrame s)
  let c := (firstFrame (afterFrame (afterFrame s))).headD false
  let acc := afterFrame (afterFrame (afterFrame s))
  if ar.isEmpty then s else
    let x := ar.headD false
    let y := br.headD false
    let d := xor x (xor y c)
    let c' := (!x && (y || c)) || (y && c)
    subState ar.tail br.tail c' (d :: acc)

private theorem length_subStep_le (s : Bits) : (subStep s).length ≤ s.length + 6 := by
  have h1 := length_frames s
  have h2 := length_frames (afterFrame s)
  have h3 := length_frames (afterFrame (afterFrame s))
  simp only [subStep]
  split
  · omega
  · simp only [subState, List.length_append, length_delimit, List.length_cons, List.length_nil,
      List.length_tail]
    omega

private theorem polySubStep : IsPolyTime subStep := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have har := hF
  have hbr := hA.comp hF
  have hc := polyHead ((hA.comp hA).comp hF)
  have hacc := (hA.comp hA).comp hA
  have hx := polyHead har
  have hy := polyHead hbr
  have hd : IsPolyTime fun s => xor ((firstFrame s).headD false)
      (xor ((firstFrame (afterFrame s)).headD false)
        ((firstFrame (afterFrame (afterFrame s))).headD false)) :=
    combine xor hx (combine xor hy hc)
  have hc' : IsPolyTime fun s =>
      ((!(firstFrame s).headD false) && ((firstFrame (afterFrame s)).headD false ||
        (firstFrame (afterFrame (afterFrame s))).headD false)) ||
      ((firstFrame (afterFrame s)).headD false &&
        (firstFrame (afterFrame (afterFrame s))).headD false) :=
    combine Bool.or (combine Bool.and (polyNotB hx) (combine Bool.or hy hc))
      (combine Bool.and hy hc)
  have hbit {g : Bits → Bool} (hg : IsPolyTime g) : IsPolyTime fun s => [g s] :=
    hg.comp polyEncode
  exact polyIte (har.comp polyIsEmpty) polyId
    (polyPack (har.comp polyTail)
      (polyPack (hbr.comp polyTail)
        (polyPack (hbit hc') (polyAppend (hbit hd) hacc))))

private theorem subStep_iterate : ∀ (k : ℕ) (ar br : Bits) (c : Bool) (acc : Bits),
    ar.length ≤ k →
    afterFrame (afterFrame (afterFrame (subStep^[k] (subState ar br c acc)))) =
      (rawSub ar br c).reverse ++ acc := by
  intro k
  induction k with
  | zero =>
    intro ar br c acc h
    obtain rfl : ar = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [subState, rawSub]
  | succ k ih =>
    intro ar br c acc h
    cases ar with
    | nil =>
      have hfix : subStep (subState [] br c acc) = subState [] br c acc := by
        simp [subStep, subState]
      rw [Function.iterate_fixed hfix]
      simp [subState, rawSub]
    | cons x ar =>
      have hs : subStep (subState (x :: ar) br c acc) =
          subState ar br.tail (((!x && (br.headD false || c)) || (br.headD false && c)))
            ((xor x (xor (br.headD false) c)) :: acc) := by
        simp [subStep, subState]
      rw [Function.iterate_succ_apply, hs, ih _ _ _ _ (by simpa using h)]
      simp [rawSub]

private def stripStep : Bool → Bool → Bool × Bits
  | true, b => (true, [b])
  | false, true => (true, [true])
  | false, false => (false, [])

private theorem scan_stripStep (l : Bits) :
    scan stripStep (fun _ => []) false l = l.dropWhile (!·) := by
  have htrue (m : Bits) : scan stripStep (fun _ => []) true m = m := by
    induction m with
    | nil => rfl
    | cons b m ih => simp [scan, stripStep, ih]
  induction l with
  | nil => rfl
  | cons b l ih =>
    cases b
    · simp [scan, stripStep, ih]
    · simp [scan, stripStep, htrue]

theorem polyEncodeSub {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => encodeNat (decodeNat (a s) - decodeNat (b s)) := by
  have ha' : IsPolyTime fun s => encodeNat (decodeNat (a s)) := by
    simpa only [Function.comp_def, normalizeNat_eq_encode_decode] using
      ha.comp isPolyTime_normalizeNat
  have hb' : IsPolyTime fun s => encodeNat (decodeNat (b s)) := by
    simpa only [Function.comp_def, normalizeNat_eq_encode_decode] using
      hb.comp isPolyTime_normalizeNat
  have hinit : IsPolyTime fun s =>
      subState (encodeNat (decodeNat (a s))) (encodeNat (decodeNat (b s))) false [] :=
    polyPack ha' (polyPack hb' (polyPack (polyConst [false]) (polyConst [])))
  have hiter := polySubStep.iterate 18 fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := length_subStep_le s
    omega
  have hstrip : IsPolyTime (fun l : Bits => l.dropWhile (!·)) := by
    have h := polyScan stripStep (fun _ => []) false
    rwa [show scan stripStep (fun _ => []) false = (·.dropWhile (!·)) from
      funext scan_stripStep] at h
  have hsub := ((((hinit.comp hiter).comp
    (polyAfterFrame.comp (polyAfterFrame.comp polyAfterFrame))).comp hstrip).comp polyFlip)
  have h := polyIte (polyNatLe ha hb) (polyConst []) hsub
  convert h using 2 with s
  simp only [Function.comp_apply, decide_eq_true_eq]
  split
  · next hle =>
    have : decodeNat (a s) - decodeNat (b s) = 0 := Nat.sub_eq_zero_of_le hle
    rw [this]; rfl
  · next hgt =>
    have hlt : decodeNat (b s) < decodeNat (a s) := Nat.lt_of_not_ge hgt
    have hk : (encodeNat (decodeNat (a s))).length ≤
        (bitEncode (subState (encodeNat (decodeNat (a s)))
          (encodeNat (decodeNat (b s))) false [])).length + 1 := by
      rw [length_bitEncode_bits]
      simp only [subState, List.length_append, length_delimit]
      omega
    rw [subStep_iterate _ _ _ _ _ hk, List.append_nil, ← encodeNat_bitsVal_rev]
    congr 1
    have hlen : (encodeNat (decodeNat (b s))).length ≤ (encodeNat (decodeNat (a s))).length := by
      simp only [BinaryNatEncoding.length_encodeNat]
      exact Nat.size_le_size hlt.le
    have hle' : bitsVal (encodeNat (decodeNat (b s))) + false.toNat ≤
        bitsVal (encodeNat (decodeNat (a s))) := by
      simp [bitsVal_encodeNat, hlt.le]
    have hval := bitsVal_rawSub _ _ false hlen hle'
    simpa [bitsVal_encodeNat] using hval.symm

end MetaMathlibExt.Complexity.KeyTheorems.MaxFlowInP.Internal
