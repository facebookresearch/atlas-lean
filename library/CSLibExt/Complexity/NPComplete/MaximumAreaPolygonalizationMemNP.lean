/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalizationDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Algorithms.Lean.Geometry.SegmentIntersection
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MathlibExt.Computability.TuringMachine.Composition
import MathlibExt.Computability.TuringMachine.Iteration
import MathlibExt.Computability.TuringMachine.Recursive.OfTM2

/-!
# MAXIMUM AREA POLYGONALIZATION belongs to NP

This module proves that `maximumAreaPolygonalizationDec` belongs to `Cslib.Complexity.NP`.

A certificate for a feasible well-formed instance `(pts, A)` with `n = pts.length` is a list of
`n` tuples `(j, idx, p, q)` recording, for each edge index `j = 0, …, n - 1`, the vertex index
`idx = σ j`, the point code `p = pts[σ j]`, and the successor point code
`q = pts[σ (finRotate n j)]`. The verifier checks that `x` and `w` decode, that `n ≥ 3` and
`0 < A.2`, that the tuples chain around the cyclic order with indices `0, …, n - 1` and matching
point codes from `pts`, that every edge is nondegenerate, that consecutive edges meet only at
their shared vertex and nonconsecutive edges are disjoint (using integer cross products, dot
products and bounding-box checks via `Cslib.Algorithms.Lean.Geometry.segmentsIntersect`), and
that the absolute value of the shoelace sum satisfies the rational area bound `A`.

Simplicity of the polygon already implies injectivity of the vertex map, hence bijectivity of `σ`
and injectivity of `coord i`. All arithmetic on binary natural numbers (comparison, fixed-width
addition, multiplication and the shoelace sum) is built from finite-state scans
(`Cslib.Complexity.PolynomialEncoding.StreamScan.polyScan`) and bounded iteration
(`MetaMathlibExt.ComplexityTheory.IsPolyTime.iterate`); the bitwise comparison loop `stepCmp`
adapts the private `stepC` loop of `CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop`
to unnormalized `bitsVal` bit strings.

Source:
S. P. Fekete, "On simple polygonalizations with optimal area", Discrete & Computational Geometry
23 (2000), 73-110, doi:10.1007/PL00009492 (problem statement; not read; unverified).
-/

namespace MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.FramedCNF (normalizeNat normalizeNat_eq_encode_decode length_normalizeNat_le)
open Cslib.Complexity.FramedCNF.NormalizeMachine (isPolyTime_normalizeNat)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.TM2Recursive (bitsVal bitsVal_encodeNat encodeNat_zero encodeNat_eq_cons)
open MetaMathlibExt.Complexity.NPComplete.QuadraticProgramming (RatCode ratVal)
open MetaMathlibExt.Complexity.NPComplete.MinimumAreaPolygonalization
  (MinimumAreaPolygonalizationInstance WellFormed coord point twiceSignedArea)
open MathlibExt.Geometry.SegmentVisibilityShared (IsSimplePolygon edge)
open Cslib.Algorithms.Lean.Geometry
  (cross direction onSegment Straddles segmentsIntersect segmentsIntersect_ret
    segmentsIntersect_ret_eq_true_iff)

/-! ### Binary arithmetic on raw bit strings -/

private theorem bitsVal_cons (b : Bool) (l : List Bool) :
    bitsVal (b :: l) = b.toNat + 2 * bitsVal l := by
  cases b <;> simp only [bitsVal, List.foldr_cons, Bool.cond_true, Bool.cond_false,
    Bool.toNat_true, Bool.toNat_false] <;> omega

private theorem bitsVal_head_tail (l : List Bool) :
    bitsVal l = (l.headD false).toNat + 2 * bitsVal l.tail := by
  cases l with
  | nil => rfl
  | cons b l => exact bitsVal_cons b l

private theorem bitsVal_append (a b : List Bool) :
    bitsVal (a ++ b) = bitsVal a + 2 ^ a.length * bitsVal b := by
  induction a with
  | nil => simp [bitsVal]
  | cons x a ih =>
    simp only [List.cons_append, bitsVal_cons, ih, List.length_cons, pow_succ]
    ring

private theorem bitsVal_replicate_false (k : ℕ) :
    bitsVal (List.replicate k false) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, bitsVal_cons, ih]

private theorem bitsVal_lt_two_pow (l : List Bool) : bitsVal l < 2 ^ l.length := by
  induction l with
  | nil => simp [bitsVal]
  | cons b l ih =>
    rw [bitsVal_cons, List.length_cons, pow_succ]
    cases b <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega

private theorem bitsVal_normalizeNat (p : List Bool) : bitsVal (normalizeNat p) = decodeNat p := by
  rw [normalizeNat_eq_encode_decode, bitsVal_encodeNat]

private theorem bitsVal_take_of_lt {l : List Bool} {k : ℕ} (hk : bitsVal l < 2 ^ k) :
    bitsVal (l.take k) = bitsVal l := by
  by_cases hlen : k ≤ l.length
  · have hsplit : l = l.take k ++ l.drop k := (List.take_append_drop k l).symm
    have hval := congrArg bitsVal hsplit
    rw [bitsVal_append, List.length_take_of_le hlen] at hval
    have hdrop : bitsVal (l.drop k) = 0 := by
      by_contra hne
      have hpos : 1 ≤ bitsVal (l.drop k) := Nat.pos_of_ne_zero hne
      have hge : 2 ^ k ≤ 2 ^ k * bitsVal (l.drop k) := Nat.le_mul_of_pos_right (2 ^ k) hpos
      nlinarith
    rw [hdrop, Nat.mul_zero, Nat.add_zero] at hval
    exact hval.symm
  · rw [List.take_of_length_le (by omega)]

private theorem bitsVal_take_succ (b : List Bool) (k : ℕ) :
    bitsVal (b.take (k + 1)) = (b.headD false).toNat + 2 * bitsVal (b.tail.take k) := by
  cases b with
  | nil => simp [bitsVal]
  | cons x t => simp [bitsVal_cons]

private theorem polyId : IsPolyTime (fun x : List Bool => x) :=
  ⟨Turing.idComputableInPolyTime bitEncode⟩

/-- A string of `false` bits with the same length as `l`. -/
private def zerosOf : List Bool → List Bool :=
  scan (fun (_ : Unit) (_ : Bool) => ((), [false])) (fun _ => []) ()

private theorem zerosOf_eq (l : List Bool) : zerosOf l = List.replicate l.length false := by
  induction l with
  | nil => rfl
  | cons b l ih => simpa [zerosOf, scan, List.replicate_succ] using ih

private theorem polyZerosOf : IsPolyTime zerosOf := polyScan _ _ _

/-- Shift an LSB-first bit string left by one bit while preserving its length. -/
private def shiftDropLast : List Bool → List Bool :=
  scan (fun q b => (b, [q])) (fun _ => []) false

private theorem shiftDropLast_aux (q : Bool) (l : List Bool) :
    scan (fun q b => (b, [q])) (fun _ => []) q l = (q :: l).take l.length := by
  induction l generalizing q with
  | nil => rfl
  | cons b l ih => simpa [scan] using ih b

private theorem shiftDropLast_eq (l : List Bool) :
    shiftDropLast l = (false :: l).take l.length :=
  shiftDropLast_aux false l

private theorem length_shiftDropLast (l : List Bool) : (shiftDropLast l).length = l.length := by
  rw [shiftDropLast_eq, List.length_take]
  simp

private theorem bitsVal_shiftDropLast {l : List Bool} (h : 2 * bitsVal l < 2 ^ l.length) :
    bitsVal (shiftDropLast l) = 2 * bitsVal l := by
  rw [shiftDropLast_eq]
  have h1 : bitsVal (false :: l) = 2 * bitsVal l := by simp [bitsVal_cons]
  rw [bitsVal_take_of_lt (by omega), h1]

private theorem polyShiftDropLast : IsPolyTime shiftDropLast := polyScan _ _ _

/-- Increment a canonical LSB-first binary natural number (`encodeNat n ↦ encodeNat (n + 1)`). -/
private def incCanon : List Bool → List Bool :=
  scan (fun c b => if c then (b, [!b]) else (false, [b])) (fun c => if c then [true] else []) true

private theorem incCanon_false (l : List Bool) :
    scan (fun c b => if c then (b, [!b]) else (false, [b]))
      (fun c => if c then [true] else []) false l = l := by
  induction l with
  | nil => rfl
  | cons b l ih => simpa [scan] using ih

private theorem incCanon_encodeNat (n : ℕ) : incCanon (encodeNat n) = encodeNat (n + 1) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rfl
    · rw [encodeNat_eq_cons hn.ne']
      by_cases hodd : n % 2 = 1
      · have h1 : decide (n % 2 = 1) = true := decide_eq_true hodd
        have h3 : (n + 1) / 2 = n / 2 + 1 := by omega
        rw [h1, encodeNat_eq_cons (n := n + 1) (by omega), decide_eq_false (by omega), h3]
        change false :: incCanon (encodeNat (n / 2)) = _
        rw [ih (n / 2) (by omega)]
      · have h1 : decide (n % 2 = 1) = false := decide_eq_false hodd
        have h2 : (n + 1) % 2 = 1 := by omega
        have h3 : (n + 1) / 2 = n / 2 := by omega
        rw [h1, encodeNat_eq_cons (n := n + 1) (by omega), decide_eq_true h2, h3]
        change true :: scan _ _ false (encodeNat (n / 2)) = _
        rw [incCanon_false]

private theorem decodeNat_incCanon (p : List Bool) :
    decodeNat (incCanon (normalizeNat p)) = decodeNat p + 1 := by
  rw [normalizeNat_eq_encode_decode, incCanon_encodeNat, decode_encodeNat]

private theorem polyIncCanon : IsPolyTime incCanon := polyScan _ _ _

/-! ### Comparing bit strings by `bitsVal` -/

private def stepCmp (s : List Bool) : List Bool :=
  let a := firstFrame s
  let b := firstFrame (afterFrame s)
  let v := afterFrame (afterFrame s)
  delimit a.tail ++ (delimit b.tail ++
    [if a.headD false == b.headD false then v.headD false else b.headD false,
      v.tail.headD false && (a.headD false == b.headD false)])

private theorem cmp_bit_step (x y : Bool) (A B : ℕ) (lt : Bool) :
    (if A = B then (if (x == y) = true then lt else y) else decide (A < B)) =
      (if x.toNat + 2 * A = y.toNat + 2 * B then lt
        else decide (x.toNat + 2 * A < y.toNat + 2 * B)) := by
  rcases lt_trichotomy A B with h | h | h
  · have h1 : x.toNat + 2 * A ≠ y.toNat + 2 * B := by cases x <;> cases y <;> simp <;> omega
    have h2 : x.toNat + 2 * A < y.toNat + 2 * B := by cases x <;> cases y <;> simp <;> omega
    simp [h.ne, h, h1, h2]
  · subst h
    cases x <;> cases y <;> simp
  · have h1 : x.toNat + 2 * A ≠ y.toNat + 2 * B := by cases x <;> cases y <;> simp <;> omega
    have h2 : ¬ x.toNat + 2 * A < y.toNat + 2 * B := by cases x <;> cases y <;> simp <;> omega
    simp [h.ne', h1, h2, not_lt.mpr h.le]

private theorem cmp_bit_eq_step (x y : Bool) (A B : ℕ) (eq : Bool) :
    ((eq && (x == y)) && decide (A = B)) =
      (eq && decide (x.toNat + 2 * A = y.toNat + 2 * B)) := by
  cases x <;> cases y <;> cases eq <;> simp <;> omega

private theorem stepCmp_iterate : ∀ (k : ℕ) (a b : List Bool) (lt eq : Bool),
    a.length ≤ k → b.length ≤ k →
      stepCmp^[k] (delimit a ++ (delimit b ++ [lt, eq])) =
        delimit [] ++ (delimit [] ++
          [if bitsVal a = bitsVal b then lt else decide (bitsVal a < bitsVal b),
            eq && decide (bitsVal a = bitsVal b)]) := by
  intro k
  induction k with
  | zero =>
    intro a b lt eq ha hb
    rw [List.eq_nil_of_length_eq_zero (by omega : a.length = 0),
      List.eq_nil_of_length_eq_zero (by omega : b.length = 0)]
    simp [bitsVal]
  | succ k ih =>
    intro a b lt eq ha hb
    rw [Function.iterate_succ_apply]
    have hs : stepCmp (delimit a ++ (delimit b ++ [lt, eq])) =
        delimit a.tail ++ (delimit b.tail ++
          [if a.headD false == b.headD false then lt else b.headD false,
            eq && (a.headD false == b.headD false)]) := by
      simp [stepCmp]
    rw [hs, ih _ _ _ _ (by simp; omega) (by simp; omega),
      bitsVal_head_tail a, bitsVal_head_tail b, cmp_bit_step, cmp_bit_eq_step]

private theorem length_stepCmp (s : List Bool) : (stepCmp s).length ≤ s.length + 4 := by
  have h1 := length_frames s
  have h2 := length_frames (afterFrame s)
  simp only [stepCmp, List.length_append, length_delimit, List.length_tail, List.length_cons,
    List.length_nil]
  omega

private theorem polyStepCmp : IsPolyTime stepCmp := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have ha := polyHead hF
  have hb := polyHead (hA.comp hF)
  have hv := polyHead (hA.comp hA)
  have hw := polyHead ((hA.comp hA).comp polyTail)
  have heq := combine (fun x y => x == y) ha hb
  have hlt : IsPolyTime fun s => if (firstFrame s).headD false ==
      (firstFrame (afterFrame s)).headD false then (afterFrame (afterFrame s)).headD false
      else (firstFrame (afterFrame s)).headD false := by
    have := combine Bool.or (combine Bool.and heq hv) (combine Bool.and (polyNotB heq) hb)
    convert this using 2 with s
    simp only [Function.comp_apply]
    cases (firstFrame s).headD false == (firstFrame (afterFrame s)).headD false <;> simp
  exact polyPack (hF.comp polyTail) (polyPack ((hA.comp hF).comp polyTail)
    (polyAppend (hlt.comp isPolyTime_singleton)
      ((combine Bool.and hw heq).comp isPolyTime_singleton)))

private def bitsCmp (s : List Bool) : List Bool :=
  let t := delimit (firstFrame s) ++ (delimit (afterFrame s) ++ [false, true])
  afterFrame (afterFrame (stepCmp^[(bitEncode t).length + 1] t))

private theorem polyBitsCmp : IsPolyTime bitsCmp := by
  have hinit := polyPack polyFirstFrame (polyPack polyAfterFrame (polyConst [false, true]))
  have hiter := IsPolyTime.iterate polyStepCmp 12 fun t => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := length_stepCmp t
    omega
  exact (hinit.comp hiter).comp (polyAfterFrame.comp polyAfterFrame)

private theorem bitsCmp_eq (s : List Bool) :
    bitsCmp s = [decide (bitsVal (firstFrame s) < bitsVal (afterFrame s)),
      decide (bitsVal (firstFrame s) = bitsVal (afterFrame s))] := by
  simp only [bitsCmp]
  rw [stepCmp_iterate]
  · simp only [afterFrame_delimit, Bool.true_and]
    by_cases h : bitsVal (firstFrame s) = bitsVal (afterFrame s) <;> simp [h]
  · rw [length_bitEncode_bits]
    simp only [List.length_append, length_delimit]
    omega
  · rw [length_bitEncode_bits]
    simp only [List.length_append, length_delimit]
    omega

private theorem polyBitsLt {a b : List Bool → List Bool} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => decide (bitsVal (a s) < bitsVal (b s)) := by
  have h := (polyPack ha hb).comp (polyHead polyBitsCmp)
  convert h using 2 with s
  simp [Function.comp_apply, bitsCmp_eq]

private theorem polyBitsEq {a b : List Bool → List Bool} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => decide (bitsVal (a s) = bitsVal (b s)) := by
  have h := (polyPack ha hb).comp (polyHead (polyBitsCmp.comp polyTail))
  convert h using 2 with s
  simp [Function.comp_apply, bitsCmp_eq]

private theorem polyBitsLe {a b : List Bool → List Bool} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => decide (bitsVal (a s) ≤ bitsVal (b s)) := by
  have h := polyNotB (polyBitsLt hb ha)
  convert h using 2 with s
  rw [Bool.eq_iff_iff]
  simp [not_lt]

/-! ### Fixed-width and general binary addition -/

private def addLoop : List Bool → List Bool → Bool → List Bool
  | [], _, _ => []
  | x :: a, b, c =>
    let y := b.headD false
    xor (xor x y) c :: addLoop a b.tail ((x && y) || (c && (x || y)))

private def addCarry : List Bool → List Bool → Bool → Bool
  | [], _, c => c
  | x :: a, b, c =>
    let y := b.headD false
    addCarry a b.tail ((x && y) || (c && (x || y)))

private theorem length_addLoop (a b : List Bool) (c : Bool) :
    (addLoop a b c).length = a.length := by
  induction a generalizing b c with
  | nil => rfl
  | cons x a ih => simp [addLoop, ih]

private theorem fullAdder_eq (x y c : Bool) :
    (xor (xor x y) c).toNat + 2 * ((x && y) || (c && (x || y))).toNat =
      x.toNat + y.toNat + c.toNat := by
  cases x <;> cases y <;> cases c <;> decide

private theorem bitsVal_addLoop_carry (a b : List Bool) (c : Bool) :
    bitsVal (addLoop a b c) + 2 ^ a.length * (addCarry a b c).toNat =
      bitsVal a + bitsVal (b.take a.length) + c.toNat := by
  induction a generalizing b c with
  | nil => simp [addLoop, addCarry, bitsVal]
  | cons x a ih =>
    simp only [addLoop, addCarry, bitsVal_cons, List.length_cons, pow_succ, bitsVal_take_succ]
    have h1 := ih b.tail ((x && b.headD false) || (c && (x || b.headD false)))
    have h2 := fullAdder_eq x (b.headD false) c
    linarith

private theorem bitsVal_addLoop_of_lt {a b : List Bool}
    (h : bitsVal a + bitsVal b < 2 ^ a.length) :
    bitsVal (addLoop a b false) = bitsVal a + bitsVal b := by
  have hb : bitsVal b < 2 ^ a.length := by omega
  have h1 := bitsVal_addLoop_carry a b false
  rw [bitsVal_take_of_lt hb, Bool.toNat_false, Nat.add_zero] at h1
  have hc : (addCarry a b false).toNat = 0 := by
    by_contra hne
    have hpos : 1 ≤ (addCarry a b false).toNat := Nat.pos_of_ne_zero hne
    have hge : 2 ^ a.length ≤ 2 ^ a.length * (addCarry a b false).toNat :=
      Nat.le_mul_of_pos_right (2 ^ a.length) hpos
    nlinarith
  rw [hc, Nat.mul_zero, Nat.add_zero] at h1
  exact h1

private def stepAdd (s : List Bool) : List Bool :=
  let a := firstFrame s
  let b := firstFrame (afterFrame s)
  let v := afterFrame (afterFrame s)
  if a.isEmpty then s
  else
    let x := a.headD false
    let y := b.headD false
    let c := v.headD false
    delimit a.tail ++ (delimit b.tail ++
      (((x && y) || (c && (x || y))) :: (v.tail ++ [xor (xor x y) c])))

private theorem stepAdd_nil (b out : List Bool) (c : Bool) :
    stepAdd (delimit [] ++ (delimit b ++ (c :: out))) =
      delimit [] ++ (delimit b ++ (c :: out)) := by
  simp [stepAdd]

private theorem stepAdd_iterate : ∀ (a b out : List Bool) (c : Bool) (k : ℕ),
    a.length ≤ k →
      ∃ b' c', stepAdd^[k] (delimit a ++ (delimit b ++ (c :: out))) =
        delimit [] ++ (delimit b' ++ (c' :: (out ++ addLoop a b c))) := by
  intro a
  induction a with
  | nil =>
    intro b out c k _
    refine ⟨b, c, ?_⟩
    simpa [addLoop] using Function.iterate_fixed (stepAdd_nil b out c) k
  | cons x a ih =>
    intro b out c k hk
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by simp at hk; omega : k ≠ 0)
    rw [Function.iterate_succ_apply]
    have hs : stepAdd (delimit (x :: a) ++ (delimit b ++ (c :: out))) =
        delimit a ++ (delimit b.tail ++
          (((x && b.headD false) || (c && (x || b.headD false))) ::
            (out ++ [xor (xor x (b.headD false)) c]))) := by
      simp [stepAdd]
    rw [hs]
    obtain ⟨b', c', hr⟩ := ih b.tail (out ++ [xor (xor x (b.headD false)) c])
      ((x && b.headD false) || (c && (x || b.headD false))) k (by simp at hk; omega)
    refine ⟨b', c', ?_⟩
    simpa [addLoop, List.append_assoc] using hr

private theorem length_stepAdd (s : List Bool) : (stepAdd s).length ≤ s.length + 2 := by
  unfold stepAdd
  dsimp only
  split_ifs with he
  · omega
  · have hpos : 1 ≤ (firstFrame s).length := by
      cases h : firstFrame s with
      | nil => simp [h] at he
      | cons _ _ => simp
    have h1 := length_frames s
    have h2 := length_frames (afterFrame s)
    simp only [List.length_append, length_delimit, List.length_cons, List.length_tail,
      List.length_nil]
    omega

private theorem polyStepAdd : IsPolyTime stepAdd := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hx := polyHead hF
  have hy := polyHead (hA.comp hF)
  have hc := polyHead (hA.comp hA)
  have hsum := combine xor (combine xor hx hy) hc
  have hcar := combine Bool.or (combine Bool.and hx hy)
    (combine Bool.and hc (combine Bool.or hx hy))
  have hout := polyAppend ((hA.comp hA).comp polyTail) (hsum.comp isPolyTime_singleton)
  have hbody := polyPack (hF.comp polyTail)
    (polyPack ((hA.comp hF).comp polyTail) (polyAppend (hcar.comp isPolyTime_singleton) hout))
  exact polyIte (hF.comp polyIsEmpty) polyId hbody

private def addFixedRaw (s : List Bool) : List Bool :=
  let t := delimit (firstFrame s) ++ (delimit (afterFrame s) ++ [false])
  (afterFrame (afterFrame (stepAdd^[(bitEncode t).length + 1] t))).tail

private theorem polyAddFixedRaw : IsPolyTime addFixedRaw := by
  have hinit := polyPack polyFirstFrame (polyPack polyAfterFrame (polyConst [false]))
  have hiter := IsPolyTime.iterate polyStepAdd 6 fun t => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := length_stepAdd t
    omega
  exact ((hinit.comp hiter).comp (polyAfterFrame.comp polyAfterFrame)).comp polyTail

/-- Fixed-width binary addition keeping the width of `a`. -/
private def addFixed (a b : List Bool) : List Bool :=
  addLoop a b false

private theorem addFixedRaw_eq (a b : List Bool) :
    addFixedRaw (delimit a ++ b) = addFixed a b := by
  simp only [addFixedRaw, firstFrame_delimit, afterFrame_delimit, addFixed]
  set t := delimit a ++ (delimit b ++ [false])
  obtain ⟨b', c', hr⟩ := stepAdd_iterate a b [] false ((bitEncode t).length + 1) (by
    rw [length_bitEncode_bits]
    simp only [t, List.length_append, length_delimit]
    omega)
  rw [hr]
  simp

private theorem length_addFixed (a b : List Bool) : (addFixed a b).length = a.length :=
  length_addLoop a b false

private theorem bitsVal_addFixed {a b : List Bool}
    (h : bitsVal a + bitsVal b < 2 ^ a.length) :
    bitsVal (addFixed a b) = bitsVal a + bitsVal b :=
  bitsVal_addLoop_of_lt h

private theorem polyAddFixed {a b : List Bool → List Bool}
    (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => addFixed (a s) (b s) := by
  have h := (polyPack ha hb).comp polyAddFixedRaw
  convert h using 2 with s
  simp [Function.comp_apply, addFixedRaw_eq]

/-- Exact binary addition of two bit strings (by padding `a` with `|b| + 1` zeros). -/
private def addBits (a b : List Bool) : List Bool :=
  addFixed (a ++ zerosOf (b ++ [false])) b

private theorem bitsVal_addBits (a b : List Bool) :
    bitsVal (addBits a b) = bitsVal a + bitsVal b := by
  unfold addBits
  have hz : bitsVal (a ++ zerosOf (b ++ [false])) = bitsVal a := by
    rw [bitsVal_append, zerosOf_eq, bitsVal_replicate_false, Nat.mul_zero, Nat.add_zero]
  have ha := bitsVal_lt_two_pow a
  have hb := bitsVal_lt_two_pow b
  have hlen : (a ++ zerosOf (b ++ [false])).length = a.length + b.length + 1 := by
    rw [List.length_append, zerosOf_eq, List.length_replicate, List.length_append,
      List.length_singleton]
    omega
  have h1 : 2 ^ a.length ≤ 2 ^ (a.length + b.length) :=
    Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)
  have h2 : 2 ^ b.length ≤ 2 ^ (a.length + b.length) :=
    Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _)
  have hlt : bitsVal (a ++ zerosOf (b ++ [false])) + bitsVal b <
      2 ^ (a ++ zerosOf (b ++ [false])).length := by
    rw [hz, hlen, pow_succ]
    omega
  rw [bitsVal_addFixed hlt, hz]

private theorem polyAddBits {a b : List Bool → List Bool}
    (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => addBits (a s) (b s) :=
  polyAddFixed (polyAppend ha ((polyAppend hb (polyConst [false])).comp polyZerosOf)) hb

/-! ### Binary multiplication -/

private def stepMul (s : List Bool) : List Bool :=
  let a := firstFrame s
  let b := firstFrame (afterFrame s)
  let acc := afterFrame (afterFrame s)
  if a.isEmpty then s
  else
    delimit a.tail ++ (delimit (shiftDropLast b) ++
      (if a.headD false then addFixed acc b else acc))

private theorem stepMul_nil (b acc : List Bool) :
    stepMul (delimit [] ++ (delimit b ++ acc)) = delimit [] ++ (delimit b ++ acc) := by
  simp [stepMul]

private theorem length_stepMul (s : List Bool) : (stepMul s).length ≤ s.length := by
  unfold stepMul
  dsimp only
  cases he : (firstFrame s).isEmpty with
  | true => simp
  | false =>
    have hpos : 1 ≤ (firstFrame s).length := by
      cases h : firstFrame s with
      | nil => simp [h] at he
      | cons _ _ => simp
    have h1 := length_frames s
    have h2 := length_frames (afterFrame s)
    cases hb : (firstFrame s).headD false <;>
      simp only [Bool.false_eq_true, ↓reduceIte, List.length_append, length_delimit,
        List.length_tail, length_shiftDropLast, length_addFixed] <;>
      omega

private theorem polyStepMul : IsPolyTime stepMul := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hb := hA.comp hF
  have hacc := hA.comp hA
  have hnewAcc := polyIte (polyHead hF) (polyAddFixed hacc hb) hacc
  exact polyIte (hF.comp polyIsEmpty) polyId
    (polyPack (hF.comp polyTail) (polyPack (hb.comp polyShiftDropLast) hnewAcc))

private theorem stepMul_iterate : ∀ (a b acc : List Bool) (k L : ℕ),
    a.length ≤ k → b.length = L → acc.length = L →
      bitsVal acc + bitsVal a * bitsVal b < 2 ^ L →
        ∃ b' out, stepMul^[k] (delimit a ++ (delimit b ++ acc)) =
          delimit [] ++ (delimit b' ++ out) ∧ out.length = L ∧
            bitsVal out = bitsVal acc + bitsVal a * bitsVal b := by
  intro a
  induction a with
  | nil =>
    intro b acc k L _ _ hacc _
    refine ⟨b, acc, Function.iterate_fixed (stepMul_nil b acc) k, hacc, by simp [bitsVal]⟩
  | cons bit a ih =>
    intro b acc k L hk hb hacc hlt
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by simp at hk; omega : k ≠ 0)
    rw [Function.iterate_succ_apply]
    have hs : stepMul (delimit (bit :: a) ++ (delimit b ++ acc)) =
        delimit a ++ (delimit (shiftDropLast b) ++ (if bit then addFixed acc b else acc)) := by
      simp [stepMul]
    rw [hs]
    have hvalA : bitsVal (bit :: a) = bit.toNat + 2 * bitsVal a := bitsVal_cons bit a
    rw [hvalA, Nat.add_mul] at hlt
    let acc' := if bit then addFixed acc b else acc
    have hacc'Len : acc'.length = L := by
      cases bit <;> simp [acc', length_addFixed, hacc]
    have hacc'Val : bitsVal acc' = bitsVal acc + bit.toNat * bitsVal b := by
      cases bit with
      | false => simp [acc']
      | true =>
        simp only [Bool.toNat_true, Nat.one_mul] at hlt
        simp only [acc', ite_true, Bool.toNat_true, Nat.one_mul]
        exact bitsVal_addFixed (by rw [hacc]; omega)
    have hprod : bitsVal a * bitsVal (shiftDropLast b) = 2 * bitsVal a * bitsVal b := by
      rcases Nat.eq_zero_or_pos (bitsVal a) with ha0 | haPos
      · simp [ha0]
      · have h2b : 2 * bitsVal b < 2 ^ b.length := by
          rw [hb]
          have hmul : 2 * bitsVal b ≤ 2 * bitsVal a * bitsVal b := by
            have := Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_left (bitsVal b) haPos)
            nlinarith
          omega
        rw [bitsVal_shiftDropLast h2b]
        ring
    have hnext : bitsVal acc' + bitsVal a * bitsVal (shiftDropLast b) < 2 ^ L := by
      rw [hacc'Val, hprod]
      omega
    obtain ⟨b', out, hr, houtLen, houtVal⟩ := ih (shiftDropLast b) acc' k L
      (by simp at hk; omega) (by rw [length_shiftDropLast, hb]) hacc'Len hnext
    refine ⟨b', out, hr, houtLen, ?_⟩
    rw [houtVal, hacc'Val, hprod, hvalA]
    ring

private def mulBitsRaw (s : List Bool) : List Bool :=
  let a := firstFrame s
  let b := afterFrame s
  let t := delimit a ++ (delimit (b ++ zerosOf a) ++ zerosOf (a ++ b))
  afterFrame (afterFrame (stepMul^[(bitEncode t).length + 1] t))

private theorem polyMulBitsRaw : IsPolyTime mulBitsRaw := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hinit := polyPack hF
    (polyPack (polyAppend hA (hF.comp polyZerosOf)) ((polyAppend hF hA).comp polyZerosOf))
  have hiter := IsPolyTime.iterate polyStepMul 0 fun t => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := length_stepMul t
    omega
  exact (hinit.comp hiter).comp (polyAfterFrame.comp polyAfterFrame)

/-- Binary multiplication of two LSB-first bit strings. -/
private def mulBits (a b : List Bool) : List Bool :=
  mulBitsRaw (delimit a ++ b)

private theorem bitsVal_mulBits (a b : List Bool) :
    bitsVal (mulBits a b) = bitsVal a * bitsVal b := by
  simp only [mulBits, mulBitsRaw, firstFrame_delimit, afterFrame_delimit]
  set L := a.length + b.length
  have ha := bitsVal_lt_two_pow a
  have hb := bitsVal_lt_two_pow b
  have hb0 : bitsVal (b ++ zerosOf a) = bitsVal b := by
    rw [bitsVal_append, zerosOf_eq, bitsVal_replicate_false, Nat.mul_zero, Nat.add_zero]
  have hz : bitsVal (zerosOf (a ++ b)) = 0 := by
    rw [zerosOf_eq, bitsVal_replicate_false]
  have hlt : bitsVal (zerosOf (a ++ b)) + bitsVal a * bitsVal (b ++ zerosOf a) < 2 ^ L := by
    rw [hz, hb0, Nat.zero_add, show L = a.length + b.length from rfl, pow_add]
    exact Nat.mul_lt_mul'' ha hb
  set t := delimit a ++ (delimit (b ++ zerosOf a) ++ zerosOf (a ++ b))
  obtain ⟨b', out, hr, -, houtVal⟩ := stepMul_iterate a (b ++ zerosOf a) (zerosOf (a ++ b))
    ((bitEncode t).length + 1) L
    (by
      rw [length_bitEncode_bits]
      simp only [t, List.length_append, length_delimit]
      omega)
    (by rw [List.length_append, zerosOf_eq, List.length_replicate]; omega)
    (by rw [zerosOf_eq, List.length_replicate, List.length_append]) hlt
  rw [hr]
  simpa [hz, hb0] using houtVal

private theorem polyMulBits {a b : List Bool → List Bool}
    (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => mulBits (a s) (b s) := by
  have h := (polyPack ha hb).comp polyMulBitsRaw
  simpa [Function.comp_def, mulBits] using h

/-! ### Signed-pair integer arithmetic on raw bit strings -/

/-- Value of a signed-pair encoding `delimit p ++ n`: `(bitsVal p : ℤ) - bitsVal n`. -/
private def zVal (z : List Bool) : ℤ :=
  (bitsVal (firstFrame z) : ℤ) - bitsVal (afterFrame z)

private def zPack (p n : List Bool) : List Bool :=
  delimit p ++ n

private theorem zVal_zPack (p n : List Bool) :
    zVal (zPack p n) = (bitsVal p : ℤ) - bitsVal n := by
  simp [zVal, zPack]

/-- Normalize a raw `ℕ × ℕ` block so `zVal` matches its decoded integer value. -/
private def normZ (r : List Bool) : List Bool :=
  zPack (normalizeNat (firstFrame r)) (normalizeNat (afterFrame r))

private theorem polyNormZ {f : List Bool → List Bool} (hf : IsPolyTime f) :
    IsPolyTime fun s => normZ (f s) :=
  polyPack ((hf.comp polyFirstFrame).comp isPolyTime_normalizeNat)
    ((hf.comp polyAfterFrame).comp isPolyTime_normalizeNat)

private theorem zVal_normZ {r : List Bool} {p : ℕ × ℕ} (hr : bitDecode r = some p) :
    zVal (normZ r) = (p.1 : ℤ) - p.2 := by
  obtain ⟨h1, h2⟩ := decode_pair_fields hr
  have e1 : decodeNat (firstFrame r) = p.1 := Option.some.inj h1
  have e2 : decodeNat (afterFrame r) = p.2 := Option.some.inj h2
  rw [normZ, zVal_zPack, bitsVal_normalizeNat, bitsVal_normalizeNat, e1, e2]

private def zAdd (u v : List Bool) : List Bool :=
  zPack (addBits (firstFrame u) (firstFrame v)) (addBits (afterFrame u) (afterFrame v))

private theorem zVal_zAdd (u v : List Bool) : zVal (zAdd u v) = zVal u + zVal v := by
  rw [zAdd, zVal_zPack]
  simp only [bitsVal_addBits, zVal]
  push_cast
  ring

private theorem polyZAdd {u v : List Bool → List Bool} (hu : IsPolyTime u) (hv : IsPolyTime v) :
    IsPolyTime fun s => zAdd (u s) (v s) :=
  polyPack (polyAddBits (hu.comp polyFirstFrame) (hv.comp polyFirstFrame))
    (polyAddBits (hu.comp polyAfterFrame) (hv.comp polyAfterFrame))

private def zSub (u v : List Bool) : List Bool :=
  zPack (addBits (firstFrame u) (afterFrame v)) (addBits (afterFrame u) (firstFrame v))

private theorem zVal_zSub (u v : List Bool) : zVal (zSub u v) = zVal u - zVal v := by
  rw [zSub, zVal_zPack]
  simp only [bitsVal_addBits, zVal]
  push_cast
  ring

private theorem polyZSub {u v : List Bool → List Bool} (hu : IsPolyTime u) (hv : IsPolyTime v) :
    IsPolyTime fun s => zSub (u s) (v s) :=
  polyPack (polyAddBits (hu.comp polyFirstFrame) (hv.comp polyAfterFrame))
    (polyAddBits (hu.comp polyAfterFrame) (hv.comp polyFirstFrame))

private def zMul (u v : List Bool) : List Bool :=
  let up := firstFrame u
  let un := afterFrame u
  let vp := firstFrame v
  let vn := afterFrame v
  zPack (addBits (mulBits up vp) (mulBits un vn)) (addBits (mulBits up vn) (mulBits un vp))

private theorem zVal_zMul (u v : List Bool) : zVal (zMul u v) = zVal u * zVal v := by
  rw [zMul, zVal_zPack]
  simp only [bitsVal_addBits, bitsVal_mulBits, zVal]
  push_cast
  ring

private theorem polyZMul {u v : List Bool → List Bool} (hu : IsPolyTime u) (hv : IsPolyTime v) :
    IsPolyTime fun s => zMul (u s) (v s) := by
  have hup := hu.comp polyFirstFrame
  have hun := hu.comp polyAfterFrame
  have hvp := hv.comp polyFirstFrame
  have hvn := hv.comp polyAfterFrame
  exact polyPack (polyAddBits (polyMulBits hup hvp) (polyMulBits hun hvn))
    (polyAddBits (polyMulBits hup hvn) (polyMulBits hun hvp))

private def zLeRaw (u v : List Bool) : Bool :=
  decide (bitsVal (addBits (firstFrame u) (afterFrame v)) ≤
    bitsVal (addBits (firstFrame v) (afterFrame u)))

private theorem zLeRaw_eq (u v : List Bool) : zLeRaw u v = decide (zVal u ≤ zVal v) := by
  rw [Bool.eq_iff_iff]
  simp only [zLeRaw, decide_eq_true_eq]
  simp only [bitsVal_addBits, zVal]
  constructor <;> intro h <;> omega

private theorem polyZLe {u v : List Bool → List Bool} (hu : IsPolyTime u) (hv : IsPolyTime v) :
    IsPolyTime fun s => zLeRaw (u s) (v s) :=
  polyBitsLe (polyAddBits (hu.comp polyFirstFrame) (hv.comp polyAfterFrame))
    (polyAddBits (hv.comp polyFirstFrame) (hu.comp polyAfterFrame))

private def zEqRaw (u v : List Bool) : Bool :=
  decide (bitsVal (addBits (firstFrame u) (afterFrame v)) =
    bitsVal (addBits (firstFrame v) (afterFrame u)))

private theorem zEqRaw_eq (u v : List Bool) : zEqRaw u v = decide (zVal u = zVal v) := by
  rw [Bool.eq_iff_iff]
  simp only [zEqRaw, decide_eq_true_eq]
  simp only [bitsVal_addBits, zVal]
  constructor <;> intro h <;> omega

private theorem polyZEq {u v : List Bool → List Bool} (hu : IsPolyTime u) (hv : IsPolyTime v) :
    IsPolyTime fun s => zEqRaw (u s) (v s) :=
  polyBitsEq (polyAddBits (hu.comp polyFirstFrame) (hv.comp polyAfterFrame))
    (polyAddBits (hv.comp polyFirstFrame) (hu.comp polyAfterFrame))

private def zEq0Raw (u : List Bool) : Bool :=
  decide (bitsVal (firstFrame u) = bitsVal (afterFrame u))

private theorem zEq0Raw_eq (u : List Bool) : zEq0Raw u = decide (zVal u = 0) := by
  rw [Bool.eq_iff_iff]
  simp only [zEq0Raw, decide_eq_true_eq]
  simp only [zVal]
  constructor <;> intro h <;> omega

private theorem polyZEq0 {u : List Bool → List Bool} (hu : IsPolyTime u) :
    IsPolyTime fun s => zEq0Raw (u s) :=
  polyBitsEq (hu.comp polyFirstFrame) (hu.comp polyAfterFrame)

private def zGt0Raw (u : List Bool) : Bool :=
  decide (bitsVal (afterFrame u) < bitsVal (firstFrame u))

private theorem zGt0Raw_eq (u : List Bool) : zGt0Raw u = decide (0 < zVal u) := by
  rw [Bool.eq_iff_iff]
  simp only [zGt0Raw, decide_eq_true_eq]
  simp only [zVal]
  constructor <;> intro h <;> omega

private theorem polyZGt0 {u : List Bool → List Bool} (hu : IsPolyTime u) :
    IsPolyTime fun s => zGt0Raw (u s) :=
  polyBitsLt (hu.comp polyAfterFrame) (hu.comp polyFirstFrame)

private def zLt0Raw (u : List Bool) : Bool :=
  decide (bitsVal (firstFrame u) < bitsVal (afterFrame u))

private theorem zLt0Raw_eq (u : List Bool) : zLt0Raw u = decide (zVal u < 0) := by
  rw [Bool.eq_iff_iff]
  simp only [zLt0Raw, decide_eq_true_eq]
  simp only [zVal]
  constructor <;> intro h <;> omega

private theorem polyZLt0 {u : List Bool → List Bool} (hu : IsPolyTime u) :
    IsPolyTime fun s => zLt0Raw (u s) :=
  polyBitsLt (hu.comp polyFirstFrame) (hu.comp polyAfterFrame)

/-! ### Exact integer geometry characterization of simple polygons -/

/-- A point encoded as `((x⁺, x⁻), (y⁺, y⁻))`. -/
private abbrev PointCode := (ℕ × ℕ) × (ℕ × ℕ)

/-- Integer coordinates of a point code. -/
private def ptCoord (p : PointCode) : ℤ × ℤ :=
  ((p.1.1 : ℤ) - p.1.2, (p.2.1 : ℤ) - p.2.2)

/-- Real plane coordinates of an integer point. -/
private noncomputable def toRealPt (p : ℤ × ℤ) : ℝ × ℝ :=
  ((p.1 : ℝ), (p.2 : ℝ))

private theorem toRealPt_injective : Function.Injective toRealPt := by
  intro p q h
  have h1 : (p.1 : ℝ) = (q.1 : ℝ) := congrArg Prod.fst h
  have h2 : (p.2 : ℝ) = (q.2 : ℝ) := congrArg Prod.snd h
  exact Prod.ext (Int.cast_injective h1) (Int.cast_injective h2)

/-- Integer cross product `u.1 * v.2 - v.1 * u.2`. -/
private def zCross (u v : ℤ × ℤ) : ℤ :=
  u.1 * v.2 - v.1 * u.2

/-- Integer dot product `u.1 * v.1 + u.2 * v.2`. -/
private def zDot (u v : ℤ × ℤ) : ℤ :=
  u.1 * v.1 + u.2 * v.2

/-- Integer orientation `(r - p) × (q - p)`, matching `direction`. -/
private def zDir (p q r : ℤ × ℤ) : ℤ :=
  zCross (r.1 - p.1, r.2 - p.2) (q.1 - p.1, q.2 - p.2)

/-- Integer opposite-sign test matching `Straddles`. -/
private def zStraddles (d e : ℤ) : Bool :=
  (decide (0 < d) && decide (e < 0)) || (decide (d < 0) && decide (0 < e))

/-- Integer bounding-box test matching `onSegment`. -/
private def zOnSeg (p q r : ℤ × ℤ) : Bool :=
  (decide (p.1 ≤ r.1) || decide (q.1 ≤ r.1)) &&
    (decide (r.1 ≤ p.1) || decide (r.1 ≤ q.1)) &&
    (decide (p.2 ≤ r.2) || decide (q.2 ≤ r.2)) &&
    (decide (r.2 ≤ p.2) || decide (r.2 ≤ q.2))

/-- Integer segment-intersection test matching `segmentsIntersect`. -/
private def zSegInter (p1 p2 p3 p4 : ℤ × ℤ) : Bool :=
  let d1 := zDir p3 p4 p1
  let d2 := zDir p3 p4 p2
  let d3 := zDir p1 p2 p3
  let d4 := zDir p1 p2 p4
  (zStraddles d1 d2 && zStraddles d3 d4) ||
    (decide (d1 = 0) && zOnSeg p3 p4 p1) ||
    (decide (d2 = 0) && zOnSeg p3 p4 p2) ||
    (decide (d3 = 0) && zOnSeg p1 p2 p3) ||
    (decide (d4 = 0) && zOnSeg p1 p2 p4)

/-- Integer consecutive-edge test: consecutive edges `p - q - r` do not fold back onto each other.
-/
private def zConsecOk (p q r : ℤ × ℤ) : Bool :=
  let u := (p.1 - q.1, p.2 - q.2)
  let w := (r.1 - q.1, r.2 - q.2)
  !(decide (zCross u w = 0) && decide (0 < zDot u w))

private theorem direction_toRealPt (p q r : ℤ × ℤ) :
    direction (toRealPt p) (toRealPt q) (toRealPt r) = (zDir p q r : ℝ) := by
  simp only [direction, cross, toRealPt, zDir, zCross, Prod.fst_sub, Prod.snd_sub]
  push_cast
  ring

private theorem zStraddles_iff (d e : ℤ) :
    zStraddles d e = true ↔ Straddles (d : ℝ) (e : ℝ) := by
  simp only [zStraddles, Straddles, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  exact or_congr (and_congr Int.cast_pos.symm Int.cast_lt_zero.symm)
    (and_congr Int.cast_lt_zero.symm Int.cast_pos.symm)

private theorem zOnSeg_eq_onSegment (p q r : ℤ × ℤ) :
    zOnSeg p q r = onSegment (toRealPt p) (toRealPt q) (toRealPt r) := by
  rw [Bool.eq_iff_iff]
  simp only [zOnSeg, onSegment, toRealPt, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    min_le_iff, le_max_iff, Int.cast_le, and_assoc]

private theorem zSegInter_iff (p1 p2 p3 p4 : ℤ × ℤ) :
    zSegInter p1 p2 p3 p4 = true ↔
      (segment ℝ (toRealPt p1) (toRealPt p2) ∩ segment ℝ (toRealPt p3) (toRealPt p4)).Nonempty := by
  rw [← segmentsIntersect_ret_eq_true_iff, segmentsIntersect_ret]
  simp only [zSegInter, direction_toRealPt, ← zOnSeg_eq_onSegment, Bool.or_eq_true,
    Bool.and_eq_true, decide_eq_true_eq, zStraddles_iff, Int.cast_eq_zero]

/-- A simple polygon has pairwise distinct vertices. -/
private theorem isSimplePolygon_injective {n : ℕ} {v : Fin n → ℝ × ℝ}
    (h : IsSimplePolygon v) : Function.Injective v := by
  obtain ⟨_, hne, hinter⟩ := h
  intro a b hab
  by_contra hne_ab
  obtain ⟨h1, h2, h3⟩ := hinter a b hne_ab
  by_cases hba : b = finRotate n a
  · subst hba
    exact hne a hab
  · by_cases hab' : a = finRotate n b
    · subst hab'
      exact hne b hab.symm
    · have hdisj := h3 hba hab'
      have hmem1 : v a ∈ edge v a := left_mem_segment ℝ (v a) (v (finRotate n a))
      have hmem2 : v a ∈ edge v b := by
        rw [hab]
        exact left_mem_segment ℝ (v b) (v (finRotate n b))
      exact Set.disjoint_left.mp hdisj hmem1 hmem2

/-- Two nondegenerate consecutive edges `[p, q]` and `[q, r]` in `ℝ²` meet solely at `q` if and
only if the vectors `p - q` and `r - q` are not positive scalar multiples of each other, which
equivalently says `¬ ((p - q) × (r - q) = 0 ∧ 0 < (p - q) · (r - q))`. -/
private theorem consec_inter_eq_singleton_iff {p q r : ℝ × ℝ} (hpq : p ≠ q) (hqr : q ≠ r) :
    segment ℝ p q ∩ segment ℝ q r = {q} ↔
      ¬ ((p.1 - q.1) * (r.2 - q.2) - (r.1 - q.1) * (p.2 - q.2) = 0 ∧
        0 < (p.1 - q.1) * (r.1 - q.1) + (p.2 - q.2) * (r.2 - q.2)) := by
  set ux := p.1 - q.1
  set uy := p.2 - q.2
  set wx := r.1 - q.1
  set wy := r.2 - q.2
  have hu : ux ≠ 0 ∨ uy ≠ 0 := by
    by_contra h
    push Not at h
    exact hpq (Prod.ext (by linarith [h.1]) (by linarith [h.2]))
  have hu2 : 0 < ux ^ 2 + uy ^ 2 := by
    rcases hu with h | h <;> nlinarith [sq_pos_of_ne_zero h, sq_nonneg ux, sq_nonneg uy]
  constructor
  · intro hinter ⟨hcross, hdot⟩
    let D := ux ^ 2 + uy ^ 2
    let lam := (ux * wx + uy * wy) / D
    have hlam : 0 < lam := div_pos hdot hu2
    have hwx : wx = lam * ux := by
      have hD : D ≠ 0 := hu2.ne'
      simp only [lam, D]
      field_simp
      linear_combination -uy * hcross
    have hwy : wy = lam * uy := by
      have hD : D ≠ 0 := hu2.ne'
      simp only [lam, D]
      field_simp
      linear_combination ux * hcross
    let s : ℝ := min 1 lam
    let t : ℝ := s / lam
    have hs_pos : 0 < s := lt_min zero_lt_one hlam
    have hs_le1 : s ≤ 1 := min_le_left _ _
    have hs_le_lam : s ≤ lam := min_le_right _ _
    have ht_pos : 0 < t := div_pos hs_pos hlam
    have ht_le1 : t ≤ 1 := (div_le_one hlam).mpr hs_le_lam
    let z : ℝ × ℝ := (q.1 + s * ux, q.2 + s * uy)
    have hz1 : z ∈ segment ℝ p q := by
      refine ⟨s, 1 - s, hs_pos.le, by linarith, by ring, ?_⟩
      ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul,
        z, ux, uy] <;> ring
    have hz2 : z ∈ segment ℝ q r := by
      refine ⟨1 - t, t, by linarith, ht_pos.le, by ring, ?_⟩
      have htlam : t * lam = s := div_mul_cancel₀ s hlam.ne'
      ext
      · simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul, z]
        have hr1 : r.1 = q.1 + lam * ux := by linarith [hwx]
        rw [hr1]
        have key : (1 - t) * q.1 + t * (q.1 + lam * ux) = q.1 + (t * lam) * ux := by ring
        rw [key, htlam]
      · simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul, z]
        have hr2 : r.2 = q.2 + lam * uy := by linarith [hwy]
        rw [hr2]
        have key : (1 - t) * q.2 + t * (q.2 + lam * uy) = q.2 + (t * lam) * uy := by ring
        rw [key, htlam]
    have hzq : z = q := by
      have hmem : z ∈ ({q} : Set (ℝ × ℝ)) := hinter ▸ ⟨hz1, hz2⟩
      exact Set.mem_singleton_iff.mp hmem
    have hzx : s * ux = 0 := by
      have := congrArg Prod.fst hzq
      simp only [z] at this
      linarith
    have hzy : s * uy = 0 := by
      have := congrArg Prod.snd hzq
      simp only [z] at this
      linarith
    rcases hu with h | h
    · exact h ((mul_eq_zero.mp hzx).resolve_left hs_pos.ne')
    · exact h ((mul_eq_zero.mp hzy).resolve_left hs_pos.ne')
  · intro hnot
    ext z
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨a, b, ha, hb, hab, hz1⟩, ⟨c, d, hc, hd, hcd, hz2⟩⟩
      by_contra hzq
      have ha_pos : 0 < a := by
        rcases eq_or_lt_of_le ha with rfl | hpos
        · have hb1 : b = 1 := by linarith
          subst hb1
          exact absurd (by simpa using hz1.symm) hzq
        · exact hpos
      have hd_pos : 0 < d := by
        rcases eq_or_lt_of_le hd with rfl | hpos
        · have hc1 : c = 1 := by linarith
          subst hc1
          exact absurd (by simpa using hz2.symm) hzq
        · exact hpos
      have heqx : a * ux = d * wx := by
        have h1 := congrArg Prod.fst hz1
        have h2 := congrArg Prod.fst hz2
        simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul] at h1 h2
        have hb' : b = 1 - a := by linarith
        have hc' : c = 1 - d := by linarith
        rw [hb'] at h1
        rw [hc'] at h2
        linarith
      have heqy : a * uy = d * wy := by
        have h1 := congrArg Prod.snd hz1
        have h2 := congrArg Prod.snd hz2
        simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul] at h1 h2
        have hb' : b = 1 - a := by linarith
        have hc' : c = 1 - d := by linarith
        rw [hb'] at h1
        rw [hc'] at h2
        linarith
      have hcross : ux * wy - wx * uy = 0 := by
        have : d * (ux * wy - wx * uy) = 0 := by
          linear_combination -ux * heqy + uy * heqx
        exact (mul_eq_zero.mp this).resolve_left hd_pos.ne'
      have hdot : 0 < ux * wx + uy * wy := by
        have : d * (ux * wx + uy * wy) = a * (ux ^ 2 + uy ^ 2) := by
          linear_combination -ux * heqx - uy * heqy
        have hpos : 0 < d * (ux * wx + uy * wy) := by
          rw [this]
          exact mul_pos ha_pos hu2
        nlinarith
      exact hnot ⟨hcross, hdot⟩
    · rintro rfl
      exact ⟨right_mem_segment ℝ p z, left_mem_segment ℝ z r⟩

private theorem zConsecOk_iff {p q r : ℤ × ℤ} (hpq : p ≠ q) (hqr : q ≠ r) :
    zConsecOk p q r = true ↔
      segment ℝ (toRealPt p) (toRealPt q) ∩ segment ℝ (toRealPt q) (toRealPt r) =
        {toRealPt q} := by
  rw [consec_inter_eq_singleton_iff (toRealPt_injective.ne hpq) (toRealPt_injective.ne hqr)]
  simp only [zConsecOk, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, Bool.and_eq_true,
    decide_eq_true_eq]
  simp only [zCross, zDot, toRealPt]
  have h1 : (p.1 - q.1) * (r.2 - q.2) - (r.1 - q.1) * (p.2 - q.2) = 0 ↔
      ((p.1 : ℝ) - q.1) * ((r.2 : ℝ) - q.2) - ((r.1 : ℝ) - q.1) * ((p.2 : ℝ) - q.2) = 0 := by
    rw [← Int.cast_eq_zero (α := ℝ)]
    push_cast
    rfl
  have h2 : 0 < (p.1 - q.1) * (r.1 - q.1) + (p.2 - q.2) * (r.2 - q.2) ↔
      0 < ((p.1 : ℝ) - q.1) * ((r.1 : ℝ) - q.1) + ((p.2 : ℝ) - q.2) * ((r.2 : ℝ) - q.2) := by
    rw [← Int.cast_pos (R := ℝ)]
    push_cast
    rfl
  rw [h1, h2]

/-! ### Decoded certificate verifier -/

/-- One certificate entry: `(edge index j, vertex index σ j, point p_j, next point p_{j+1})`. -/
private abbrev Entry := ℕ × ℕ × PointCode × PointCode

/-- Certificate: cyclic list of edge entries. -/
private abbrev Certificate := List Entry

private def edgePos (p q : PointCode) : ℕ :=
  (p.1.1 * q.2.1 + p.1.2 * q.2.2) + (q.1.1 * p.2.2 + q.1.2 * p.2.1)

private def edgeNeg (p q : PointCode) : ℕ :=
  (p.1.1 * q.2.2 + p.1.2 * q.2.1) + (q.1.1 * p.2.1 + q.1.2 * p.2.2)

private theorem edgePos_sub_edgeNeg (p q : PointCode) :
    (edgePos p q : ℤ) - (edgeNeg p q : ℤ) =
      (ptCoord p).1 * (ptCoord q).2 - (ptCoord q).1 * (ptCoord p).2 := by
  simp only [edgePos, edgeNeg, ptCoord]
  push_cast
  ring

private def ptCodeEq (p q : PointCode) : Bool :=
  decide (p.1.1 = q.1.1) && decide (p.1.2 = q.1.2) &&
    decide (p.2.1 = q.2.1) && decide (p.2.2 = q.2.2)

private theorem ptCodeEq_eq_true_iff (p q : PointCode) : ptCodeEq p q = true ↔ p = q := by
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := p
  obtain ⟨⟨a', b'⟩, ⟨c', d'⟩⟩ := q
  simp [ptCodeEq, and_assoc]

private def coordNeq (p q : PointCode) : Bool :=
  !(decide ((ptCoord p).1 = (ptCoord q).1) && decide ((ptCoord p).2 = (ptCoord q).2))

private theorem coordNeq_eq_true_iff (p q : PointCode) :
    coordNeq p q = true ↔ ptCoord p ≠ ptCoord q := by
  simp only [coordNeq, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, Bool.and_eq_true,
    decide_eq_true_eq]
  exact not_congr Prod.ext_iff.symm

private def rotList {α : Type} : List α → List α
  | [] => []
  | a :: l => l ++ [a]

private theorem length_rotList {α : Type} (l : List α) : (rotList l).length = l.length := by
  cases l <;> simp [rotList]

private theorem finRotate_val {n : ℕ} (j : Fin n) :
    (finRotate n j).val = if j.val + 1 < n then j.val + 1 else 0 := by
  cases n with
  | zero => exact j.elim0
  | succ m =>
    obtain ⟨k, hk⟩ := j
    by_cases hlt : k + 1 < m + 1
    · have hkm : k < m := by omega
      simpa [hlt] using congrArg Fin.val (finRotate_of_lt hkm)
    · have hkm : k = m := by omega
      subst hkm
      simpa [hlt] using congrArg Fin.val (finRotate_last' (n := k))

private theorem finRotate_eq_iff {n : ℕ} (j k : Fin n) :
    k = finRotate n j ↔ j.val + 1 = k.val ∨ (k.val = 0 ∧ ¬j.val + 1 < n) := by
  rw [Fin.ext_iff, finRotate_val j]
  split_ifs with hlt
  · constructor
    · intro h; exact Or.inl h.symm
    · rintro (h | ⟨-, h⟩)
      · exact h.symm
      · exact absurd hlt h
  · constructor
    · intro h; exact Or.inr ⟨h, hlt⟩
    · rintro (h | ⟨h, -⟩)
      · omega
      · exact h

private theorem getElem_rotList {α : Type} (l : List α) (j : Fin l.length) :
    (rotList l)[j.val]'(by rw [length_rotList]; exact j.isLt) =
      l[(finRotate l.length j).val] := by
  cases l with
  | nil => exact Fin.elim0 j
  | cons a t =>
    simp only [rotList, List.length_cons] at j ⊢
    by_cases hlt : j.val + 1 < t.length + 1
    · have hfr : (finRotate (t.length + 1) j).val = j.val + 1 := by
        rw [finRotate_val]
        simp [hlt]
      simp only [hfr]
      rw [List.getElem_append_left (by omega)]
      simp
    · have hj : j.val = t.length := by omega
      have hfr : (finRotate (t.length + 1) j).val = 0 := by
        rw [finRotate_val]
        simp [hlt]
      simp only [hfr]
      rw [List.getElem_append_right (by omega)]
      simp [hj]

private def firstZero : Certificate → Bool
  | [] => false
  | e :: _ => decide (e.1 = 0)

private def checkStruct (i : MinimumAreaPolygonalizationInstance) (c : Certificate) : Bool :=
  decide (3 ≤ i.1.length) && decide (0 < i.2.2) && decide (c.length = i.1.length) &&
    firstZero c &&
    (c.all fun e => decide (e.2.1 < i.1.length) &&
      ptCodeEq e.2.2.1 (i.1.getD e.2.1 ((0, 0), (0, 0)))) &&
    ((c.zip (rotList c)).all fun p => ptCodeEq p.1.2.2.2 p.2.2.2.1 &&
      (if p.1.1 + 1 < i.1.length then decide (p.2.1 = p.1.1 + 1) else decide (p.2.1 = 0)))

private def edgePairOk (n : ℕ) (e1 e2 : Entry) : Bool :=
  let j := e1.1
  let k := e2.1
  if j = k then true
  else if j + 1 = k ∨ (k = 0 ∧ ¬j + 1 < n) then
    zConsecOk (ptCoord e1.2.2.1) (ptCoord e1.2.2.2) (ptCoord e2.2.2.2)
  else if k + 1 = j ∨ (j = 0 ∧ ¬k + 1 < n) then true
  else !zSegInter (ptCoord e1.2.2.1) (ptCoord e1.2.2.2) (ptCoord e2.2.2.1) (ptCoord e2.2.2.2)

private def checkSimple (i : MinimumAreaPolygonalizationInstance) (c : Certificate) : Bool :=
  (c.all fun e => coordNeq e.2.2.1 e.2.2.2) &&
    (c.all fun e1 => c.all fun e2 => edgePairOk i.1.length e1 e2)

private def checkArea (i : MinimumAreaPolygonalizationInstance) (c : Certificate) : Bool :=
  let P := (c.map fun e => edgePos e.2.2.1 e.2.2.2).sum
  let N := (c.map fun e => edgeNeg e.2.2.1 e.2.2.2).sum
  decide (2 * i.2.1.1 + i.2.2 * N ≤ 2 * i.2.1.2 + i.2.2 * P) ||
    decide (2 * i.2.1.1 + i.2.2 * P ≤ 2 * i.2.1.2 + i.2.2 * N)

private def check (i : MinimumAreaPolygonalizationInstance) (c : Certificate) : Bool :=
  checkStruct i c && checkSimple i c && checkArea i c

private theorem area_ineq_iff {aPos aNeg aDen P N : ℕ} (hd : 0 < aDen) :
    (2 * aPos + aDen * N ≤ 2 * aNeg + aDen * P ∨ 2 * aPos + aDen * P ≤ 2 * aNeg + aDen * N) ↔
      ratVal ((aPos, aNeg), aDen) ≤ ((|((P : ℤ) - (N : ℤ))| : ℤ) : ℚ) / 2 := by
  have hdQ : (0 : ℚ) < aDen := Nat.cast_pos.mpr hd
  have hrat : ratVal ((aPos, aNeg), aDen) ≤ ((|((P : ℤ) - (N : ℤ))| : ℤ) : ℚ) / 2 ↔
      2 * ((aPos : ℚ) - aNeg) ≤ ((|((P : ℤ) - (N : ℤ))| : ℤ) : ℚ) * aDen := by
    simp only [ratVal]
    rw [div_le_div_iff₀ hdQ (by norm_num : (0 : ℚ) < 2)]
    constructor <;> intro h <;> linarith
  rw [hrat]
  have hZ : 2 * ((aPos : ℚ) - aNeg) ≤ ((|((P : ℤ) - (N : ℤ))| : ℤ) : ℚ) * aDen ↔
      2 * ((aPos : ℤ) - aNeg) ≤ |((P : ℤ) - (N : ℤ))| * aDen := by
    rw [← Int.cast_le (R := ℚ)]
    push_cast
    rfl
  rw [hZ]
  have hd_mul : ((P : ℤ) - N) * aDen = ((aDen * P : ℕ) : ℤ) - ((aDen * N : ℕ) : ℤ) := by
    push_cast
    ring
  have hd_neg : -((P : ℤ) - N) * aDen = ((aDen * N : ℕ) : ℤ) - ((aDen * P : ℕ) : ℤ) := by
    push_cast
    ring
  have h1 : 2 * aPos + aDen * N ≤ 2 * aNeg + aDen * P ↔
      2 * ((aPos : ℤ) - aNeg) ≤ ((P : ℤ) - N) * aDen := by
    rw [hd_mul]
    constructor <;> intro h <;> omega
  have h2 : 2 * aPos + aDen * P ≤ 2 * aNeg + aDen * N ↔
      2 * ((aPos : ℤ) - aNeg) ≤ -((P : ℤ) - N) * aDen := by
    rw [hd_neg]
    constructor <;> intro h <;> omega
  rw [h1, h2]
  have hmax : |((P : ℤ) - N)| * aDen =
      max (((P : ℤ) - N) * aDen) (-((P : ℤ) - N) * aDen) := by
    rcases le_total ((P : ℤ) - N) 0 with hle | hge
    · rw [abs_of_nonpos hle, max_eq_right]
      nlinarith
    · rw [abs_of_nonneg hge, max_eq_left]
      nlinarith
  rw [hmax, le_max_iff]

private theorem checkStruct_props {i : MinimumAreaPolygonalizationInstance} {c : Certificate}
    (hs : checkStruct i c = true) :
    ∃ hlen : c.length = i.1.length, 3 ≤ i.1.length ∧ 0 < i.2.2 ∧
      (∀ k : Fin i.1.length,
        let e := c[k.val]'(hlen.symm ▸ k.isLt)
        e.1 = k.val ∧ (∃ hlt : e.2.1 < i.1.length, e.2.2.1 = i.1[e.2.1]'hlt) ∧
          e.2.2.2 =
            (c[(finRotate i.1.length k).val]'(hlen.symm ▸ (finRotate _ k).isLt)).2.2.1) := by
  simp only [checkStruct, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hs
  obtain ⟨⟨⟨⟨⟨h3, hden⟩, hlen⟩, hfirst⟩, hpts⟩, hrot⟩ := hs
  have hzip : ∀ k : Fin c.length,
      (c[k.val], (rotList c)[k.val]'(by rw [length_rotList]; exact k.isLt)) ∈
        c.zip (rotList c) := by
    intro k
    have hk : k.val < (c.zip (rotList c)).length := by
      rw [List.length_zip, length_rotList, min_self]
      exact k.isLt
    have hget : (c.zip (rotList c))[k.val]'hk =
        (c[k.val], (rotList c)[k.val]'(by rw [length_rotList]; exact k.isLt)) :=
      List.getElem_zip
    rw [← hget]
    exact List.getElem_mem hk
  have hidx : ∀ m (hm : m < c.length), c[m].1 = m := by
    intro m
    induction m with
    | zero =>
      intro hm
      cases c with
      | nil => simp at hm
      | cons e t => simpa [firstZero] using hfirst
    | succ m ih =>
      intro hm
      have hm' : m < c.length := by omega
      have hih := ih hm'
      have hz := hrot _ (hzip ⟨m, hm'⟩)
      have hstep := hz.2
      rw [hih, ite_eq_left (by omega)] at hstep
      simp only [decide_eq_true_eq] at hstep
      have hget := getElem_rotList c ⟨m, hm'⟩
      have hfr : (finRotate c.length ⟨m, hm'⟩).val = m + 1 := by
        rw [finRotate_val, ite_eq_left (by omega)]
      simp only [hfr] at hget
      simpa [hget] using hstep
  refine ⟨hlen, h3, hden, fun k => ?_⟩
  have hk : k.val < c.length := by omega
  have hp := hpts _ (List.getElem_mem hk)
  simp only [ptCodeEq_eq_true_iff] at hp
  have hz := hrot _ (hzip ⟨k.val, hk⟩)
  simp only [ptCodeEq_eq_true_iff] at hz
  have hget := getElem_rotList c ⟨k.val, hk⟩
  have hfr : (finRotate c.length ⟨k.val, hk⟩).val = (finRotate i.1.length k).val := by
    rw [finRotate_val, finRotate_val]
    simp [hlen]
  refine ⟨hidx k.val hk, ⟨hp.1, ?_⟩, ?_⟩
  · simpa [List.getD, List.getElem?_eq_getElem hp.1] using hp.2
  · rw [hz.1, hget]
    simp only [hfr]

private theorem check_sound {i : MinimumAreaPolygonalizationInstance} {c : Certificate}
    (h : check i c = true) : WellFormed i ∧ MaximumAreaPolygonalizationFeasible i := by
  simp only [check, Bool.and_eq_true] at h
  obtain ⟨⟨hstruct, hsimple⟩, harea⟩ := h
  obtain ⟨hlen, h3, hden, hprop⟩ := checkStruct_props hstruct
  let f : Fin i.1.length → Fin i.1.length := fun k =>
    ⟨(c[k.val]'(by omega)).2.1, (hprop k).2.1.1⟩
  have hcoord_p : ∀ k : Fin i.1.length,
      ptCoord (c[k.val]'(by omega)).2.2.1 = coord i (f k) := fun k =>
    congrArg ptCoord (hprop k).2.1.2
  have hcoord_q : ∀ k : Fin i.1.length,
      ptCoord (c[k.val]'(by omega)).2.2.2 = coord i (f (finRotate i.1.length k)) := by
    intro k
    rw [(hprop k).2.2]
    exact hcoord_p (finRotate i.1.length k)
  simp only [checkSimple, Bool.and_eq_true, List.all_eq_true] at hsimple
  obtain ⟨hne_all, hpair_all⟩ := hsimple
  have hne : ∀ k : Fin i.1.length, (point i ∘ f) k ≠ (point i ∘ f) (finRotate i.1.length k) := by
    intro k
    have hk := hne_all _ (List.getElem_mem (by omega : k.val < c.length))
    rw [coordNeq_eq_true_iff, hcoord_p, hcoord_q] at hk
    exact toRealPt_injective.ne hk
  have hconsec : ∀ j : Fin i.1.length,
      edge (point i ∘ f) j ∩ edge (point i ∘ f) (finRotate i.1.length j) =
        {(point i ∘ f) (finRotate i.1.length j)} := by
    intro j
    let k := finRotate i.1.length j
    have hjk : j ≠ k := by
      intro heq
      exact hne j (congrArg (point i ∘ f) heq)
    have hp := hpair_all _ (List.getElem_mem (by omega : j.val < c.length)) _
      (List.getElem_mem (by omega : k.val < c.length))
    have hj1 : (c[j.val]'(by omega)).1 = j.val := (hprop j).1
    have hk1 : (c[k.val]'(by omega)).1 = k.val := (hprop k).1
    have hbr : j.val + 1 = k.val ∨ (k.val = 0 ∧ ¬j.val + 1 < i.1.length) :=
      (finRotate_eq_iff j k).mp rfl
    simp only [edgePairOk, hj1, hk1, Fin.val_ne_of_ne hjk, ↓reduceIte, hbr] at hp
    rw [hcoord_p, hcoord_q, hcoord_q] at hp
    have hne1 : coord i (f j) ≠ coord i (f k) := fun h =>
      hne j (congrArg toRealPt h)
    have hne2 : coord i (f k) ≠ coord i (f (finRotate i.1.length k)) := fun h =>
      hne k (congrArg toRealPt h)
    exact (zConsecOk_iff hne1 hne2).mp hp
  have hsimp : IsSimplePolygon (point i ∘ f) := by
    refine ⟨h3, hne, fun j k hjk => ⟨fun hk => ?_, fun hj => ?_, fun h1 h2 => ?_⟩⟩
    · subst hk
      exact hconsec j
    · subst hj
      rw [Set.inter_comm]
      exact hconsec k
    · have hp := hpair_all _ (List.getElem_mem (by omega : j.val < c.length)) _
        (List.getElem_mem (by omega : k.val < c.length))
      have hj1 : (c[j.val]'(by omega)).1 = j.val := (hprop j).1
      have hk1 : (c[k.val]'(by omega)).1 = k.val := (hprop k).1
      have hb1 : ¬(j.val + 1 = k.val ∨ (k.val = 0 ∧ ¬j.val + 1 < i.1.length)) := by
        rwa [← finRotate_eq_iff j k]
      have hb2 : ¬(k.val + 1 = j.val ∨ (j.val = 0 ∧ ¬k.val + 1 < i.1.length)) := by
        rwa [← finRotate_eq_iff k j]
      simp only [edgePairOk, hj1, hk1, Fin.val_ne_of_ne hjk, hb1, hb2, ↓reduceIte] at hp
      rw [hcoord_p, hcoord_q, hcoord_p, hcoord_q, Bool.not_eq_true'] at hp
      rw [Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty]
      intro hne_int
      have ht := (zSegInter_iff _ _ _ _).mpr hne_int
      rw [hp] at ht
      exact Bool.false_ne_true ht
  have hf_comp_inj : Function.Injective (point i ∘ f) := isSimplePolygon_injective hsimp
  have hf_inj : Function.Injective f := Function.Injective.of_comp hf_comp_inj
  have hf_bij : Function.Bijective f := Finite.injective_iff_bijective.mp hf_inj
  let σ : Equiv.Perm (Fin i.1.length) := Equiv.ofBijective f hf_bij
  have hσ_eq : ∀ k, σ k = f k := fun _ => rfl
  have hcoord_inj : Function.Injective (coord i) := by
    intro a b hab
    obtain ⟨a', rfl⟩ := σ.surjective a
    obtain ⟨b', rfl⟩ := σ.surjective b
    have hpt_eq : (point i ∘ f) a' = (point i ∘ f) b' := by
      simp only [Function.comp_apply, ← hσ_eq]
      exact congrArg toRealPt hab
    exact congrArg σ (hf_comp_inj hpt_eq)
  have hsum : ((c.map fun e => edgePos e.2.2.1 e.2.2.2).sum : ℤ) -
      ((c.map fun e => edgeNeg e.2.2.1 e.2.2.2).sum : ℤ) = twiceSignedArea i σ := by
    have hlist : ∀ (g : Entry → ℕ),
        (c.map g).sum = ∑ k : Fin i.1.length, g (c[k.val]'(by omega)) := by
      intro g
      rw [← List.sum_ofFn]
      congr 1
      apply List.ext_getElem (by simp [hlen])
      intro m hm1 hm2
      simp
    rw [hlist (fun e => edgePos e.2.2.1 e.2.2.2), hlist (fun e => edgeNeg e.2.2.1 e.2.2.2)]
    unfold twiceSignedArea
    push_cast
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [edgePos_sub_edgeNeg, hcoord_p, hcoord_q]
    simp only [hσ_eq]
  simp only [checkArea, Bool.or_eq_true, decide_eq_true_eq] at harea
  have hbound : ratVal i.2 ≤ (|twiceSignedArea i σ| : ℚ) / 2 := by
    have h1 := (area_ineq_iff hden).mp harea
    rw [hsum, Int.cast_abs] at h1
    exact h1
  have hcomp : point i ∘ σ = point i ∘ f := funext fun k => congrArg (point i) (hσ_eq k)
  exact ⟨⟨hcoord_inj, hden⟩, σ, hcomp.symm ▸ hsimp, hbound⟩

/-- Construct the canonical certificate for a feasible permutation `σ`. -/
private def certOf (pts : List PointCode) (σ : Equiv.Perm (Fin pts.length)) : Certificate :=
  List.ofFn fun j : Fin pts.length =>
    (j.val, (σ j).val, pts[(σ j).val], pts[(σ (finRotate pts.length j)).val])

private theorem check_complete {i : MinimumAreaPolygonalizationInstance}
    (hw : WellFormed i) {σ : Equiv.Perm (Fin i.1.length)}
    (hsimp : IsSimplePolygon (point i ∘ σ))
    (hbound : ratVal i.2 ≤ (|twiceSignedArea i σ| : ℚ) / 2) :
    check i (certOf i.1 σ) = true := by
  obtain ⟨h3, hne, hinter⟩ := hsimp
  have hlen : (certOf i.1 σ).length = i.1.length := by simp [certOf]
  have hstruct : checkStruct i (certOf i.1 σ) = true := by
    simp only [checkStruct, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨⟨⟨⟨⟨h3, hw.2⟩, hlen⟩, ?_⟩, ?_⟩, ?_⟩
    · cases h0 : certOf i.1 σ with
      | nil =>
        have hlen0 : (certOf i.1 σ).length = 0 := by rw [h0]; rfl
        omega
      | cons e t =>
        have hget : (certOf i.1 σ)[0]'(by rw [hlen]; omega) = e := by simp [h0]
        simp only [firstZero, ← hget]
        simp [certOf]
    · intro e he
      rw [certOf, List.mem_ofFn] at he
      obtain ⟨j, rfl⟩ := he
      refine ⟨(σ j).isLt, (ptCodeEq_eq_true_iff _ _).mpr ?_⟩
      simp
    · intro p hp
      rw [List.mem_iff_getElem] at hp
      obtain ⟨k, hk, rfl⟩ := hp
      have hk' : k < i.1.length := by
        rw [List.length_zip, length_rotList, min_self, hlen] at hk
        exact hk
      have hget : ((certOf i.1 σ).zip (rotList (certOf i.1 σ)))[k]'hk =
          ((certOf i.1 σ)[k]'(by omega),
            (rotList (certOf i.1 σ))[k]'(by rw [length_rotList]; omega)) :=
        List.getElem_zip
      rw [hget, getElem_rotList (certOf i.1 σ) ⟨k, by omega⟩]
      have hfr : (finRotate (certOf i.1 σ).length ⟨k, by omega⟩).val =
          (finRotate i.1.length ⟨k, hk'⟩).val := by
        rw [finRotate_val, finRotate_val]
        simp [hlen]
      simp only [hfr]
      simp only [certOf, List.getElem_ofFn, ptCodeEq_eq_true_iff, true_and]
      rw [finRotate_val ⟨k, hk'⟩]
      split_ifs <;> simp
  have hsimple : checkSimple i (certOf i.1 σ) = true := by
    simp only [checkSimple, Bool.and_eq_true, List.all_eq_true]
    constructor
    · intro e he
      rw [certOf, List.mem_ofFn] at he
      obtain ⟨j, rfl⟩ := he
      rw [coordNeq_eq_true_iff]
      intro hceq
      exact hne j (congrArg toRealPt hceq)
    · intro e1 he1 e2 he2
      rw [certOf, List.mem_ofFn] at he1 he2
      obtain ⟨j, rfl⟩ := he1
      obtain ⟨k, rfl⟩ := he2
      simp only [edgePairOk]
      by_cases hjk : j = k
      · subst hjk
        simp
      · have hval : j.val ≠ k.val := Fin.val_ne_of_ne hjk
        simp only [hval, ↓reduceIte]
        by_cases hk1 : k = finRotate i.1.length j
        · have hbr : j.val + 1 = k.val ∨ (k.val = 0 ∧ ¬j.val + 1 < i.1.length) :=
            (finRotate_eq_iff j k).mp hk1
          simp only [hbr, ↓reduceIte]
          have hne1 : ptCoord i.1[(σ j).val] ≠ ptCoord i.1[(σ (finRotate i.1.length j)).val] :=
            fun h => hne j (congrArg toRealPt h)
          have hne2 : ptCoord i.1[(σ (finRotate i.1.length j)).val] ≠
              ptCoord i.1[(σ (finRotate i.1.length k)).val] := by
            simp only [← hk1]
            exact fun h => hne k (congrArg toRealPt h)
          rw [zConsecOk_iff hne1 hne2]
          have hint := (hinter j k hjk).1 hk1
          simpa [edge, hk1, toRealPt, point, coord, ptCoord] using hint
        · have hbr1 : ¬(j.val + 1 = k.val ∨ (k.val = 0 ∧ ¬j.val + 1 < i.1.length)) := by
            rwa [← finRotate_eq_iff j k]
          simp only [hbr1, ↓reduceIte]
          by_cases hj1 : j = finRotate i.1.length k
          · have hbr2 : k.val + 1 = j.val ∨ (j.val = 0 ∧ ¬k.val + 1 < i.1.length) :=
              (finRotate_eq_iff k j).mp hj1
            simp only [hbr2, ↓reduceIte]
          · have hbr2 : ¬(k.val + 1 = j.val ∨ (j.val = 0 ∧ ¬k.val + 1 < i.1.length)) := by
              rwa [← finRotate_eq_iff k j]
            simp only [hbr2, ↓reduceIte, Bool.not_eq_true']
            rw [Bool.eq_false_iff]
            intro ht
            have hne_int := (zSegInter_iff _ _ _ _).mp ht
            have hdisj := (hinter j k hjk).2.2 hk1 hj1
            exact Set.not_nonempty_iff_eq_empty.mpr (Set.disjoint_iff_inter_eq_empty.mp hdisj)
              hne_int
  have harea : checkArea i (certOf i.1 σ) = true := by
    have hsum : (((certOf i.1 σ).map fun e => edgePos e.2.2.1 e.2.2.2).sum : ℤ) -
        (((certOf i.1 σ).map fun e => edgeNeg e.2.2.1 e.2.2.2).sum : ℤ) =
          twiceSignedArea i σ := by
      simp only [certOf, List.map_ofFn, List.sum_ofFn, Function.comp_def]
      push_cast
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [edgePos_sub_edgeNeg]
      rfl
    simp only [checkArea, Bool.or_eq_true, decide_eq_true_eq]
    rw [area_ineq_iff hw.2, hsum, Int.cast_abs]
    exact hbound
  simp [check, hstruct, hsimple, harea]

/-! ### Certificate size bound -/

private theorem size_le_self (m : ℕ) : m.size ≤ m :=
  Nat.size_le.mpr Nat.lt_two_pow_self

private theorem size_decodeNat_le (p : List Bool) : (decodeNat p).size ≤ p.length + 1 := by
  rw [← BinaryNatEncoding.length_encodeNat, ← normalizeNat_eq_encode_decode]
  exact length_normalizeNat_le p

private theorem decoded_point_sizes {r : List Bool} {p : PointCode} (h : bitDecode r = some p) :
    p.1.1.size ≤ r.length + 1 ∧ p.1.2.size ≤ r.length + 1 ∧
      p.2.1.size ≤ r.length + 1 ∧ p.2.2.size ≤ r.length + 1 := by
  obtain ⟨p1, p2, rfl, h1, h2⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts h
  obtain ⟨a, b, rfl, ha, hb⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts h1
  obtain ⟨c, d, rfl, hc, hd⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts h2
  have ea : decodeNat a = p.1.1 := Option.some.inj ha
  have eb : decodeNat b = p.1.2 := Option.some.inj hb
  have ec : decodeNat c = p.2.1 := Option.some.inj hc
  have ed : decodeNat d = p.2.2 := Option.some.inj hd
  have sa := size_decodeNat_le a
  have sb := size_decodeNat_le b
  have sc := size_decodeNat_le c
  have sd := size_decodeNat_le d
  rw [ea] at sa
  rw [eb] at sb
  rw [ec] at sc
  rw [ed] at sd
  simp only [List.length_append, length_delimit]
  omega

private theorem decoded_list_point_sizes {r : List Bool} {pts : List PointCode}
    (h : bitDecode (α := List PointCode) r = some pts) (p : PointCode) (hp : p ∈ pts) :
    p.1.1.size ≤ r.length + 1 ∧ p.1.2.size ≤ r.length + 1 ∧
      p.2.1.size ≤ r.length + 1 ∧ p.2.2.size ≤ r.length + 1 := by
  change (undelimitBlocks r).bind (List.mapM bitDecode) = some pts at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  rw [Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb]
  have hfa := List.mapM_eq_some_iff_forall₂.mp hm
  clear h hb hm
  induction hfa with
  | nil => simp at hp
  | cons hba _ ih =>
    rcases List.mem_cons.mp hp with rfl | hp'
    · have hs := decoded_point_sizes hba
      simp only [List.map_cons, List.flatten_cons, List.length_append, length_delimit]
      omega
    · have hs := ih hp'
      simp only [List.map_cons, List.flatten_cons, List.length_append, length_delimit]
      omega

private theorem length_bitEncode_pointCode_le (p : PointCode) (B : ℕ)
    (h : p.1.1.size ≤ B ∧ p.1.2.size ≤ B ∧ p.2.1.size ≤ B ∧ p.2.2.size ≤ B) :
    (bitEncode p).length ≤ 9 * B + 4 := by
  change (delimit (bitEncode p.1) ++ bitEncode p.2).length ≤ _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.bitEncode_pair_nat_length]
  omega

private theorem length_bitEncode_entry_le (e : Entry) (B : ℕ)
    (hj : e.1.size ≤ B) (hi : e.2.1.size ≤ B)
    (hp : e.2.2.1.1.1.size ≤ B ∧ e.2.2.1.1.2.size ≤ B ∧
      e.2.2.1.2.1.size ≤ B ∧ e.2.2.1.2.2.size ≤ B)
    (hq : e.2.2.2.1.1.size ≤ B ∧ e.2.2.2.1.2.size ≤ B ∧
      e.2.2.2.2.1.size ≤ B ∧ e.2.2.2.2.2.size ≤ B) :
    (bitEncode e).length ≤ 31 * B + 15 := by
  have hpL := length_bitEncode_pointCode_le e.2.2.1 B hp
  have hqL := length_bitEncode_pointCode_le e.2.2.2 B hq
  change (delimit (bitEncode e.1) ++
    (delimit (bitEncode e.2.1) ++
      (delimit (bitEncode e.2.2.1) ++ bitEncode e.2.2.2))).length ≤ _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  omega

private theorem length_bitEncode_cert_le (c : Certificate) (B : ℕ)
    (h : ∀ e ∈ c, (bitEncode e).length ≤ B) :
    (bitEncode c).length ≤ c.length * (2 * B + 1) := by
  induction c with
  | nil => change (0 : ℕ) ≤ _; exact Nat.zero_le _
  | cons e c ih =>
    have he := h e (by simp)
    have hc := ih fun e' he' => h e' (by simp [he'])
    change (delimit (bitEncode e) ++ bitEncode c).length ≤ _
    simp only [List.length_append, length_delimit, List.length_cons, Nat.add_mul]
    omega

private theorem length_certOf_le_of_decode {x : List Bool}
    {i : MinimumAreaPolygonalizationInstance}
    (hx : bitDecode x = some i) (σ : Equiv.Perm (Fin i.1.length)) :
    (bitEncode (certOf i.1 σ)).length ≤ 93 * (x.length + 1) ^ 2 := by
  obtain ⟨P, A, rfl, hP, -⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
  have hlenP : i.1.length ≤ P.length :=
    Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hP
  have hPx : P.length ≤ (delimit P ++ A).length := by
    simp only [List.length_append, length_delimit]; omega
  have hbound : ∀ e ∈ certOf i.1 σ, (bitEncode e).length ≤ 31 * (P.length + 1) + 15 := by
    intro e he
    rw [certOf, List.mem_ofFn] at he
    obtain ⟨j, rfl⟩ := he
    refine length_bitEncode_entry_le _ (P.length + 1)
      ((size_le_self j.val).trans (by omega))
      ((size_le_self (σ j).val).trans (by omega))
      (decoded_list_point_sizes hP _ (List.getElem_mem (σ j).isLt))
      (decoded_list_point_sizes hP _ (List.getElem_mem (σ (finRotate i.1.length j)).isLt))
  have h1 := length_bitEncode_cert_le (certOf i.1 σ) (31 * (P.length + 1) + 15) hbound
  have hlenC : (certOf i.1 σ).length = i.1.length := by simp [certOf]
  rw [hlenC] at h1
  set X := (delimit P ++ A).length
  have h2 : i.1.length * (2 * (31 * (P.length + 1) + 15) + 1) ≤ X * (93 * (X + 1)) :=
    Nat.mul_le_mul (by omega) (by omega)
  nlinarith

/-! ### Raw bit-string verifier -/

private def ptX (p : List Bool) : List Bool := normZ (firstFrame p)
private def ptY (p : List Bool) : List Bool := normZ (afterFrame p)

private theorem polyPtX {f : List Bool → List Bool} (hf : IsPolyTime f) :
    IsPolyTime fun s => ptX (f s) := polyNormZ (hf.comp polyFirstFrame)

private theorem polyPtY {f : List Bool → List Bool} (hf : IsPolyTime f) :
    IsPolyTime fun s => ptY (f s) := polyNormZ (hf.comp polyAfterFrame)

private theorem zVal_ptX {r : List Bool} {p : PointCode} (hr : bitDecode r = some p) :
    zVal (ptX r) = (ptCoord p).1 := by
  obtain ⟨h1, -⟩ := decode_pair_fields hr
  exact zVal_normZ h1

private theorem zVal_ptY {r : List Bool} {p : PointCode} (hr : bitDecode r = some p) :
    zVal (ptY r) = (ptCoord p).2 := by
  obtain ⟨-, h2⟩ := decode_pair_fields hr
  exact zVal_normZ h2

private def zCrossRaw (ux uy vx vy : List Bool) : List Bool :=
  zSub (zMul ux vy) (zMul vx uy)

private theorem zVal_zCrossRaw (ux uy vx vy : List Bool) :
    zVal (zCrossRaw ux uy vx vy) = zCross (zVal ux, zVal uy) (zVal vx, zVal vy) := by
  simp [zCrossRaw, zVal_zSub, zVal_zMul, zCross]

private theorem polyZCrossRaw {ux uy vx vy : List Bool → List Bool}
    (hux : IsPolyTime ux) (huy : IsPolyTime uy) (hvx : IsPolyTime vx) (hvy : IsPolyTime vy) :
    IsPolyTime fun s => zCrossRaw (ux s) (uy s) (vx s) (vy s) :=
  polyZSub (polyZMul hux hvy) (polyZMul hvx huy)

private def zDotRaw (ux uy vx vy : List Bool) : List Bool :=
  zAdd (zMul ux vx) (zMul uy vy)

private theorem zVal_zDotRaw (ux uy vx vy : List Bool) :
    zVal (zDotRaw ux uy vx vy) = zDot (zVal ux, zVal uy) (zVal vx, zVal vy) := by
  simp [zDotRaw, zVal_zAdd, zVal_zMul, zDot]

private theorem polyZDotRaw {ux uy vx vy : List Bool → List Bool}
    (hux : IsPolyTime ux) (huy : IsPolyTime uy) (hvx : IsPolyTime vx) (hvy : IsPolyTime vy) :
    IsPolyTime fun s => zDotRaw (ux s) (uy s) (vx s) (vy s) :=
  polyZAdd (polyZMul hux hvx) (polyZMul huy hvy)

private def zDirRaw (p q r : List Bool) : List Bool :=
  zCrossRaw (zSub (ptX r) (ptX p)) (zSub (ptY r) (ptY p))
    (zSub (ptX q) (ptX p)) (zSub (ptY q) (ptY p))

private theorem zVal_zDirRaw {pr qr rr : List Bool} {p q r : PointCode}
    (hp : bitDecode pr = some p) (hq : bitDecode qr = some q) (hr : bitDecode rr = some r) :
    zVal (zDirRaw pr qr rr) = zDir (ptCoord p) (ptCoord q) (ptCoord r) := by
  simp [zDirRaw, zVal_zCrossRaw, zVal_zSub, zVal_ptX hp, zVal_ptY hp,
    zVal_ptX hq, zVal_ptY hq, zVal_ptX hr, zVal_ptY hr, zDir]

private theorem polyZDirRaw {p q r : List Bool → List Bool}
    (hp : IsPolyTime p) (hq : IsPolyTime q) (hr : IsPolyTime r) :
    IsPolyTime fun s => zDirRaw (p s) (q s) (r s) :=
  polyZCrossRaw (polyZSub (polyPtX hr) (polyPtX hp)) (polyZSub (polyPtY hr) (polyPtY hp))
    (polyZSub (polyPtX hq) (polyPtX hp)) (polyZSub (polyPtY hq) (polyPtY hp))

private def zStraddlesRaw (d e : List Bool) : Bool :=
  (zGt0Raw d && zLt0Raw e) || (zLt0Raw d && zGt0Raw e)

private theorem zStraddlesRaw_eq (d e : List Bool) :
    zStraddlesRaw d e = zStraddles (zVal d) (zVal e) := by
  simp [zStraddlesRaw, zStraddles, zGt0Raw_eq, zLt0Raw_eq]

private theorem polyZStraddlesRaw {d e : List Bool → List Bool}
    (hd : IsPolyTime d) (he : IsPolyTime e) :
    IsPolyTime fun s => zStraddlesRaw (d s) (e s) :=
  combine Bool.or (combine Bool.and (polyZGt0 hd) (polyZLt0 he))
    (combine Bool.and (polyZLt0 hd) (polyZGt0 he))

private def zOnSegRaw (p q r : List Bool) : Bool :=
  (zLeRaw (ptX p) (ptX r) || zLeRaw (ptX q) (ptX r)) &&
    (zLeRaw (ptX r) (ptX p) || zLeRaw (ptX r) (ptX q)) &&
    (zLeRaw (ptY p) (ptY r) || zLeRaw (ptY q) (ptY r)) &&
    (zLeRaw (ptY r) (ptY p) || zLeRaw (ptY r) (ptY q))

private theorem zOnSegRaw_eq {pr qr rr : List Bool} {p q r : PointCode}
    (hp : bitDecode pr = some p) (hq : bitDecode qr = some q) (hr : bitDecode rr = some r) :
    zOnSegRaw pr qr rr = zOnSeg (ptCoord p) (ptCoord q) (ptCoord r) := by
  simp [zOnSegRaw, zOnSeg, zLeRaw_eq, zVal_ptX hp, zVal_ptY hp,
    zVal_ptX hq, zVal_ptY hq, zVal_ptX hr, zVal_ptY hr]

private theorem polyZOnSegRaw {p q r : List Bool → List Bool}
    (hp : IsPolyTime p) (hq : IsPolyTime q) (hr : IsPolyTime r) :
    IsPolyTime fun s => zOnSegRaw (p s) (q s) (r s) :=
  combine Bool.and
    (combine Bool.and
      (combine Bool.and
        (combine Bool.or (polyZLe (polyPtX hp) (polyPtX hr)) (polyZLe (polyPtX hq) (polyPtX hr)))
        (combine Bool.or (polyZLe (polyPtX hr) (polyPtX hp)) (polyZLe (polyPtX hr) (polyPtX hq))))
      (combine Bool.or (polyZLe (polyPtY hp) (polyPtY hr)) (polyZLe (polyPtY hq) (polyPtY hr))))
    (combine Bool.or (polyZLe (polyPtY hr) (polyPtY hp)) (polyZLe (polyPtY hr) (polyPtY hq)))

private def zSegInterRaw (p1 p2 p3 p4 : List Bool) : Bool :=
  let d1 := zDirRaw p3 p4 p1
  let d2 := zDirRaw p3 p4 p2
  let d3 := zDirRaw p1 p2 p3
  let d4 := zDirRaw p1 p2 p4
  (zStraddlesRaw d1 d2 && zStraddlesRaw d3 d4) ||
    (zEq0Raw d1 && zOnSegRaw p3 p4 p1) ||
    (zEq0Raw d2 && zOnSegRaw p3 p4 p2) ||
    (zEq0Raw d3 && zOnSegRaw p1 p2 p3) ||
    (zEq0Raw d4 && zOnSegRaw p1 p2 p4)

private theorem zSegInterRaw_eq {r1 r2 r3 r4 : List Bool} {p1 p2 p3 p4 : PointCode}
    (h1 : bitDecode r1 = some p1) (h2 : bitDecode r2 = some p2)
    (h3 : bitDecode r3 = some p3) (h4 : bitDecode r4 = some p4) :
    zSegInterRaw r1 r2 r3 r4 =
      zSegInter (ptCoord p1) (ptCoord p2) (ptCoord p3) (ptCoord p4) := by
  have hd1 := zVal_zDirRaw h3 h4 h1
  have hd2 := zVal_zDirRaw h3 h4 h2
  have hd3 := zVal_zDirRaw h1 h2 h3
  have hd4 := zVal_zDirRaw h1 h2 h4
  have ho1 := zOnSegRaw_eq h3 h4 h1
  have ho2 := zOnSegRaw_eq h3 h4 h2
  have ho3 := zOnSegRaw_eq h1 h2 h3
  have ho4 := zOnSegRaw_eq h1 h2 h4
  unfold zSegInterRaw zSegInter
  dsimp only
  rw [zStraddlesRaw_eq, zStraddlesRaw_eq, zEq0Raw_eq, zEq0Raw_eq, zEq0Raw_eq, zEq0Raw_eq,
    hd1, hd2, hd3, hd4, ho1, ho2, ho3, ho4]

private theorem polyZSegInterRaw {p1 p2 p3 p4 : List Bool → List Bool}
    (h1 : IsPolyTime p1) (h2 : IsPolyTime p2) (h3 : IsPolyTime p3) (h4 : IsPolyTime p4) :
    IsPolyTime fun s => zSegInterRaw (p1 s) (p2 s) (p3 s) (p4 s) := by
  have hd1 := polyZDirRaw h3 h4 h1
  have hd2 := polyZDirRaw h3 h4 h2
  have hd3 := polyZDirRaw h1 h2 h3
  have hd4 := polyZDirRaw h1 h2 h4
  have h := combine Bool.or
    (combine Bool.or
      (combine Bool.or
        (combine Bool.or
          (combine Bool.and (polyZStraddlesRaw hd1 hd2) (polyZStraddlesRaw hd3 hd4))
          (combine Bool.and (polyZEq0 hd1) (polyZOnSegRaw h3 h4 h1)))
        (combine Bool.and (polyZEq0 hd2) (polyZOnSegRaw h3 h4 h2)))
      (combine Bool.and (polyZEq0 hd3) (polyZOnSegRaw h1 h2 h3)))
    (combine Bool.and (polyZEq0 hd4) (polyZOnSegRaw h1 h2 h4))
  convert h using 1
  funext s
  simp only [zSegInterRaw]

private def zConsecOkRaw (p q r : List Bool) : Bool :=
  let ux := zSub (ptX p) (ptX q)
  let uy := zSub (ptY p) (ptY q)
  let wx := zSub (ptX r) (ptX q)
  let wy := zSub (ptY r) (ptY q)
  !(zEq0Raw (zCrossRaw ux uy wx wy) && zGt0Raw (zDotRaw ux uy wx wy))

private theorem zConsecOkRaw_eq {pr qr rr : List Bool} {p q r : PointCode}
    (hp : bitDecode pr = some p) (hq : bitDecode qr = some q) (hr : bitDecode rr = some r) :
    zConsecOkRaw pr qr rr = zConsecOk (ptCoord p) (ptCoord q) (ptCoord r) := by
  unfold zConsecOkRaw zConsecOk
  dsimp only
  rw [zEq0Raw_eq, zGt0Raw_eq, zVal_zCrossRaw, zVal_zDotRaw,
    zVal_zSub, zVal_zSub, zVal_zSub, zVal_zSub,
    zVal_ptX hp, zVal_ptY hp, zVal_ptX hq, zVal_ptY hq, zVal_ptX hr, zVal_ptY hr]

private theorem polyZConsecOkRaw {p q r : List Bool → List Bool}
    (hp : IsPolyTime p) (hq : IsPolyTime q) (hr : IsPolyTime r) :
    IsPolyTime fun s => zConsecOkRaw (p s) (q s) (r s) := by
  have hux := polyZSub (polyPtX hp) (polyPtX hq)
  have huy := polyZSub (polyPtY hp) (polyPtY hq)
  have hwx := polyZSub (polyPtX hr) (polyPtX hq)
  have hwy := polyZSub (polyPtY hr) (polyPtY hq)
  have h := polyNotB (combine Bool.and (polyZEq0 (polyZCrossRaw hux huy hwx hwy))
    (polyZGt0 (polyZDotRaw hux huy hwx hwy)))
  convert h using 1
  funext s
  simp only [zConsecOkRaw]

private def ptCodeEqRaw (p q : List Bool) : Bool :=
  decide (decodeNat (firstFrame (firstFrame p)) = decodeNat (firstFrame (firstFrame q))) &&
    decide (decodeNat (afterFrame (firstFrame p)) = decodeNat (afterFrame (firstFrame q))) &&
    decide (decodeNat (firstFrame (afterFrame p)) = decodeNat (firstFrame (afterFrame q))) &&
    decide (decodeNat (afterFrame (afterFrame p)) = decodeNat (afterFrame (afterFrame q)))

private theorem ptCodeEqRaw_eq {pr qr : List Bool} {p q : PointCode}
    (hp : bitDecode pr = some p) (hq : bitDecode qr = some q) :
    ptCodeEqRaw pr qr = ptCodeEq p q := by
  obtain ⟨hp1, hp2⟩ := decode_pair_fields hp
  obtain ⟨hp11, hp12⟩ := decode_pair_fields hp1
  obtain ⟨hp21, hp22⟩ := decode_pair_fields hp2
  obtain ⟨hq1, hq2⟩ := decode_pair_fields hq
  obtain ⟨hq11, hq12⟩ := decode_pair_fields hq1
  obtain ⟨hq21, hq22⟩ := decode_pair_fields hq2
  have ep11 : decodeNat (firstFrame (firstFrame pr)) = p.1.1 := Option.some.inj hp11
  have ep12 : decodeNat (afterFrame (firstFrame pr)) = p.1.2 := Option.some.inj hp12
  have ep21 : decodeNat (firstFrame (afterFrame pr)) = p.2.1 := Option.some.inj hp21
  have ep22 : decodeNat (afterFrame (afterFrame pr)) = p.2.2 := Option.some.inj hp22
  have eq11 : decodeNat (firstFrame (firstFrame qr)) = q.1.1 := Option.some.inj hq11
  have eq12 : decodeNat (afterFrame (firstFrame qr)) = q.1.2 := Option.some.inj hq12
  have eq21 : decodeNat (firstFrame (afterFrame qr)) = q.2.1 := Option.some.inj hq21
  have eq22 : decodeNat (afterFrame (afterFrame qr)) = q.2.2 := Option.some.inj hq22
  simp [ptCodeEqRaw, ptCodeEq, ep11, ep12, ep21, ep22, eq11, eq12, eq21, eq22]

private theorem polyPtCodeEqRaw {p q : List Bool → List Bool}
    (hp : IsPolyTime p) (hq : IsPolyTime q) :
    IsPolyTime fun s => ptCodeEqRaw (p s) (q s) :=
  combine Bool.and
    (combine Bool.and
      (combine Bool.and
        (polyNatEq ((hp.comp polyFirstFrame).comp polyFirstFrame)
          ((hq.comp polyFirstFrame).comp polyFirstFrame))
        (polyNatEq ((hp.comp polyFirstFrame).comp polyAfterFrame)
          ((hq.comp polyFirstFrame).comp polyAfterFrame)))
      (polyNatEq ((hp.comp polyAfterFrame).comp polyFirstFrame)
        ((hq.comp polyAfterFrame).comp polyFirstFrame)))
    (polyNatEq ((hp.comp polyAfterFrame).comp polyAfterFrame)
      ((hq.comp polyAfterFrame).comp polyAfterFrame))

private def coordNeqRaw (p q : List Bool) : Bool :=
  !(zEqRaw (ptX p) (ptX q) && zEqRaw (ptY p) (ptY q))

private theorem coordNeqRaw_eq {pr qr : List Bool} {p q : PointCode}
    (hp : bitDecode pr = some p) (hq : bitDecode qr = some q) :
    coordNeqRaw pr qr = coordNeq p q := by
  simp [coordNeqRaw, coordNeq, zEqRaw_eq, zVal_ptX hp, zVal_ptY hp, zVal_ptX hq, zVal_ptY hq]

private theorem polyCoordNeqRaw {p q : List Bool → List Bool}
    (hp : IsPolyTime p) (hq : IsPolyTime q) :
    IsPolyTime fun s => coordNeqRaw (p s) (q s) :=
  polyNotB (combine Bool.and (polyZEq (polyPtX hp) (polyPtX hq))
    (polyZEq (polyPtY hp) (polyPtY hq)))

private def rotRaw (w : List Bool) : List Bool :=
  if w.isEmpty then [] else afterFrame w ++ delimit (firstFrame w)

private theorem polyRotRaw : IsPolyTime rotRaw :=
  polyIte polyIsEmpty (polyConst []) (polyAppend polyAfterFrame (polyFirstFrame.comp polyDelimit))

private theorem bitDecode_rotRaw {α : Type} [BitstringEncoding α] {w : List Bool} {l : List α}
    (hw : bitDecode (α := List α) w = some l) :
    bitDecode (α := List α) (rotRaw w) = some (rotList l) := by
  change (undelimitBlocks w).bind (List.mapM bitDecode) = some l at hw
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hw
  have hsound := Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb
  have hfa := List.mapM_eq_some_iff_forall₂.mp hm
  cases hfa with
  | nil =>
    have hw0 : w = [] := by simpa using hsound
    subst hw0
    rfl
  | @cons b a bs' l' hba hrest =>
    have hw' : w = delimit b ++ (bs'.map delimit).flatten := by simpa using hsound
    have hne : w.isEmpty = false := by
      rw [hw']
      cases b <;> rfl
    have hrot : rotRaw w = ((bs' ++ [b]).map delimit).flatten := by
      rw [rotRaw, hne]
      simp [hw']
    change (undelimitBlocks (rotRaw w)).bind (List.mapM bitDecode) = some (rotList (a :: l'))
    rw [hrot, undelimitBlocks_flatten_delimit, Option.bind_some]
    have hm' : (bs' ++ [b]).mapM (bitDecode (α := α)) = some (l' ++ [a]) := by
      rw [List.mapM_eq_some_iff_forall₂]
      clear hw hb hm hsound hw' hne hrot
      induction hrest with
      | nil => exact List.Forall₂.cons hba List.Forall₂.nil
      | cons hx _ ih => exact List.Forall₂.cons hx ih
    simpa [rotList] using hm'

private def eJ (e : List Bool) : List Bool := firstFrame e
private def eIdx (e : List Bool) : List Bool := firstFrame (afterFrame e)
private def eP (e : List Bool) : List Bool := firstFrame (afterFrame (afterFrame e))
private def eQ (e : List Bool) : List Bool := afterFrame (afterFrame (afterFrame e))

private theorem polyEJ {f : List Bool → List Bool} (hf : IsPolyTime f) :
    IsPolyTime fun s => eJ (f s) := hf.comp polyFirstFrame

private theorem polyEIdx {f : List Bool → List Bool} (hf : IsPolyTime f) :
    IsPolyTime fun s => eIdx (f s) := (hf.comp polyAfterFrame).comp polyFirstFrame

private theorem polyEP {f : List Bool → List Bool} (hf : IsPolyTime f) :
    IsPolyTime fun s => eP (f s) :=
  ((hf.comp polyAfterFrame).comp polyAfterFrame).comp polyFirstFrame

private theorem polyEQ {f : List Bool → List Bool} (hf : IsPolyTime f) :
    IsPolyTime fun s => eQ (f s) :=
  ((hf.comp polyAfterFrame).comp polyAfterFrame).comp polyAfterFrame

private theorem decode_entry_fields {r : List Bool} {e : Entry} (hr : bitDecode r = some e) :
    decodeNat (eJ r) = e.1 ∧ decodeNat (eIdx r) = e.2.1 ∧
      bitDecode (eP r) = some e.2.2.1 ∧ bitDecode (eQ r) = some e.2.2.2 := by
  obtain ⟨hj, h1⟩ := decode_pair_fields hr
  obtain ⟨hi, h2⟩ := decode_pair_fields h1
  obtain ⟨hp, hq⟩ := decode_pair_fields h2
  exact ⟨Option.some.inj hj, Option.some.inj hi, hp, hq⟩

private theorem three_le_iff_after2_nonempty {α : Type} [BitstringEncoding α] {x : List Bool}
    {l : List α} (hx : bitDecode (α := List α) x = some l) :
    (!(afterFrame (afterFrame x)).isEmpty) = decide (3 ≤ l.length) := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some l at hx
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hx
  have hsound := Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb
  have hlen : l.length = bs.length :=
    Cslib.Complexity.PolynomialEncoding.length_eq_of_mapM_eq_some bitDecode hm
  rw [hlen, hsound]
  have haf : ∀ p : List Bool, afterFrame (delimit p) = [] := fun p => by
    simpa using afterFrame_delimit p []
  match bs with
  | [] => rfl
  | [b0] => simp [haf]
  | [b0, b1] => simp [haf]
  | b0 :: b1 :: b2 :: rest =>
    simp only [List.map_cons, List.flatten_cons, afterFrame_delimit, List.length_cons]
    cases b2 <;> simp [delimit]

/-! ### Shoelace area sum loop -/

private def edgePosNegRaw (p q : List Bool) : List Bool :=
  zCrossRaw (ptX p) (ptY p) (ptX q) (ptY q)

private theorem polyEdgePosNegRaw {p q : List Bool → List Bool}
    (hp : IsPolyTime p) (hq : IsPolyTime q) :
    IsPolyTime fun s => edgePosNegRaw (p s) (q s) :=
  polyZCrossRaw (polyPtX hp) (polyPtY hp) (polyPtX hq) (polyPtY hq)

private theorem edgePosNegRaw_bitsVal {pr qr : List Bool} {p q : PointCode}
    (hp : bitDecode pr = some p) (hq : bitDecode qr = some q) :
    bitsVal (firstFrame (edgePosNegRaw pr qr)) = edgePos p q ∧
      bitsVal (afterFrame (edgePosNegRaw pr qr)) = edgeNeg p q := by
  obtain ⟨hp1, hp2⟩ := decode_pair_fields hp
  obtain ⟨hp11, hp12⟩ := decode_pair_fields hp1
  obtain ⟨hp21, hp22⟩ := decode_pair_fields hp2
  obtain ⟨hq1, hq2⟩ := decode_pair_fields hq
  obtain ⟨hq11, hq12⟩ := decode_pair_fields hq1
  obtain ⟨hq21, hq22⟩ := decode_pair_fields hq2
  have ep11 : decodeNat (firstFrame (firstFrame pr)) = p.1.1 := Option.some.inj hp11
  have ep12 : decodeNat (afterFrame (firstFrame pr)) = p.1.2 := Option.some.inj hp12
  have ep21 : decodeNat (firstFrame (afterFrame pr)) = p.2.1 := Option.some.inj hp21
  have ep22 : decodeNat (afterFrame (afterFrame pr)) = p.2.2 := Option.some.inj hp22
  have eq11 : decodeNat (firstFrame (firstFrame qr)) = q.1.1 := Option.some.inj hq11
  have eq12 : decodeNat (afterFrame (firstFrame qr)) = q.1.2 := Option.some.inj hq12
  have eq21 : decodeNat (firstFrame (afterFrame qr)) = q.2.1 := Option.some.inj hq21
  have eq22 : decodeNat (afterFrame (afterFrame qr)) = q.2.2 := Option.some.inj hq22
  simp only [edgePosNegRaw, zCrossRaw, zSub, zMul, ptX, ptY, normZ, zPack,
    firstFrame_delimit, afterFrame_delimit, bitsVal_addBits, bitsVal_mulBits,
    bitsVal_normalizeNat, ep11, ep12, ep21, ep22, eq11, eq12, eq21, eq22, edgePos, edgeNeg,
    and_self]

private def stepSum (s : List Bool) : List Bool :=
  let rest := firstFrame s
  let posAcc := firstFrame (afterFrame s)
  let negAcc := afterFrame (afterFrame s)
  if rest.isEmpty then s
  else
    let e := firstFrame rest
    let c := edgePosNegRaw (eP e) (eQ e)
    delimit (afterFrame rest) ++
      (delimit (addFixed posAcc (firstFrame c)) ++ addFixed negAcc (afterFrame c))

private theorem stepSum_nil (posAcc negAcc : List Bool) :
    stepSum (delimit [] ++ (delimit posAcc ++ negAcc)) =
      delimit [] ++ (delimit posAcc ++ negAcc) := by
  simp [stepSum]

private theorem length_stepSum (s : List Bool) : (stepSum s).length ≤ s.length + 2 := by
  unfold stepSum
  dsimp only
  cases he : (firstFrame s).isEmpty with
  | true => simp
  | false =>
    have h1 := length_frames s
    have h2 := length_frames (afterFrame s)
    have h3 := length_afterFrame_le (firstFrame s)
    simp only [Bool.false_eq_true, ↓reduceIte, List.length_append, length_delimit, length_addFixed]
    omega

private theorem polyStepSum : IsPolyTime stepSum := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hpos := hA.comp hF
  have hneg := hA.comp hA
  have he := hF.comp hF
  have hc := polyEdgePosNegRaw (polyEP he) (polyEQ he)
  have h := polyIte (hF.comp polyIsEmpty) polyId
    (polyPack (hF.comp hA) (polyPack (polyAddFixed hpos (hc.comp hF))
      (polyAddFixed hneg (hc.comp hA))))
  convert h using 1
  funext s
  simp only [stepSum, Function.comp_apply]

private theorem stepSum_iterate {bs : List (List Bool)} {es : Certificate}
    (hfa : List.Forall₂ (fun b e => bitDecode b = some e) bs es) :
    ∀ (posAcc negAcc : List Bool) (k L : ℕ),
      bs.length ≤ k → posAcc.length = L → negAcc.length = L →
      bitsVal posAcc + (es.map fun e => edgePos e.2.2.1 e.2.2.2).sum < 2 ^ L →
      bitsVal negAcc + (es.map fun e => edgeNeg e.2.2.1 e.2.2.2).sum < 2 ^ L →
        ∃ posOut negOut,
          stepSum^[k] (delimit (bs.map delimit).flatten ++ (delimit posAcc ++ negAcc)) =
            delimit [] ++ (delimit posOut ++ negOut) ∧
          bitsVal posOut = bitsVal posAcc + (es.map fun e => edgePos e.2.2.1 e.2.2.2).sum ∧
          bitsVal negOut = bitsVal negAcc + (es.map fun e => edgeNeg e.2.2.1 e.2.2.2).sum := by
  induction hfa with
  | nil =>
    intro posAcc negAcc k _ _ _ _ _ _
    refine ⟨posAcc, negAcc, ?_, by simp, by simp⟩
    simpa using Function.iterate_fixed (stepSum_nil posAcc negAcc) k
  | @cons b e bs' es' hbe hrest ih =>
    intro posAcc negAcc k L hk hpl hnl hposLt hnegLt
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by simp at hk; omega : k ≠ 0)
    rw [Function.iterate_succ_apply]
    have hne : (delimit b ++ (bs'.map delimit).flatten).isEmpty = false := by
      cases b <;> rfl
    have hstep : stepSum (delimit ((b :: bs').map delimit).flatten ++ (delimit posAcc ++ negAcc)) =
        delimit (bs'.map delimit).flatten ++
          (delimit (addFixed posAcc (firstFrame (edgePosNegRaw (eP b) (eQ b)))) ++
            addFixed negAcc (afterFrame (edgePosNegRaw (eP b) (eQ b)))) := by
      unfold stepSum
      simp only [List.map_cons, List.flatten_cons, firstFrame_delimit, afterFrame_delimit,
        hne, Bool.false_eq_true, ↓reduceIte]
    rw [hstep]
    obtain ⟨-, -, hp, hq⟩ := decode_entry_fields hbe
    obtain ⟨hc1, hc2⟩ := edgePosNegRaw_bitsVal hp hq
    simp only [List.map_cons, List.sum_cons] at hposLt hnegLt ⊢
    have hposVal : bitsVal (addFixed posAcc (firstFrame (edgePosNegRaw (eP b) (eQ b)))) =
        bitsVal posAcc + edgePos e.2.2.1 e.2.2.2 := by
      rw [bitsVal_addFixed (by rw [hpl, hc1]; omega), hc1]
    have hnegVal : bitsVal (addFixed negAcc (afterFrame (edgePosNegRaw (eP b) (eQ b)))) =
        bitsVal negAcc + edgeNeg e.2.2.1 e.2.2.2 := by
      rw [bitsVal_addFixed (by rw [hnl, hc2]; omega), hc2]
    obtain ⟨posOut, negOut, hr, hpo, hno⟩ := ih
      (addFixed posAcc (firstFrame (edgePosNegRaw (eP b) (eQ b))))
      (addFixed negAcc (afterFrame (edgePosNegRaw (eP b) (eQ b)))) k L
      (by simp at hk; omega) (by rw [length_addFixed, hpl]) (by rw [length_addFixed, hnl])
      (by rw [hposVal]; omega) (by rw [hnegVal]; omega)
    refine ⟨posOut, negOut, hr, ?_, ?_⟩
    · rw [hpo, hposVal]; omega
    · rw [hno, hnegVal]; omega

private def sumEdgesRaw (x w : List Bool) : List Bool :=
  let z := zerosOf (x ++ (x ++ (x ++ [false, false, false, false])))
  let t := delimit w ++ (delimit z ++ z)
  afterFrame (stepSum^[(bitEncode t).length + 1] t)

private theorem polySumEdgesRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => sumEdgesRaw (X s) (W s) := by
  have hz := (polyAppend hX (polyAppend hX (polyAppend hX
    (polyConst [false, false, false, false])))).comp polyZerosOf
  have hinit := polyPack hW (polyPack hz hz)
  have hiter := IsPolyTime.iterate polyStepSum 6 fun t => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := length_stepSum t
    omega
  exact (hinit.comp hiter).comp polyAfterFrame

private def areaCheckRaw (x w : List Bool) : Bool :=
  let A := afterFrame x
  let aPos := normalizeNat (firstFrame (firstFrame A))
  let aNeg := normalizeNat (afterFrame (firstFrame A))
  let aDen := normalizeNat (afterFrame A)
  let pn := sumEdgesRaw x w
  let P := firstFrame pn
  let N := afterFrame pn
  let twoAPos := false :: aPos
  let twoANeg := false :: aNeg
  let dP := mulBits aDen P
  let dN := mulBits aDen N
  decide (bitsVal (addBits twoAPos dN) ≤ bitsVal (addBits twoANeg dP)) ||
    decide (bitsVal (addBits twoAPos dP) ≤ bitsVal (addBits twoANeg dN))

private theorem polyAreaCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => areaCheckRaw (X s) (W s) := by
  have hA := hX.comp polyAfterFrame
  have haPos := ((hA.comp polyFirstFrame).comp polyFirstFrame).comp isPolyTime_normalizeNat
  have haNeg := ((hA.comp polyFirstFrame).comp polyAfterFrame).comp isPolyTime_normalizeNat
  have haDen := (hA.comp polyAfterFrame).comp isPolyTime_normalizeNat
  have hpn := polySumEdgesRaw hX hW
  have hP := hpn.comp polyFirstFrame
  have hN := hpn.comp polyAfterFrame
  have h2Pos := polyAppend (polyConst [false]) haPos
  have h2Neg := polyAppend (polyConst [false]) haNeg
  have hdP := polyMulBits haDen hP
  have hdN := polyMulBits haDen hN
  exact combine Bool.or (polyBitsLe (polyAddBits h2Pos hdN) (polyAddBits h2Neg hdP))
    (polyBitsLe (polyAddBits h2Pos hdP) (polyAddBits h2Neg hdN))

private theorem areaCheckRaw_eq {x w : List Bool} {i : MinimumAreaPolygonalizationInstance}
    {c : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some c)
    (hstruct : checkStruct i c = true) :
    areaCheckRaw x w = checkArea i c := by
  obtain ⟨Pbits, Abits, rfl, hPbits, hAbits⟩ :=
    Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
  obtain ⟨hAn, hAd⟩ := decode_pair_fields hAbits
  obtain ⟨hAp, hAm⟩ := decode_pair_fields hAn
  have eAp : decodeNat (firstFrame (firstFrame Abits)) = i.2.1.1 := Option.some.inj hAp
  have eAm : decodeNat (afterFrame (firstFrame Abits)) = i.2.1.2 := Option.some.inj hAm
  have eAd : decodeNat (afterFrame Abits) = i.2.2 := Option.some.inj hAd
  change (undelimitBlocks w).bind (List.mapM bitDecode) = some c at hw
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hw
  have hsound := Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb
  have hfa := List.mapM_eq_some_iff_forall₂.mp hm
  obtain ⟨hlenC, -, -, hprop⟩ := checkStruct_props hstruct
  have hXlen : Pbits.length + 1 ≤ (delimit Pbits ++ Abits).length := by
    simp only [List.length_append, length_delimit]
    omega
  set X := (delimit Pbits ++ Abits).length
  have hptLt : ∀ p ∈ i.1,
      p.1.1 < 2 ^ X ∧ p.1.2 < 2 ^ X ∧ p.2.1 < 2 ^ X ∧ p.2.2 < 2 ^ X := by
    intro p hp
    obtain ⟨s1, s2, s3, s4⟩ := decoded_list_point_sizes hPbits p hp
    exact ⟨Nat.size_le.mp (s1.trans hXlen), Nat.size_le.mp (s2.trans hXlen),
      Nat.size_le.mp (s3.trans hXlen), Nat.size_le.mp (s4.trans hXlen)⟩
  have hmem : ∀ e ∈ c, e.2.2.1 ∈ i.1 ∧ e.2.2.2 ∈ i.1 := by
    intro e he
    rw [List.mem_iff_getElem] at he
    obtain ⟨k, hk, rfl⟩ := he
    have hk' : k < i.1.length := by omega
    obtain ⟨-, ⟨hlt, hp1⟩, hp2⟩ := hprop ⟨k, hk'⟩
    have hq_mem : (c[(finRotate i.1.length ⟨k, hk'⟩).val]'(by omega)).2.2.1 ∈ i.1 := by
      obtain ⟨-, ⟨hlt2, hp2'⟩, -⟩ := hprop (finRotate i.1.length ⟨k, hk'⟩)
      rw [hp2']
      exact List.getElem_mem hlt2
    exact ⟨hp1 ▸ List.getElem_mem hlt, hp2 ▸ hq_mem⟩
  have hedgeLt : ∀ e ∈ c,
      edgePos e.2.2.1 e.2.2.2 < 2 ^ (2 * X + 2) ∧ edgeNeg e.2.2.1 e.2.2.2 < 2 ^ (2 * X + 2) := by
    intro e he
    obtain ⟨hp, hq⟩ := hmem e he
    obtain ⟨p1, p2, p3, p4⟩ := hptLt _ hp
    obtain ⟨q1, q2, q3, q4⟩ := hptLt _ hq
    have hm1 : e.2.2.1.1.1 * e.2.2.2.2.1 < 2 ^ (2 * X) := by
      rw [two_mul, pow_add]; exact Nat.mul_lt_mul'' p1 q3
    have hm2 : e.2.2.1.1.2 * e.2.2.2.2.2 < 2 ^ (2 * X) := by
      rw [two_mul, pow_add]; exact Nat.mul_lt_mul'' p2 q4
    have hm3 : e.2.2.2.1.1 * e.2.2.1.2.2 < 2 ^ (2 * X) := by
      rw [two_mul, pow_add]; exact Nat.mul_lt_mul'' q1 p4
    have hm4 : e.2.2.2.1.2 * e.2.2.1.2.1 < 2 ^ (2 * X) := by
      rw [two_mul, pow_add]; exact Nat.mul_lt_mul'' q2 p3
    have hn1 : e.2.2.1.1.1 * e.2.2.2.2.2 < 2 ^ (2 * X) := by
      rw [two_mul, pow_add]; exact Nat.mul_lt_mul'' p1 q4
    have hn2 : e.2.2.1.1.2 * e.2.2.2.2.1 < 2 ^ (2 * X) := by
      rw [two_mul, pow_add]; exact Nat.mul_lt_mul'' p2 q3
    have hn3 : e.2.2.2.1.1 * e.2.2.1.2.1 < 2 ^ (2 * X) := by
      rw [two_mul, pow_add]; exact Nat.mul_lt_mul'' q1 p3
    have hn4 : e.2.2.2.1.2 * e.2.2.1.2.2 < 2 ^ (2 * X) := by
      rw [two_mul, pow_add]; exact Nat.mul_lt_mul'' q2 p4
    have h4 : 2 ^ (2 * X + 2) = 4 * 2 ^ (2 * X) := by rw [pow_add]; ring
    simp only [edgePos, edgeNeg]
    omega
  have hsumBound : ∀ (g : Entry → ℕ), (∀ e ∈ c, g e < 2 ^ (2 * X + 2)) →
      (c.map g).sum < 2 ^ (3 * X + 4) := by
    intro g hg
    have h1 : ∀ (l : List Entry), (∀ e ∈ l, g e < 2 ^ (2 * X + 2)) →
        (l.map g).sum ≤ l.length * 2 ^ (2 * X + 2) := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons e t ih =>
        intro hl
        have he := hl e (by simp)
        have ht := ih (fun e' he' => hl e' (by simp [he']))
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
        omega
    have h1c := h1 c hg
    have hcl : c.length < 2 ^ X := by
      have hlenP := Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hPbits
      have hlt2 : X < 2 ^ X := Nat.lt_two_pow_self
      omega
    have h2 : c.length * 2 ^ (2 * X + 2) < 2 ^ X * 2 ^ (2 * X + 2) :=
      Nat.mul_lt_mul_of_pos_right hcl (by positivity)
    have h3 : 2 ^ X * 2 ^ (2 * X + 2) ≤ 2 ^ (3 * X + 4) := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hposLt := hsumBound (fun e => edgePos e.2.2.1 e.2.2.2) fun e he => (hedgeLt e he).1
  have hnegLt := hsumBound (fun e => edgeNeg e.2.2.1 e.2.2.2) fun e he => (hedgeLt e he).2
  set z := zerosOf ((delimit Pbits ++ Abits) ++
    ((delimit Pbits ++ Abits) ++ ((delimit Pbits ++ Abits) ++ [false, false, false, false])))
  have hzLen : z.length = 3 * X + 4 := by
    have hXdef : X = (delimit Pbits).length + Abits.length := List.length_append
    simp only [z, zerosOf_eq, List.length_replicate, List.length_append, List.length_cons,
      List.length_nil]
    omega
  have hzVal : bitsVal z = 0 := by simp [z, zerosOf_eq, bitsVal_replicate_false]
  set t := delimit w ++ (delimit z ++ z)
  have hbk : bs.length ≤ (bitEncode t).length + 1 := by
    have hbl := Cslib.Complexity.PolynomialEncoding.blocks_length_le hb
    rw [length_bitEncode_bits]
    simp only [t, List.length_append, length_delimit]
    omega
  have hsum : sumEdgesRaw (delimit Pbits ++ Abits) w =
      afterFrame (stepSum^[(bitEncode t).length + 1]
        (delimit (bs.map delimit).flatten ++ (delimit z ++ z))) := by
    simp only [sumEdgesRaw, t, z, hsound]
  obtain ⟨posOut, negOut, hiter, hposOut, hnegOut⟩ := stepSum_iterate hfa z z
    ((bitEncode t).length + 1) (3 * X + 4) hbk hzLen hzLen
    (by rw [hzVal, Nat.zero_add]; exact hposLt) (by rw [hzVal, Nat.zero_add]; exact hnegLt)
  rw [hzVal, Nat.zero_add] at hposOut hnegOut
  have hpn : sumEdgesRaw (delimit Pbits ++ Abits) w = delimit posOut ++ negOut := by
    rw [hsum, hiter, afterFrame_delimit]
  simp only [areaCheckRaw, afterFrame_delimit, hpn, firstFrame_delimit, checkArea]
  rw [Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, decide_eq_true_eq, bitsVal_addBits, bitsVal_mulBits,
    bitsVal_cons, Bool.toNat_false, Nat.zero_add, bitsVal_normalizeNat, eAp, eAm, eAd,
    hposOut, hnegOut]

/-! ### Complete raw verifier and polynomial-time proof -/

private def checkStructRaw (x w : List Bool) : Bool :=
  let pts := firstFrame x
  let A := afterFrame x
  !(afterFrame (afterFrame pts)).isEmpty && !(afterFrame A).isEmpty &&
    all2 (fun _ _ _ => true) [] w pts &&
    (!w.isEmpty && (eJ (firstFrame w)).isEmpty) &&
    allF (fun ps e => frameLt (eIdx e) ps && ptCodeEqRaw (eP e) (frameAt (eIdx e) ps)) pts w &&
    all2 (fun ps e1 e2 => ptCodeEqRaw (eQ e1) (eP e2) &&
      if frameLt (incCanon (normalizeNat (eJ e1))) ps then
        decide (decodeNat (eJ e2) = decodeNat (incCanon (normalizeNat (eJ e1))))
      else (eJ e2).isEmpty) pts w (rotRaw w)

private def edgePairOkRaw (pts e1 e2 : List Bool) : Bool :=
  let j := eJ e1
  let k := eJ e2
  let j1 := incCanon (normalizeNat j)
  let k1 := incCanon (normalizeNat k)
  if decide (decodeNat j = decodeNat k) then true
  else if decide (decodeNat j1 = decodeNat k) || (k.isEmpty && !frameLt j1 pts) then
    zConsecOkRaw (eP e1) (eQ e1) (eQ e2)
  else if decide (decodeNat k1 = decodeNat j) || (j.isEmpty && !frameLt k1 pts) then true
  else !zSegInterRaw (eP e1) (eQ e1) (eP e2) (eQ e2)

private def checkSimpleRaw (x w : List Bool) : Bool :=
  let pts := firstFrame x
  allF (fun _ e => coordNeqRaw (eP e) (eQ e)) [] w &&
    allF (fun c e1 => allF (fun c' e2 => edgePairOkRaw (firstFrame c') (afterFrame c') e2)
      (delimit (firstFrame c) ++ e1) (afterFrame c)) (delimit pts ++ w) w

private def checkRaw (x w : List Bool) : Bool :=
  checkStructRaw x w && checkSimpleRaw x w && areaCheckRaw x w

private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := MinimumAreaPolygonalizationInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && checkRaw q.1 q.2

private theorem checkStructRaw_eq {x w : List Bool} {i : MinimumAreaPolygonalizationInstance}
    {c : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    checkStructRaw x w = checkStruct i c := by
  obtain ⟨hP, hA⟩ := decode_pair_fields hx
  obtain ⟨-, hAd⟩ := decode_pair_fields hA
  have eAd : decodeNat (afterFrame (afterFrame x)) = i.2.2 := Option.some.inj hAd
  have h3 := three_le_iff_after2_nonempty hP
  have hden : (!(afterFrame (afterFrame x)).isEmpty) = decide (0 < i.2.2) := by
    rw [Bool.eq_iff_iff]
    simp only [Bool.not_eq_true', List.isEmpty_eq_false_iff, decide_eq_true_eq, Nat.pos_iff_ne_zero,
      ne_eq, ← eAd, decodeNat_eq_zero_iff]
  have hfirst : (!w.isEmpty && (eJ (firstFrame w)).isEmpty) = firstZero c := by
    have hw_eq : (undelimitBlocks w).bind (List.mapM bitDecode) = some c := hw
    obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hw_eq
    have hsound := Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb
    have hfa := List.mapM_eq_some_iff_forall₂.mp hm
    cases hfa with
    | nil =>
      have hw0 : w = [] := by simpa using hsound
      simp [hw0, firstZero]
    | @cons b e bs' c' hbe _ =>
      have hw' : w = delimit b ++ (bs'.map delimit).flatten := by simpa using hsound
      have hne : w.isEmpty = false := by rw [hw']; cases b <;> rfl
      obtain ⟨ej, -, -, -⟩ := decode_entry_fields hbe
      rw [hne, hw']
      simp only [Bool.not_false, Bool.true_and, firstFrame_delimit, firstZero]
      rw [Bool.eq_iff_iff]
      simp only [List.isEmpty_iff, decide_eq_true_eq, ← ej, decodeNat_eq_zero_iff]
  have hlenEq : all2 (fun _ _ _ => true) [] w (firstFrame x) = decide (c.length = i.1.length) := by
    rw [all2_decode hw hP (Q := fun _ _ => true) (fun _ _ _ _ _ _ => rfl)]
    simp
  have hpts : allF (fun ps e => frameLt (eIdx e) ps && ptCodeEqRaw (eP e) (frameAt (eIdx e) ps))
      (firstFrame x) w =
      (c.all fun e => decide (e.2.1 < i.1.length) &&
        ptCodeEq e.2.2.1 (i.1.getD e.2.1 ((0, 0), (0, 0)))) := by
    refine allF_decode hw fun b e hbe => ?_
    obtain ⟨-, ei, hp, -⟩ := decode_entry_fields hbe
    rw [frameLt_decode hP, ei]
    by_cases hlt : e.2.1 < i.1.length
    · have hat := frameAt_decode hP (ei.symm ▸ hlt)
      simp only [ei] at hat
      simp only [hlt, decide_true, Bool.true_and, ptCodeEqRaw_eq hp hat,
        List.getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    · simp [hlt]
  have hrotW := bitDecode_rotRaw hw
  have hrot : all2 (fun ps e1 e2 => ptCodeEqRaw (eQ e1) (eP e2) &&
      if frameLt (incCanon (normalizeNat (eJ e1))) ps then
        decide (decodeNat (eJ e2) = decodeNat (incCanon (normalizeNat (eJ e1))))
      else (eJ e2).isEmpty) (firstFrame x) w (rotRaw w) =
      ((c.zip (rotList c)).all fun p => ptCodeEq p.1.2.2.2 p.2.2.2.1 &&
        (if p.1.1 + 1 < i.1.length then decide (p.2.1 = p.1.1 + 1) else decide (p.2.1 = 0))) := by
    rw [all2_decode hw hrotW (Q := fun e1 e2 => ptCodeEq e1.2.2.2 e2.2.2.1 &&
        if e1.1 + 1 < i.1.length then decide (e2.1 = e1.1 + 1) else decide (e2.1 = 0))]
    · simp [length_rotList]
    · intro b1 b2 e1 e2 hb1 hb2
      obtain ⟨ej1, -, -, hq1⟩ := decode_entry_fields hb1
      obtain ⟨ej2, -, hp2, -⟩ := decode_entry_fields hb2
      rw [ptCodeEqRaw_eq hq1 hp2, frameLt_decode hP, decodeNat_incCanon, ej1, ej2]
      by_cases hlt : e1.1 + 1 < i.1.length
      · simp [hlt]
      · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
        congr 1
        rw [Bool.eq_iff_iff]
        simp only [List.isEmpty_iff, decide_eq_true_eq, ← ej2, decodeNat_eq_zero_iff]
  simp only [checkStructRaw, checkStruct, h3, hden, hlenEq, hfirst, hpts, hrot]

private theorem edgePairOkRaw_eq {ps b1 b2 : List Bool} {pts : List PointCode} {e1 e2 : Entry}
    (hP : bitDecode ps = some pts) (h1 : bitDecode b1 = some e1) (h2 : bitDecode b2 = some e2) :
    edgePairOkRaw ps b1 b2 = edgePairOk pts.length e1 e2 := by
  obtain ⟨ej1, -, hp1, hq1⟩ := decode_entry_fields h1
  obtain ⟨ej2, -, hp2, hq2⟩ := decode_entry_fields h2
  have hk0 : (eJ b2).isEmpty = decide (e2.1 = 0) := by
    rw [Bool.eq_iff_iff]; simp [← ej2, decodeNat_eq_zero_iff]
  have hj0 : (eJ b1).isEmpty = decide (e1.1 = 0) := by
    rw [Bool.eq_iff_iff]; simp [← ej1, decodeNat_eq_zero_iff]
  simp only [edgePairOkRaw, edgePairOk, ej1, ej2, decodeNat_incCanon, frameLt_decode hP, hk0, hj0,
    zConsecOkRaw_eq hp1 hq1 hq2, zSegInterRaw_eq hp1 hq1 hp2 hq2]
  by_cases heq : e1.1 = e2.1
  · simp [heq]
  · simp only [heq, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hbr1 : (decide (e1.1 + 1 = e2.1) || (decide (e2.1 = 0) && !decide (e1.1 + 1 < pts.length)))
        = decide (e1.1 + 1 = e2.1 ∨ (e2.1 = 0 ∧ ¬e1.1 + 1 < pts.length)) := by
      rw [Bool.eq_iff_iff]; simp
    have hbr2 : (decide (e2.1 + 1 = e1.1) || (decide (e1.1 = 0) && !decide (e2.1 + 1 < pts.length)))
        = decide (e2.1 + 1 = e1.1 ∨ (e1.1 = 0 ∧ ¬e2.1 + 1 < pts.length)) := by
      rw [Bool.eq_iff_iff]; simp
    rw [hbr1, hbr2]
    by_cases hc1 : e1.1 + 1 = e2.1 ∨ (e2.1 = 0 ∧ ¬e1.1 + 1 < pts.length)
    · simp only [hc1, decide_true, ↓reduceIte]
    · simp only [hc1, decide_false, Bool.false_eq_true, ↓reduceIte]
      by_cases hc2 : e2.1 + 1 = e1.1 ∨ (e1.1 = 0 ∧ ¬e2.1 + 1 < pts.length)
      · simp only [hc2, decide_true, ↓reduceIte]
      · simp only [hc2, decide_false, Bool.false_eq_true, ↓reduceIte]

private theorem checkSimpleRaw_eq {x w : List Bool} {i : MinimumAreaPolygonalizationInstance}
    {c : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    checkSimpleRaw x w = checkSimple i c := by
  obtain ⟨hP, -⟩ := decode_pair_fields hx
  have h1 : allF (fun _ e => coordNeqRaw (eP e) (eQ e)) [] w =
      (c.all fun e => coordNeq e.2.2.1 e.2.2.2) := by
    refine allF_decode hw fun b e hbe => ?_
    obtain ⟨-, -, hp, hq⟩ := decode_entry_fields hbe
    exact coordNeqRaw_eq hp hq
  have h2 : allF (fun ctx e1 =>
      allF (fun ctx' e2 => edgePairOkRaw (firstFrame ctx') (afterFrame ctx') e2)
        (delimit (firstFrame ctx) ++ e1) (afterFrame ctx))
      (delimit (firstFrame x) ++ w) w =
      (c.all fun e1 => c.all fun e2 => edgePairOk i.1.length e1 e2) := by
    refine allF_decode hw fun b1 e1 h1 => ?_
    simp only [firstFrame_delimit, afterFrame_delimit]
    refine allF_decode hw fun b2 e2 h2 => ?_
    simp only [firstFrame_delimit, afterFrame_delimit]
    exact edgePairOkRaw_eq hP h1 h2
  simp only [checkSimpleRaw, checkSimple, h1, h2]

private theorem checkRaw_eq {x w : List Bool} {i : MinimumAreaPolygonalizationInstance}
    {c : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    checkRaw x w = check i c := by
  simp only [checkRaw, check, checkStructRaw_eq hx hw, checkSimpleRaw_eq hx hw]
  cases hs : checkStruct i c with
  | false => simp
  | true => simp [areaCheckRaw_eq hx hw hs]

private theorem polyCheckStructRaw {X W : List Bool → List Bool}
    (hX : IsPolyTime X) (hW : IsPolyTime W) :
    IsPolyTime fun s => checkStructRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hpts := hX.comp hF
  have hAt := hX.comp hA
  have h3 := polyNotB (((hpts.comp hA).comp hA).comp polyIsEmpty)
  have hden := polyNotB ((hAt.comp hA).comp polyIsEmpty)
  have hlen := polyAll2 (P := fun _ _ _ => true)
    (polyHead (polyConst [true])) (polyConst []) hW hpts
  have hfirst := combine Bool.and (polyNotB (hW.comp polyIsEmpty))
    ((polyEJ (hW.comp hF)).comp polyIsEmpty)
  have hptStep : IsPolyTime fun s =>
      frameLt (eIdx (afterFrame s)) (firstFrame s) &&
        ptCodeEqRaw (eP (afterFrame s)) (frameAt (eIdx (afterFrame s)) (firstFrame s)) :=
    combine Bool.and (polyFrameLt (polyEIdx hA) hF)
      (polyPtCodeEqRaw (polyEP hA) (polyFrameAt (polyEIdx hA) hF))
  have hptsAll := polyAllF
    (P := fun ps e => frameLt (eIdx e) ps && ptCodeEqRaw (eP e) (frameAt (eIdx e) ps))
    hptStep hpts hW
  have hE1 := hA.comp hF
  have hE2 := hA.comp hA
  have hJ1Inc := ((polyEJ hE1).comp isPolyTime_normalizeNat).comp polyIncCanon
  have hrotStep : IsPolyTime fun s =>
      ptCodeEqRaw (eQ (firstFrame (afterFrame s))) (eP (afterFrame (afterFrame s))) &&
        if frameLt (incCanon (normalizeNat (eJ (firstFrame (afterFrame s))))) (firstFrame s) then
          decide (decodeNat (eJ (afterFrame (afterFrame s))) =
            decodeNat (incCanon (normalizeNat (eJ (firstFrame (afterFrame s))))))
        else (eJ (afterFrame (afterFrame s))).isEmpty :=
    combine Bool.and (polyPtCodeEqRaw (polyEQ hE1) (polyEP hE2))
      (polyIteB (polyFrameLt hJ1Inc hF) (polyNatEq (polyEJ hE2) hJ1Inc)
        ((polyEJ hE2).comp polyIsEmpty))
  have hrotAll := polyAll2
    (P := fun ps e1 e2 => ptCodeEqRaw (eQ e1) (eP e2) &&
      if frameLt (incCanon (normalizeNat (eJ e1))) ps then
        decide (decodeNat (eJ e2) = decodeNat (incCanon (normalizeNat (eJ e1))))
      else (eJ e2).isEmpty)
    hrotStep hpts hW (hW.comp polyRotRaw)
  exact combine Bool.and
    (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and h3 hden) hlen) hfirst)
      hptsAll) hrotAll

private theorem polyCheckSimpleRaw {X W : List Bool → List Bool}
    (hX : IsPolyTime X) (hW : IsPolyTime W) :
    IsPolyTime fun s => checkSimpleRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hpts := hX.comp hF
  have hne := polyAllF (P := fun _ e => coordNeqRaw (eP e) (eQ e))
    (polyCoordNeqRaw (polyEP hA) (polyEQ hA)) (polyConst []) hW
  have hP' := hF.comp hF
  have hE1 := hF.comp hA
  have hE2 := hA
  have hJ := polyEJ hE1
  have hK := polyEJ hE2
  have hJ1 := (hJ.comp isPolyTime_normalizeNat).comp polyIncCanon
  have hK1 := (hK.comp isPolyTime_normalizeNat).comp polyIncCanon
  have hTrue : IsPolyTime fun _ : List Bool => true := polyHead (polyConst [true])
  have hInner : IsPolyTime fun s =>
      edgePairOkRaw (firstFrame (firstFrame s)) (afterFrame (firstFrame s)) (afterFrame s) :=
    polyIteB (polyNatEq hJ hK) hTrue
      (polyIteB
        (combine Bool.or (polyNatEq hJ1 hK)
          (combine Bool.and (hK.comp polyIsEmpty) (polyNotB (polyFrameLt hJ1 hP'))))
        (polyZConsecOkRaw (polyEP hE1) (polyEQ hE1) (polyEQ hE2))
        (polyIteB
          (combine Bool.or (polyNatEq hK1 hJ)
            (combine Bool.and (hJ.comp polyIsEmpty) (polyNotB (polyFrameLt hK1 hP'))))
          hTrue
          (polyNotB (polyZSegInterRaw (polyEP hE1) (polyEQ hE1) (polyEP hE2) (polyEQ hE2)))))
  have hOuter : IsPolyTime fun s =>
      allF (fun c' e2 => edgePairOkRaw (firstFrame c') (afterFrame c') e2)
        (delimit (firstFrame (firstFrame s)) ++ afterFrame s) (afterFrame (firstFrame s)) :=
    polyAllF (P := fun c' e2 => edgePairOkRaw (firstFrame c') (afterFrame c') e2)
      hInner (polyPack (hF.comp hF) hA) (hF.comp hA)
  have hpairs := polyAllF
    (P := fun c e1 => allF (fun c' e2 => edgePairOkRaw (firstFrame c') (afterFrame c') e2)
      (delimit (firstFrame c) ++ e1) (afterFrame c))
    hOuter (polyPack hpts hW) hW
  exact combine Bool.and hne hpairs

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hPt : PolyDecodable PointCode :=
    polyDecodable_prod (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
      (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have hInst : PolyDecodable MinimumAreaPolygonalizationInstance :=
    polyDecodable_prod (polyDecodable_list hPt)
      (polyDecodable_prod (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
        polyDecodable_nat)
  have hCert : PolyDecodable Certificate :=
    polyDecodable_list (polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod polyDecodable_nat (polyDecodable_prod hPt hPt)))
  have hcheck := combine Bool.and (combine Bool.and (polyCheckStructRaw hX hW)
    (polyCheckSimpleRaw hX hW)) (polyAreaCheckRaw hX hW)
  have h := combine Bool.and (combine Bool.and (hInst _ hX) (hCert _ hW)) hcheck
  refine polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, verify, checkRaw]

/-- **MAXIMUM AREA POLYGONALIZATION belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem maximumAreaPolygonalization_mem_NP :
    maximumAreaPolygonalizationDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 93 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := MinimumAreaPolygonalizationInstance) x with
  | none =>
    simp [maximumAreaPolygonalizationDec, verify, hx]
  | some i =>
    simp only [maximumAreaPolygonalizationDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, σ, hsimp, hbound⟩
      refine ⟨bitEncode (certOf i.1 σ), ?_, ?_⟩
      · simpa using length_certOf_le_of_decode hx σ
      · simp only [verify, hx, bitDecode_bitEncode, Option.isSome_some, Bool.true_and,
          checkRaw_eq hx (bitDecode_bitEncode _)]
        exact check_complete hw hsimp hbound
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify, hw] at hv
      | some c =>
        simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, checkRaw_eq hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization
