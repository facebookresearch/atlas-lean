/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.StripPackingDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Tactic.Linarith
import MathlibExt.Computability.TuringMachine.Iteration
import MathlibExt.Computability.TuringMachine.Recursive.OfTM2

/-!
# STRIP PACKING belongs to NP

A certificate for a strip packing instance `(R, W, H)` is the list of lower-left placement
coordinates `placements : List (ℕ × ℕ)` of the rectangles in `R`. Every feasible placement
satisfies `x_j ≤ W` and `y_j ≤ H`, so each encoded coordinate has length at most the bit length of
`W` or `H`, and the encoded certificate has length at most `5 (|x| + 1)²` on an encoding `x`.

The verifier checks decodability of the instance and certificate and runs raw-bit checks built
from finite-state scans (`CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan`) and
bounded iteration (`MetaMathlibExt.ComplexityTheory.IsPolyTime.iterate`) over the frame-loop
primitives of `CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop`:

* every rectangle `(w, h)` in `R` has positive width and height (`w ≠ 0` and `h ≠ 0`);
* `placements` has the same length as `R` and every rectangle fits inside `[0, W] × [0, H]`,
  meaning `x_j + w_j ≤ W` and `y_j + h_j ≤ H`;
* every pair of distinct indices `a < b` is separated horizontally or vertically:
  `x_a + w_a ≤ x_b`, `x_b + w_b ≤ x_a`, `y_a + h_a ≤ y_b`, or `y_b + h_b ≤ y_a`.

The bit-serial borrow step for `a + b ≤ c` adapts the borrow recurrence of `Compare` in
`CSLibExt.Computability.Complexity.Karp.FlowShop.Verifier` to bounded iteration, and
`listPairwise` / `listPairwise_iff` mirror `separated` / `separated_iff` there. The private
helpers `bitsVal_eq`, `frames_cons_isEmpty`, and `blocks_of_decode`, as well as the bounded
iteration pattern of `stepP` and `polyPairwise2Raw` (adapting `step2` and `polyAll2Raw`), are
copied or adapted from `CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop`. The
raw-verifier layout and the private helpers `decodeNat_eq_of_decode`, `length_encode_pairs_le`,
and `size_decodeNat_le` follow `CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.StripPacking

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.TM2Recursive (bitsVal bitsVal_encodeNat)

/-! ### Comparing a sum of two binary naturals against a third -/

private theorem polyBool3 (f : Bool → Bool → Bool → Bool) {a b c : List Bool → Bool}
    (ha : IsPolyTime a) (hb : IsPolyTime b) (hc : IsPolyTime c) :
    IsPolyTime fun s => f (a s) (b s) (c s) := by
  have h := polyIteB ha (combine (f true) hb hc) (combine (f false) hb hc)
  have heq : (fun s => if a s then f true (b s) (c s) else f false (b s) (c s)) =
      fun s => f (a s) (b s) (c s) := funext fun s => by cases a s <;> rfl
  exact heq ▸ h

private theorem polyBool4 (f : Bool → Bool → Bool → Bool → Bool) {a b c d : List Bool → Bool}
    (ha : IsPolyTime a) (hb : IsPolyTime b) (hc : IsPolyTime c) (hd : IsPolyTime d) :
    IsPolyTime fun s => f (a s) (b s) (c s) (d s) := by
  have h := polyIteB ha (polyBool3 (f true) hb hc hd) (polyBool3 (f false) hb hc hd)
  have heq : (fun s => if a s then f true (b s) (c s) (d s) else f false (b s) (c s) (d s)) =
      fun s => f (a s) (b s) (c s) (d s) := funext fun s => by cases a s <;> rfl
  exact heq ▸ h

private theorem polyBool5 (f : Bool → Bool → Bool → Bool → Bool → Bool)
    {a b c d e : List Bool → Bool}
    (ha : IsPolyTime a) (hb : IsPolyTime b) (hc : IsPolyTime c)
    (hd : IsPolyTime d) (he : IsPolyTime e) :
    IsPolyTime fun s => f (a s) (b s) (c s) (d s) (e s) := by
  have h := polyIteB ha (polyBool4 (f true) hb hc hd he) (polyBool4 (f false) hb hc hd he)
  have heq : (fun s =>
      if a s then f true (b s) (c s) (d s) (e s) else f false (b s) (c s) (d s) (e s)) =
      fun s => f (a s) (b s) (c s) (d s) (e s) := funext fun s => by cases a s <;> rfl
  exact heq ▸ h

-- Two bits `(q0, q1)` encode a borrow `q = q0.toNat + q1.toNat ∈ {0, 1, 2}`.
private def nextQ0 (a b c q0 q1 : Bool) : Bool :=
  decide (2 ≤ a.toNat + b.toNat + q0.toNat + q1.toNat + 1 - c.toNat)

private def nextQ1 (a b c q0 q1 : Bool) : Bool :=
  decide (4 ≤ a.toNat + b.toNat + q0.toNat + q1.toNat + 1 - c.toNat)

private theorem nextQ_sum (a b c q0 q1 : Bool) :
    (nextQ0 a b c q0 q1).toNat + (nextQ1 a b c q0 q1).toNat =
      (a.toNat + b.toNat + q0.toNat + q1.toNat + 1 - c.toNat) / 2 := by
  cases a <;> cases b <;> cases c <;> cases q0 <;> cases q1 <;> rfl

private theorem bitsVal_eq (a : List Bool) :
    bitsVal a = (a.headD false).toNat + 2 * bitsVal a.tail := by
  cases a with
  | nil => rfl
  | cons b l => cases b <;> simp [bitsVal]; omega

private theorem borrow_step (a b c : List Bool) (q0 q1 : Bool) :
    bitsVal a + bitsVal b + q0.toNat + q1.toNat ≤ bitsVal c ↔
      bitsVal a.tail + bitsVal b.tail +
        (nextQ0 (a.headD false) (b.headD false) (c.headD false) q0 q1).toNat +
        (nextQ1 (a.headD false) (b.headD false) (c.headD false) q0 q1).toNat ≤
        bitsVal c.tail := by
  rw [Nat.add_assoc (bitsVal a.tail + bitsVal b.tail), nextQ_sum]
  nth_rw 1 [bitsVal_eq a, bitsVal_eq b, bitsVal_eq c]
  have hc : (c.headD false).toNat ≤ 1 := by cases c.headD false <;> decide
  omega

-- State: `delimit a ++ (delimit b ++ (delimit c ++ [q0, q1]))`.
private def stepAdd (s : List Bool) : List Bool :=
  let a := firstFrame s
  let r₁ := afterFrame s
  let b := firstFrame r₁
  let r₂ := afterFrame r₁
  let c := firstFrame r₂
  let q := afterFrame r₂
  let a0 := a.headD false
  let b0 := b.headD false
  let c0 := c.headD false
  let q0 := q.headD false
  let q1 := q.tail.headD false
  delimit a.tail ++ (delimit b.tail ++ (delimit c.tail ++
    [nextQ0 a0 b0 c0 q0 q1, nextQ1 a0 b0 c0 q0 q1]))

private theorem length_stepAdd (s : List Bool) : (stepAdd s).length ≤ s.length + 5 := by
  have h₁ := length_frames s
  have h₂ := length_frames (afterFrame s)
  have h₃ := length_frames (afterFrame (afterFrame s))
  simp only [stepAdd, List.length_append, length_delimit, List.length_tail, List.length_cons,
    List.length_nil]
  omega

private theorem polyStepAdd : IsPolyTime stepAdd := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have ha := hF
  have hb := hA.comp hF
  have hc := (hA.comp hA).comp hF
  have hq := (hA.comp hA).comp hA
  have ha0 := polyHead ha
  have hb0 := polyHead hb
  have hc0 := polyHead hc
  have hq0 := polyHead hq
  have hq1 := polyHead (hq.comp polyTail)
  exact polyPack (ha.comp polyTail) (polyPack (hb.comp polyTail) (polyPack (hc.comp polyTail)
    (polyAppend ((polyBool5 nextQ0 ha0 hb0 hc0 hq0 hq1).comp isPolyTime_singleton)
      ((polyBool5 nextQ1 ha0 hb0 hc0 hq0 hq1).comp isPolyTime_singleton))))

private theorem stepAdd_iterate : ∀ (k : ℕ) (a b c : List Bool) (q0 q1 : Bool),
    a.length ≤ k → b.length ≤ k → c.length ≤ k →
    ∃ q0' q1',
      stepAdd^[k] (delimit a ++ (delimit b ++ (delimit c ++ [q0, q1]))) =
        delimit [] ++ (delimit [] ++ (delimit [] ++ [q0', q1'])) ∧
      (!q0' && !q1') = decide (bitsVal a + bitsVal b + q0.toNat + q1.toNat ≤ bitsVal c)
  | 0, a, b, c, q0, q1, ha, hb, hc => by
    rw [List.eq_nil_of_length_eq_zero (by omega : a.length = 0),
      List.eq_nil_of_length_eq_zero (by omega : b.length = 0),
      List.eq_nil_of_length_eq_zero (by omega : c.length = 0)]
    refine ⟨q0, q1, rfl, ?_⟩
    cases q0 <;> cases q1 <;> rfl
  | k + 1, a, b, c, q0, q1, ha, hb, hc => by
    rw [Function.iterate_succ_apply]
    have hs : stepAdd (delimit a ++ (delimit b ++ (delimit c ++ [q0, q1]))) =
        delimit a.tail ++ (delimit b.tail ++ (delimit c.tail ++
          [nextQ0 (a.headD false) (b.headD false) (c.headD false) q0 q1,
            nextQ1 (a.headD false) (b.headD false) (c.headD false) q0 q1])) := by
      simp [stepAdd]
    rw [hs]
    obtain ⟨q0', q1', hiter, hok⟩ := stepAdd_iterate k a.tail b.tail c.tail _ _
      (by simp; omega) (by simp; omega) (by simp; omega)
    refine ⟨q0', q1', hiter, ?_⟩
    rw [hok]
    exact decide_eq_decide.mpr (borrow_step a b c q0 q1).symm

-- Compare `decodeNat (firstFrame s) + decodeNat (firstFrame (afterFrame s)) ≤
-- decodeNat (afterFrame (afterFrame s))`.
private def addLeRaw (s : List Bool) : Bool :=
  let a := Cslib.Complexity.FramedCNF.normalizeNat (firstFrame s)
  let b := Cslib.Complexity.FramedCNF.normalizeNat (firstFrame (afterFrame s))
  let c := Cslib.Complexity.FramedCNF.normalizeNat (afterFrame (afterFrame s))
  let t := delimit a ++ (delimit b ++ (delimit c ++ [false, false]))
  let q := afterFrame (afterFrame (afterFrame (stepAdd^[(bitEncode t).length + 1] t)))
  !q.headD false && !q.tail.headD false

private theorem polyAddLeRaw : IsPolyTime addLeRaw := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hN := Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat
  have hinit := polyPack (hF.comp hN) (polyPack ((hA.comp hF).comp hN)
    (polyPack ((hA.comp hA).comp hN) (polyConst [false, false])))
  have hiter := IsPolyTime.iterate polyStepAdd 15 (fun t => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := length_stepAdd t
    omega)
  have hq := (hinit.comp hiter).comp (hA.comp (hA.comp hA))
  exact combine Bool.and (polyNotB (polyHead hq)) (polyNotB (polyHead (hq.comp polyTail)))

private theorem addLeRaw_eq (s : List Bool) :
    addLeRaw s =
      decide (decodeNat (firstFrame s) + decodeNat (firstFrame (afterFrame s)) ≤
        decodeNat (afterFrame (afterFrame s))) := by
  unfold addLeRaw
  dsimp only
  set a := Cslib.Complexity.FramedCNF.normalizeNat (firstFrame s)
  set b := Cslib.Complexity.FramedCNF.normalizeNat (firstFrame (afterFrame s))
  set c := Cslib.Complexity.FramedCNF.normalizeNat (afterFrame (afterFrame s))
  set t := delimit a ++ (delimit b ++ (delimit c ++ [false, false]))
  have hta : a.length ≤ (bitEncode t).length + 1 := by
    rw [length_bitEncode_bits]; simp only [t, List.length_append, length_delimit]; omega
  have htb : b.length ≤ (bitEncode t).length + 1 := by
    rw [length_bitEncode_bits]; simp only [t, List.length_append, length_delimit]; omega
  have htc : c.length ≤ (bitEncode t).length + 1 := by
    rw [length_bitEncode_bits]; simp only [t, List.length_append, length_delimit]; omega
  obtain ⟨q0', q1', hiter, hok⟩ := stepAdd_iterate _ a b c false false hta htb htc
  rw [hiter]
  simp only [afterFrame_delimit, List.headD_cons, List.tail_cons]
  rw [hok]
  simp only [Bool.toNat_false, Nat.add_zero, a, b, c,
    Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, bitsVal_encodeNat]

private theorem polyNatAddLe {a b c : List Bool → List Bool}
    (ha : IsPolyTime a) (hb : IsPolyTime b) (hc : IsPolyTime c) :
    IsPolyTime fun s => decide (decodeNat (a s) + decodeNat (b s) ≤ decodeNat (c s)) := by
  have h := (polyPack ha (polyPack hb hc)).comp polyAddLeRaw
  simpa only [Function.comp_def, addLeRaw_eq, firstFrame_delimit, afterFrame_delimit] using h

/-! ### Strict pairwise check over two aligned lists of frames -/

private def listPairwise {α : Type} (R : α → α → Bool) : List α → Bool
  | [] => true
  | a :: as => as.all (R a) && listPairwise R as

private theorem listPairwise_iff {α : Type} (R : α → α → Bool) (l : List α) :
    listPairwise R l = true ↔ l.Pairwise fun a b => R a b = true := by
  induction l with
  | nil => simp [listPairwise]
  | cons a l ih => simp [listPairwise, ih, List.all_eq_true]

private def pairwise2 (Q : List Bool → List Bool → List Bool → List Bool → Bool)
    (xs ys : List Bool) : Bool :=
  match undelimitBlocks xs, undelimitBlocks ys with
  | some bs, some cs =>
    decide (bs.length = cs.length) && listPairwise (fun p q => Q p.1 p.2 q.1 q.2) (bs.zip cs)
  | _, _ => false

private theorem pairwise2_frames (Q : List Bool → List Bool → List Bool → List Bool → Bool)
    (bs cs : List (List Bool)) :
    pairwise2 Q (bs.map delimit).flatten (cs.map delimit).flatten =
      (decide (bs.length = cs.length) &&
        listPairwise (fun p q => Q p.1 p.2 q.1 q.2) (bs.zip cs)) := by
  simp [pairwise2, undelimitBlocks_flatten_delimit]

-- State: `delimit [v] ++ (delimit xs ++ ys)`.
private def stP (v : Bool) (xs ys : List Bool) : List Bool :=
  delimit [v] ++ (delimit xs ++ ys)

private def stepP (Q : List Bool → List Bool → List Bool → List Bool → Bool) (s : List Bool) :
    List Bool :=
  let v := (firstFrame s).headD false
  let xs := firstFrame (afterFrame s)
  let ys := afterFrame (afterFrame s)
  stP (v && ((xs.isEmpty && ys.isEmpty) ||
    ((undelimit xs).isSome && (undelimit ys).isSome &&
      all2 (fun c x' y' => Q (firstFrame c) (afterFrame c) x' y')
        (delimit (firstFrame xs) ++ firstFrame ys) (afterFrame xs) (afterFrame ys))))
    (afterFrame xs) (afterFrame ys)

private theorem stepP_st (Q : List Bool → List Bool → List Bool → List Bool → Bool)
    (v : Bool) (xs ys : List Bool) :
    stepP Q (stP v xs ys) =
      stP (v && ((xs.isEmpty && ys.isEmpty) ||
        ((undelimit xs).isSome && (undelimit ys).isSome &&
          all2 (fun c x' y' => Q (firstFrame c) (afterFrame c) x' y')
            (delimit (firstFrame xs) ++ firstFrame ys) (afterFrame xs) (afterFrame ys))))
        (afterFrame xs) (afterFrame ys) := by
  simp [stepP, stP]

private theorem frames_cons_isEmpty (b : List Bool) (bs : List (List Bool)) :
    (delimit b ++ (bs.map delimit).flatten).isEmpty = false := by
  cases b <;> simp [delimit]

private theorem stepP_iterate (Q : List Bool → List Bool → List Bool → List Bool → Bool) :
    ∀ (k : ℕ) (bs cs : List (List Bool)) (v : Bool), bs.length + cs.length ≤ k →
      (stepP Q)^[k] (stP v (bs.map delimit).flatten (cs.map delimit).flatten) =
        stP (v && (decide (bs.length = cs.length) &&
          listPairwise (fun p q => Q p.1 p.2 q.1 q.2) (bs.zip cs))) [] []
  | 0, bs, cs, v, h => by
    rw [List.eq_nil_of_length_eq_zero (by omega : bs.length = 0),
      List.eq_nil_of_length_eq_zero (by omega : cs.length = 0)]
    simp [listPairwise]
  | k + 1, bs, cs, v, h => by
    rw [Function.iterate_succ_apply]
    have hu : (undelimit ([] : List Bool)).isSome = false := rfl
    cases bs with
    | nil =>
      cases cs with
      | nil =>
        have hfix : stepP Q (stP v [] []) = stP v [] [] := by simp [stepP_st]
        have e := stepP_iterate Q k [] [] v (by simp)
        simp only [List.map_nil, List.flatten_nil] at e ⊢
        rw [hfix, e]
      | cons y cs =>
        rw [stepP_st]
        have e := stepP_iterate Q k [] cs false (by simp at h ⊢; omega)
        simp only [List.map_nil, List.flatten_nil, List.map_cons, List.flatten_cons,
          afterFrame_nil, afterFrame_delimit, frames_cons_isEmpty, List.isEmpty_nil, hu,
          Bool.false_or, Bool.false_and, Bool.and_false] at e ⊢
        rw [e]
        simp
    | cons x bs =>
      cases cs with
      | nil =>
        rw [stepP_st]
        have e := stepP_iterate Q k bs [] false (by simp at h ⊢; omega)
        simp only [List.map_nil, List.flatten_nil, List.map_cons, List.flatten_cons,
          afterFrame_nil, afterFrame_delimit, frames_cons_isEmpty, List.isEmpty_nil, hu,
          Bool.false_and, Bool.false_or, Bool.and_false] at e ⊢
        rw [e]
        simp
      | cons y cs =>
        rw [stepP_st]
        simp only [List.map_cons, List.flatten_cons, firstFrame_delimit, afterFrame_delimit,
          undelimit_delimit, frames_cons_isEmpty, Bool.false_and, Bool.false_or,
          Option.isSome_some, Bool.true_and, all2_frames]
        rw [stepP_iterate Q k bs cs _ (by simp at h ⊢; omega)]
        simp only [List.length_cons, Nat.add_right_cancel_iff, List.zip_cons_cons, listPairwise]
        cases v <;> cases decide (bs.length = cs.length) <;> simp

private theorem length_stepP (Q : List Bool → List Bool → List Bool → List Bool → Bool)
    (s : List Bool) : (stepP Q s).length ≤ s.length + 4 := by
  have h₁ := length_frames s
  have h₂ := length_frames (afterFrame s)
  have h₃ := length_afterFrame_le (firstFrame (afterFrame s))
  have h₄ := length_afterFrame_le (afterFrame (afterFrame s))
  simp only [stepP, stP, List.length_append, length_delimit, List.length_cons, List.length_nil]
  omega

private theorem polyStepP {Q : List Bool → List Bool → List Bool → List Bool → Bool}
    (hQ : IsPolyTime fun s =>
      Q (firstFrame (firstFrame s)) (afterFrame (firstFrame s))
        (firstFrame (afterFrame s)) (afterFrame (afterFrame s))) :
    IsPolyTime (stepP Q) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hv := polyHead hF
  have hxs := hA.comp hF
  have hys := hA.comp hA
  have hall := polyAll2
    (P := fun c x' y' => Q (firstFrame c) (afterFrame c) x' y') hQ
    (polyPack (hxs.comp hF) (hys.comp hF)) (hxs.comp hA) (hys.comp hA)
  have hok := combine Bool.and hv (combine Bool.or
    (combine Bool.and (hxs.comp polyIsEmpty) (hys.comp polyIsEmpty))
    (combine Bool.and (combine Bool.and (hxs.comp polyUndelimitIsSome)
      (hys.comp polyUndelimitIsSome)) hall))
  exact polyPack (hok.comp isPolyTime_singleton) (polyPack (hxs.comp hA) (hys.comp hA))

private theorem polyPairwise2Raw {Q : List Bool → List Bool → List Bool → List Bool → Bool}
    (hQ : IsPolyTime fun s =>
      Q (firstFrame (firstFrame s)) (afterFrame (firstFrame s))
        (firstFrame (afterFrame s)) (afterFrame (afterFrame s))) :
    IsPolyTime fun s => pairwise2 Q (firstFrame s) (afterFrame s) := by
  let init (s : List Bool) := stP true (firstFrame s) (afterFrame s)
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hinit : IsPolyTime init := polyPack (polyConst [true]) (polyPack hF hA)
  have hiter := IsPolyTime.iterate (polyStepP hQ) 12 (fun t => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := length_stepP Q t
    omega)
  have hloop := (hinit.comp hiter).comp (polyHead hF)
  have hframed := combine Bool.and
    (combine Bool.and (hF.comp polyUndelimitBlocksIsSome) (hA.comp polyUndelimitBlocksIsSome))
    hloop
  have heq : (fun s =>
      ((undelimitBlocks (firstFrame s)).isSome && (undelimitBlocks (afterFrame s)).isSome) &&
        (firstFrame ((stepP Q)^[(bitEncode (init s)).length + 1] (init s))).headD false) =
      fun s => pairwise2 Q (firstFrame s) (afterFrame s) := by
    funext s
    cases hx : undelimitBlocks (firstFrame s) with
    | none => simp [pairwise2, hx]
    | some bs =>
      cases hy : undelimitBlocks (afterFrame s) with
      | none => simp [pairwise2, hx, hy]
      | some cs =>
        have ex := Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hx
        have ey := Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hy
        have hlen : bs.length + cs.length ≤ (bitEncode (init s)).length + 1 := by
          have hb := Cslib.Complexity.PolynomialEncoding.blocks_length_le hx
          have hc := Cslib.Complexity.PolynomialEncoding.blocks_length_le hy
          rw [length_bitEncode_bits]
          simp only [init, stP, List.length_append, length_delimit, List.length_cons,
            List.length_nil]
          omega
        have hi : init s = stP true (bs.map delimit).flatten (cs.map delimit).flatten := by
          simp only [init]
          rw [← ex, ← ey]
        simp only [Option.isSome_some, Bool.true_and]
        rw [hi, stepP_iterate Q _ bs cs true (by rw [← hi]; exact hlen), ex, ey, pairwise2_frames]
        simp [stP]
  exact heq ▸ hframed

private theorem polyPairwise2 {Q : List Bool → List Bool → List Bool → List Bool → Bool}
    (hQ : IsPolyTime fun s =>
      Q (firstFrame (firstFrame s)) (afterFrame (firstFrame s))
        (firstFrame (afterFrame s)) (afterFrame (afterFrame s)))
    {xs ys : List Bool → List Bool} (hxs : IsPolyTime xs) (hys : IsPolyTime ys) :
    IsPolyTime fun s => pairwise2 Q (xs s) (ys s) := by
  have h := (polyPack hxs hys).comp (polyPairwise2Raw hQ)
  simpa only [Function.comp_def, firstFrame_delimit, afterFrame_delimit] using h

private theorem blocks_of_decode {α : Type} [BitstringEncoding α] {x : List Bool}
    {as : List α} (h : bitDecode (α := List α) x = some as) :
    ∃ bs, undelimitBlocks x = some bs ∧
      List.Forall₂ (fun b a => bitDecode (α := α) b = some a) bs as := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some as at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨bs, hb, List.mapM_eq_some_iff_forall₂.mp hm⟩

private theorem all_zip_eq {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {P : List Bool → List Bool → Bool} {R : α × β → Bool}
    {xb yb : List (List Bool)} {as : List α} {bs : List β}
    (hfx : List.Forall₂ (fun b a => bitDecode (α := α) b = some a) xb as)
    (hfy : List.Forall₂ (fun b a => bitDecode (α := β) b = some a) yb bs)
    (hPR : ∀ x y a b, bitDecode (α := α) x = some a → bitDecode (α := β) y = some b →
      P x y = R (a, b)) :
    (xb.zip yb).all (fun p => P p.1 p.2) = (as.zip bs).all R := by
  induction hfx generalizing yb bs with
  | nil => cases hfy <;> rfl
  | cons ha _ ih =>
    cases hfy with
    | nil => rfl
    | cons hb hfy' => simp [hPR _ _ _ _ ha hb, ih hfy']

private theorem pairwise2_decode {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {Q : List Bool → List Bool → List Bool → List Bool → Bool}
    {R : α × β → α × β → Bool} {xs ys : List Bool} {as : List α} {bs : List β}
    (hx : bitDecode (α := List α) xs = some as)
    (hy : bitDecode (α := List β) ys = some bs)
    (hQR : ∀ x₁ y₁ x₂ y₂ a₁ b₁ a₂ b₂,
      bitDecode (α := α) x₁ = some a₁ → bitDecode (α := β) y₁ = some b₁ →
      bitDecode (α := α) x₂ = some a₂ → bitDecode (α := β) y₂ = some b₂ →
      Q x₁ y₁ x₂ y₂ = R (a₁, b₁) (a₂, b₂)) :
    pairwise2 Q xs ys = (decide (as.length = bs.length) && listPairwise R (as.zip bs)) := by
  obtain ⟨xb, hxb, hfx⟩ := blocks_of_decode hx
  obtain ⟨yb, hyb, hfy⟩ := blocks_of_decode hy
  simp only [pairwise2, hxb, hyb, hfx.length_eq, hfy.length_eq]
  congr 1
  clear hx hy hxb hyb
  induction hfx generalizing yb bs with
  | nil => cases hfy <;> rfl
  | cons ha hfx' ih =>
    cases hfy with
    | nil => rfl
    | cons hb hfy' =>
      simp only [List.zip_cons_cons, listPairwise]
      rw [all_zip_eq hfx' hfy' (fun x₂ y₂ a₂ b₂ hx₂ hy₂ => hQR _ _ _ _ _ _ _ _ ha hb hx₂ hy₂),
        ih _ hfy']

/-! ### The check on decoded instances -/

/-- A certificate lists the lower-left coordinates `(x_j, y_j)` of each rectangle. -/
private abbrev Certificate := List (ℕ × ℕ)

private def rectOk (r : ℕ × ℕ) : Bool :=
  !decide (r.1 = 0) && !decide (r.2 = 0)

private def fits (W H : ℕ) (r p : ℕ × ℕ) : Bool :=
  decide (p.1 + r.1 ≤ W) && decide (p.2 + r.2 ≤ H)

private def separated (a b : (ℕ × ℕ) × (ℕ × ℕ)) : Bool :=
  decide (a.2.1 + a.1.1 ≤ b.2.1) || decide (b.2.1 + b.1.1 ≤ a.2.1) ||
    decide (a.2.2 + a.1.2 ≤ b.2.2) || decide (b.2.2 + b.1.2 ≤ a.2.2)

private def check (i : StripPackingInstance) (P : Certificate) : Bool :=
  i.1.all rectOk && decide (i.1.length = P.length) &&
    (i.1.zip P).all (fun rp => fits i.2.1 i.2.2 rp.1 rp.2) &&
    listPairwise separated (i.1.zip P)

private theorem check_iff (i : StripPackingInstance) (P : Certificate) :
    check i P = true ↔
      WellFormed i ∧ P.length = i.1.length ∧
      (∀ j < i.1.length, (P.getD j (0, 0)).1 + (i.1.getD j (0, 0)).1 ≤ i.2.1 ∧
        (P.getD j (0, 0)).2 + (i.1.getD j (0, 0)).2 ≤ i.2.2) ∧
      ∀ a < i.1.length, ∀ b < i.1.length, a < b →
        (P.getD a (0, 0)).1 + (i.1.getD a (0, 0)).1 ≤ (P.getD b (0, 0)).1 ∨
        (P.getD b (0, 0)).1 + (i.1.getD b (0, 0)).1 ≤ (P.getD a (0, 0)).1 ∨
        (P.getD a (0, 0)).2 + (i.1.getD a (0, 0)).2 ≤ (P.getD b (0, 0)).2 ∨
        (P.getD b (0, 0)).2 + (i.1.getD b (0, 0)).2 ≤ (P.getD a (0, 0)).2 := by
  obtain ⟨R, W, H⟩ := i
  have hwf : R.all rectOk = true ↔ WellFormed (R, W, H) := by
    simp only [List.all_eq_true, rectOk, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, WellFormed]
    constructor
    · intro h r hr
      have := h r hr
      omega
    · intro h r hr
      have := h r hr
      omega
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, listPairwise_iff, hwf, and_assoc]
  by_cases hlen : P.length = R.length
  · have hzip : (R.zip P).length = R.length := by simp [hlen]
    have hget (j : ℕ) (hj : j < (R.zip P).length) :
        (R.zip P)[j] = (R.getD j (0, 0), P.getD j (0, 0)) := by
      rw [List.getElem_zip, List.getElem_eq_getD (0, 0), List.getElem_eq_getD (0, 0)]
    simp only [hlen, true_and]
    have hfits : (R.zip P).all (fun rp => fits W H rp.1 rp.2) = true ↔
        ∀ j < R.length, (P.getD j (0, 0)).1 + (R.getD j (0, 0)).1 ≤ W ∧
          (P.getD j (0, 0)).2 + (R.getD j (0, 0)).2 ≤ H := by
      simp only [List.all_eq_true, List.mem_iff_getElem, forall_exists_index,
        forall_apply_eq_imp_iff₂, hget, fits, Bool.and_eq_true, decide_eq_true_eq, hzip]
    have hsep : (R.zip P).Pairwise (fun a b => separated a b = true) ↔
        ∀ a < R.length, ∀ b < R.length, a < b →
          (P.getD a (0, 0)).1 + (R.getD a (0, 0)).1 ≤ (P.getD b (0, 0)).1 ∨
          (P.getD b (0, 0)).1 + (R.getD b (0, 0)).1 ≤ (P.getD a (0, 0)).1 ∨
          (P.getD a (0, 0)).2 + (R.getD a (0, 0)).2 ≤ (P.getD b (0, 0)).2 ∨
          (P.getD b (0, 0)).2 + (R.getD b (0, 0)).2 ≤ (P.getD a (0, 0)).2 := by
      simp only [List.pairwise_iff_getElem, hget, separated, Bool.or_eq_true, decide_eq_true_eq,
        hzip, or_assoc]
      constructor
      · intro h a ha b hb hab
        exact h a b ha hb hab
      · intro h a b ha hb hab
        exact h a ha b hb hab
    rw [hfits, hsep]
  · have hne : R.length ≠ P.length := Ne.symm hlen
    simp [hlen, hne]

/-! ### The check on raw bit strings -/

private def rectOkRaw (_ r : List Bool) : Bool :=
  !(firstFrame r).isEmpty && !(afterFrame r).isEmpty

private def fitsRaw (wh r p : List Bool) : Bool :=
  decide (decodeNat (firstFrame p) + decodeNat (firstFrame r) ≤ decodeNat (firstFrame wh)) &&
    decide (decodeNat (afterFrame p) + decodeNat (afterFrame r) ≤ decodeNat (afterFrame wh))

private def sepRaw (ra pa rb pb : List Bool) : Bool :=
  decide (decodeNat (firstFrame pa) + decodeNat (firstFrame ra) ≤ decodeNat (firstFrame pb)) ||
    decide (decodeNat (firstFrame pb) + decodeNat (firstFrame rb) ≤ decodeNat (firstFrame pa)) ||
    decide (decodeNat (afterFrame pa) + decodeNat (afterFrame ra) ≤ decodeNat (afterFrame pb)) ||
    decide (decodeNat (afterFrame pb) + decodeNat (afterFrame rb) ≤ decodeNat (afterFrame pa))

private def checkRaw (x w : List Bool) : Bool :=
  allF rectOkRaw [] (firstFrame x) &&
    all2 fitsRaw (afterFrame x) (firstFrame x) w &&
    pairwise2 sepRaw (firstFrame x) w

private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := StripPackingInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && checkRaw q.1 q.2

/-! ### The raw check reads the decoded instance -/

private theorem decodeNat_eq_of_decode {p : List Bool} {n : ℕ}
    (h : bitDecode (α := ℕ) p = some n) : decodeNat p = n :=
  Option.some.inj h

private theorem isEmpty_eq_decide_decodeNat_zero (p : List Bool) :
    p.isEmpty = decide (decodeNat p = 0) := by
  rw [Bool.eq_iff_iff, List.isEmpty_iff, decide_eq_true_eq, decodeNat_eq_zero_iff]

private theorem rectOkRaw_eq {c r : List Bool} {rect : ℕ × ℕ} (hr : bitDecode r = some rect) :
    rectOkRaw c r = rectOk rect := by
  obtain ⟨hr₁, hr₂⟩ := decode_pair_fields hr
  simp only [rectOkRaw, rectOk, isEmpty_eq_decide_decodeNat_zero,
    decodeNat_eq_of_decode hr₁, decodeNat_eq_of_decode hr₂]

private theorem fitsRaw_eq {wh r p : List Bool} {W H : ℕ} {rect pl : ℕ × ℕ}
    (hwh : bitDecode wh = some (W, H)) (hr : bitDecode r = some rect)
    (hp : bitDecode p = some pl) : fitsRaw wh r p = fits W H rect pl := by
  obtain ⟨hW, hH⟩ := decode_pair_fields hwh
  obtain ⟨hr₁, hr₂⟩ := decode_pair_fields hr
  obtain ⟨hp₁, hp₂⟩ := decode_pair_fields hp
  simp only [fitsRaw, fits, decodeNat_eq_of_decode hW, decodeNat_eq_of_decode hH,
    decodeNat_eq_of_decode hr₁, decodeNat_eq_of_decode hr₂,
    decodeNat_eq_of_decode hp₁, decodeNat_eq_of_decode hp₂]

private theorem sepRaw_eq {ra pa rb pb : List Bool} {r₁ p₁ r₂ p₂ : ℕ × ℕ}
    (hra : bitDecode ra = some r₁) (hpa : bitDecode pa = some p₁)
    (hrb : bitDecode rb = some r₂) (hpb : bitDecode pb = some p₂) :
    sepRaw ra pa rb pb = separated (r₁, p₁) (r₂, p₂) := by
  obtain ⟨hra₁, hra₂⟩ := decode_pair_fields hra
  obtain ⟨hpa₁, hpa₂⟩ := decode_pair_fields hpa
  obtain ⟨hrb₁, hrb₂⟩ := decode_pair_fields hrb
  obtain ⟨hpb₁, hpb₂⟩ := decode_pair_fields hpb
  simp only [sepRaw, separated, decodeNat_eq_of_decode hra₁, decodeNat_eq_of_decode hra₂,
    decodeNat_eq_of_decode hpa₁, decodeNat_eq_of_decode hpa₂,
    decodeNat_eq_of_decode hrb₁, decodeNat_eq_of_decode hrb₂,
    decodeNat_eq_of_decode hpb₁, decodeNat_eq_of_decode hpb₂]

private theorem checkRaw_eq {x w : List Bool} {i : StripPackingInstance} {P : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some P) : checkRaw x w = check i P := by
  obtain ⟨R, W, H⟩ := i
  obtain ⟨hR, hWH⟩ := decode_pair_fields hx
  simp only [checkRaw, check]
  rw [allF_decode hR (fun _ _ hr => rectOkRaw_eq hr),
    all2_decode hR hw (fun _ _ _ _ hr hp => fitsRaw_eq hWH hr hp),
    pairwise2_decode hR hw (fun _ _ _ _ _ _ _ _ hra hpa hrb hpb => sepRaw_eq hra hpa hrb hpb)]
  cases decide (R.length = P.length) <;> simp [Bool.and_assoc]

private theorem verify_of_decode {x w : List Bool} {i : StripPackingInstance} {P : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some P) : verify (x, w) = check i P := by
  simp [verify, hx, hw, checkRaw_eq hx hw]

private theorem verify_of_decode_none_left {x : List Bool}
    (hx : bitDecode (α := StripPackingInstance) x = none) (w : List Bool) :
    verify (x, w) = false := by
  simp [verify, hx]

private theorem verify_of_decode_none_right {w : List Bool}
    (hw : bitDecode (α := Certificate) w = none) (x : List Bool) : verify (x, w) = false := by
  simp [verify, hw]

/-! ### The verifier is polynomial-time -/

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hRect : IsPolyTime fun s => rectOkRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNotB ((hA.comp hF).comp polyIsEmpty))
      (polyNotB ((hA.comp hA).comp polyIsEmpty))
  have hwh := hF
  have hr := hA.comp hF
  have hp := hA.comp hA
  have hFits : IsPolyTime fun s =>
      fitsRaw (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    combine Bool.and
      (polyNatAddLe (hp.comp hF) (hr.comp hF) (hwh.comp hF))
      (polyNatAddLe (hp.comp hA) (hr.comp hA) (hwh.comp hA))
  have hra := hF.comp hF
  have hpa := hF.comp hA
  have hrb := hA.comp hF
  have hpb := hA.comp hA
  have hSep : IsPolyTime fun s =>
      sepRaw (firstFrame (firstFrame s)) (afterFrame (firstFrame s))
        (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    combine Bool.or (combine Bool.or (combine Bool.or
      (polyNatAddLe (hpa.comp hF) (hra.comp hF) (hpb.comp hF))
      (polyNatAddLe (hpb.comp hF) (hrb.comp hF) (hpa.comp hF)))
      (polyNatAddLe (hpa.comp hA) (hra.comp hA) (hpb.comp hA)))
      (polyNatAddLe (hpb.comp hA) (hrb.comp hA) (hpa.comp hA))
  exact combine Bool.and
    (combine Bool.and
      (polyAllF hRect (polyConst []) (hX.comp hF))
      (polyAll2 hFits (hX.comp hA) (hX.comp hF) hW))
    (polyPairwise2 hSep (hX.comp hF) hW)

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hpair : PolyDecodable (ℕ × ℕ) := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have hcert : PolyDecodable Certificate := polyDecodable_list hpair
  have hinst : PolyDecodable StripPackingInstance := polyDecodable_prod hcert hpair
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) (polyCheckRaw hX hW)
  refine polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
    verify]

/-! ### The certificate is short -/

private theorem length_encode_pairs_le (P : Certificate) (a b : ℕ)
    (h : ∀ p ∈ P, p.1.size ≤ a ∧ p.2.size ≤ b) :
    (bitEncode P).length ≤ P.length * (4 * a + 2 * b + 3) := by
  induction P with
  | nil => change (0 : ℕ) ≤ _; exact Nat.zero_le _
  | cons p P ih =>
    have hp := h p (by simp)
    have hP := ih fun q hq => h q (by simp [hq])
    change (delimit (bitEncode p) ++ bitEncode P).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.bitEncode_pair_nat_length,
      List.length_cons, Nat.add_mul]
    omega

private theorem size_decodeNat_le (p : List Bool) : (decodeNat p).size ≤ p.length + 1 := by
  rw [← BinaryNatEncoding.length_encodeNat,
    ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
  exact Cslib.Complexity.FramedCNF.length_normalizeNat_le p

private theorem length_placements_le_of_decode {x : List Bool} {i : StripPackingInstance}
    {P : Certificate} (hx : bitDecode x = some i) (hlen : P.length = i.1.length)
    (hfit : ∀ j < i.1.length, (P.getD j (0, 0)).1 + (i.1.getD j (0, 0)).1 ≤ i.2.1 ∧
      (P.getD j (0, 0)).2 + (i.1.getD j (0, 0)).2 ≤ i.2.2) :
    (bitEncode P).length ≤ 5 * (x.length + 1) ^ 2 := by
  obtain ⟨R, W, H⟩ := i
  dsimp only at hlen hfit
  obtain ⟨Rp, r₁, rfl, hRp, hr₁⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
  obtain ⟨Wp, Hp, rfl, hWp, hHp⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hr₁
  have eW : decodeNat Wp = W := Option.some.inj hWp
  have eH : decodeNat Hp = H := Option.some.inj hHp
  have hcount : P.length ≤ Rp.length :=
    hlen.le.trans (Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hRp)
  have hsize : ∀ p ∈ P, p.1.size ≤ W.size ∧ p.2.size ≤ H.size := by
    intro p hp
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
    have hjR : j < R.length := hlen ▸ hj
    have hfj := hfit j hjR
    rw [List.getD_eq_getElem _ _ hj] at hfj
    exact ⟨Nat.size_le_size (by omega), Nat.size_le_size (by omega)⟩
  have hl := length_encode_pairs_le P W.size H.size hsize
  have hsW := size_decodeNat_le Wp
  have hsH := size_decodeNat_le Hp
  rw [eW] at hsW
  rw [eH] at hsH
  have h₁ : P.length * (4 * W.size + 2 * H.size + 3) ≤
      Rp.length * (4 * (Wp.length + 1) + 2 * (Hp.length + 1) + 3) :=
    Nat.mul_le_mul hcount (by omega)
  simp only [List.length_append, length_delimit]
  set X := 2 * Rp.length + 1 + (2 * Wp.length + 1 + Hp.length)
  have h₂ : Rp.length * (4 * (Wp.length + 1) + 2 * (Hp.length + 1) + 3) ≤ X * (2 * X + 9) :=
    Nat.mul_le_mul (by omega) (by omega)
  nlinarith

/-! ### Membership in NP -/

/-- **STRIP PACKING belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem stripPacking_mem_NP :
    stripPackingDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 5 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := StripPackingInstance) x with
  | none =>
    simp [stripPackingDec, hx, verify_of_decode_none_left hx]
  | some i =>
    simp only [stripPackingDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, P, hlen, hfit, hsep⟩
      refine ⟨bitEncode P, ?_, ?_⟩
      · simpa using length_placements_le_of_decode hx hlen hfit
      · rw [verify_of_decode hx (bitDecode_bitEncode P), check_iff]
        exact ⟨hw, hlen, hfit, hsep⟩
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify_of_decode_none_right hw] at hv
      | some P =>
        rw [verify_of_decode hx hw, check_iff] at hv
        exact ⟨hv.1, P, hv.2⟩

end MetaMathlibExt.Complexity.NPComplete.StripPacking
