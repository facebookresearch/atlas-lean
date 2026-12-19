/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.JigsawPuzzleDefs

import CSLibExt.Complexity.NPComplete.Internal.JigsawPuzzleGadget
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Stacks.ClosestBinarySucc
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ColorComplete
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Computability.TuringMachine.Iteration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# SAT reduces to JIGSAW PUZZLE

This module proves
`MetaMathlibExt.Complexity.NPComplete.JigsawPuzzle.satDec_polyManyOneRed_jigsawPuzzle`:
SAT (`Cslib.CookLevin.satDec`) has a polynomial-time many-one reduction to JIGSAW PUZZLE
(`jigsawPuzzleDec`).

The reduction composes the library's SAT-to-3-COLOR reduction `Cslib.Complexity.Karp.reduceCol`
with the 3-COLOR-to-JIGSAW-PUZZLE bar-gadget construction `Internal.buildJigsaw` (derived here).
This module implements the polynomial-time bitstring emitter `emitJigsaw` using the library's
finite-state stream scans (`StreamScan`), binary successor (`ClosestBinarySucc`), bounded
iteration (`IsPolyTime.iterate`), and frame indexing (`FrameLoop`, `FrameMap`), proves that
`emitJigsaw (encodeE n es)` equals `bitEncode (Internal.buildJigsaw n es)` for loopless edge
lists with endpoints below `n` (`emitJigsaw_encodeE`), and combines this with
`Internal.wellFormed_buildJigsaw` (using `0 < n`), `Internal.buildJigsaw_feasible_iff` (for
loopless edge lists with endpoints below `n`), and
`Cslib.Complexity.Karp.satDec_eq_col3Dec_reduceCol` (where `reduceCol` supplies these hypotheses
for every SAT input, including the `K₄` fallback).

## Sources

* [E. D. Demaine and M. L. Demaine, *Jigsaw puzzles, edge matching, and polyomino packing:
  connections and complexity* (authors' preprint,
    https://erikdemaine.org/papers/Jigsaw_GC/paper.pdf,
  Section 6, Theorem 5 and Corollary 2, p. 10)][demaine2007jigsaw_preprint]
* E. D. Demaine and M. L. Demaine, "Jigsaw puzzles, edge matching, and polyomino packing:
  connections and complexity", Graphs and Combinatorics 23 (2007), suppl. 1, 195-208,
  doi:10.1007/s00373-007-0713-4 (not read; unverified).
-/

set_option autoImplicit false

namespace MetaMathlibExt.Complexity.NPComplete.JigsawPuzzle

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity Cslib.Complexity.Karp
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
  (scan polyScan polyPair polyAppend polyDelimit)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polySize polyLengthLe)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.NPComplete.JigsawPuzzle.Internal

/-! ### Section 6: Polynomial-time reduction -/

noncomputable section

private theorem polyId : IsPolyTime (fun s : List Bool => s) := by
  have h := polyScan (fun (_ : Unit) b => ((), [b])) (fun _ => []) ()
  have heq : scan (fun (_ : Unit) b => ((), [b])) (fun _ => []) () = fun s => s := by
    funext s; induction s with | nil => rfl | cons b s ih => simp [scan, ih]
  rwa [heq] at h

private theorem polyLengthLeRaw {a b : List Bool → List Bool} (ha : IsPolyTime a)
    (hb : IsPolyTime b) : IsPolyTime fun s => decide ((a s).length ≤ (b s).length) :=
  (polyPair hb ha).comp polyLengthLe

private def incStep : Bool → Bool → Bool × List Bool
  | true, true => (true, [false])
  | true, false => (false, [true])
  | false, b => (false, [b])

private def incFin : Bool → List Bool
  | true => [true]
  | false => []

private theorem scan_incStep (l : List Bool) :
    scan incStep incFin true l = Cslib.Complexity.ClosestBinarySucc.incBits l := by
  have hfalse : ∀ bs, scan incStep incFin false bs = bs := by
    intro bs; induction bs with | nil => rfl | cons b bs ih => simp [scan, incStep, ih]
  induction l with
  | nil => rfl
  | cons b l ih => cases b <;> simp [scan, incStep, Cslib.Complexity.ClosestBinarySucc.incBits,
      ih, hfalse]

private theorem polyIncBits : IsPolyTime Cslib.Complexity.ClosestBinarySucc.incBits := by
  have h := polyScan incStep incFin true
  rwa [show scan incStep incFin true = Cslib.Complexity.ClosestBinarySucc.incBits from
    funext scan_incStep] at h

private theorem length_incBits_le (l : List Bool) :
    (Cslib.Complexity.ClosestBinarySucc.incBits l).length ≤ l.length + 1 := by
  induction l with
  | nil => simp [Cslib.Complexity.ClosestBinarySucc.incBits]
  | cons b l ih =>
    cases b
    · simp [Cslib.Complexity.ClosestBinarySucc.incBits]
    · simp only [Cslib.Complexity.ClosestBinarySucc.incBits, List.length_cons]; omega

private def dropStep (s : List Bool) : List Bool :=
  let s' := delimit (firstFrame s).tail ++ (afterFrame s).tail
  if (firstFrame s).isEmpty then s
  else if decide (s'.length ≤ s.length) then s' else s

private theorem polyDropStep : IsPolyTime dropStep := by
  have hs' : IsPolyTime fun s => delimit (firstFrame s).tail ++ (afterFrame s).tail :=
    polyPack (polyFirstFrame.comp polyTail) (polyAfterFrame.comp polyTail)
  exact polyIte (polyFirstFrame.comp polyIsEmpty) polyId
    (polyIte (polyLengthLeRaw hs' polyId) hs' polyId)

private theorem dropStep_length_le (s : List Bool) : (dropStep s).length ≤ s.length := by
  unfold dropStep; dsimp only; split_ifs <;> simp_all

private theorem dropStep_iterate (k : ℕ) : ∀ a b : List Bool,
    dropStep^[k] (delimit a ++ b) = delimit (a.drop k) ++ b.drop (min k a.length) := by
  induction k with
  | zero => intro a b; simp
  | succ k ih =>
    intro a b
    rw [Function.iterate_succ_apply]
    cases a with
    | nil =>
      have h1 : dropStep (delimit [] ++ b) = delimit [] ++ b := by simp [dropStep]
      rw [h1, ih]; simp
    | cons x a =>
      have hle : (delimit a ++ b.tail).length ≤ (delimit (x :: a) ++ b).length := by
        simp only [List.length_append, length_delimit, List.length_cons, List.length_tail]; omega
      have h1 : dropStep (delimit (x :: a) ++ b) = delimit a ++ b.tail := by
        simp only [dropStep, firstFrame_delimit, afterFrame_delimit, List.isEmpty_cons,
          Bool.false_eq_true, ↓reduceIte, List.tail_cons, hle, decide_true]
      rw [h1, ih]
      simp only [List.drop_succ_cons, List.drop_tail, List.length_cons]
      rw [show min (k + 1) (a.length + 1) = min k a.length + 1 by omega]

private theorem polyDropLen {a b : List Bool → List Bool} (ha : IsPolyTime a)
    (hb : IsPolyTime b) : IsPolyTime fun s => (b s).drop (a s).length := by
  have hit := polyDropStep.iterate 0 (fun s => by
    rw [Cslib.Complexity.DenseSAT.Converter.length_bitEncode_list,
      Cslib.Complexity.DenseSAT.Converter.length_bitEncode_list]
    have := dropStep_length_le s; omega)
  have h := ((polyPack ha hb).comp hit).comp polyAfterFrame
  convert h using 1
  funext s
  simp only [Function.comp_apply, Cslib.Complexity.DenseSAT.Converter.length_bitEncode_list]
  rw [dropStep_iterate, afterFrame_delimit]
  have hge : (a s).length ≤ 3 * (delimit (a s) ++ b s).length + 1 := by
    simp only [List.length_append, length_delimit]; omega
  rw [Nat.min_eq_right hge]

private def u2bStep (s : List Bool) : List Bool :=
  let s' := delimit (firstFrame s).tail ++ Cslib.Complexity.ClosestBinarySucc.incBits (afterFrame s)
  if (firstFrame s).isEmpty then s
  else if decide (s'.length ≤ s.length) then s' else s

private theorem polyU2bStep : IsPolyTime u2bStep := by
  have hs' : IsPolyTime fun s =>
      delimit (firstFrame s).tail ++ Cslib.Complexity.ClosestBinarySucc.incBits (afterFrame s) :=
    polyPack (polyFirstFrame.comp polyTail) (polyAfterFrame.comp polyIncBits)
  exact polyIte (polyFirstFrame.comp polyIsEmpty) polyId
    (polyIte (polyLengthLeRaw hs' polyId) hs' polyId)

private theorem u2bStep_length_le (s : List Bool) : (u2bStep s).length ≤ s.length := by
  unfold u2bStep; dsimp only; split_ifs <;> simp_all

private theorem u2bStep_iterate (k : ℕ) : ∀ (u : List Bool) (c : ℕ),
    u2bStep^[k] (delimit u ++ encodeNat c) =
      delimit (u.drop k) ++ encodeNat (c + min k u.length) := by
  induction k with
  | zero => intro u c; simp
  | succ k ih =>
    intro u c
    rw [Function.iterate_succ_apply]
    cases u with
    | nil =>
      have h1 : u2bStep (delimit [] ++ encodeNat c) = delimit [] ++ encodeNat c := by simp [u2bStep]
      rw [h1, ih]; simp
    | cons x u =>
      have hinc := length_incBits_le (encodeNat c)
      have hle : (delimit u ++ Cslib.Complexity.ClosestBinarySucc.incBits (encodeNat c)).length ≤
          (delimit (x :: u) ++ encodeNat c).length := by
        simp only [List.length_append, length_delimit, List.length_cons]; omega
      have h1 : u2bStep (delimit (x :: u) ++ encodeNat c) = delimit u ++ encodeNat (c + 1) := by
        unfold u2bStep; dsimp only
        rw [firstFrame_delimit, afterFrame_delimit]
        rw [Cslib.Complexity.ClosestBinarySucc.incBits_encodeNat] at hle
        simp only [List.isEmpty_cons, List.tail_cons, Bool.false_eq_true, ↓reduceIte,
          Cslib.Complexity.ClosestBinarySucc.incBits_encodeNat, decide_eq_true hle]
      rw [h1, ih]
      simp only [List.drop_succ_cons, List.length_cons]
      rw [show c + 1 + min k u.length = c + min (k + 1) (u.length + 1) by omega]

private theorem polyUnaryToBin {u : List Bool → List Bool} (hu : IsPolyTime u) :
    IsPolyTime fun s => encodeNat (u s).length := by
  have hit := polyU2bStep.iterate 0 (fun s => by
    rw [Cslib.Complexity.DenseSAT.Converter.length_bitEncode_list,
      Cslib.Complexity.DenseSAT.Converter.length_bitEncode_list]
    have := u2bStep_length_le s; omega)
  have h := ((polyPack hu (polyConst [])).comp hit).comp polyAfterFrame
  convert h using 1
  funext s
  simp only [Function.comp_apply, Cslib.Complexity.DenseSAT.Converter.length_bitEncode_list]
  have h0 : ([] : List Bool) = encodeNat 0 := rfl
  rw [h0, u2bStep_iterate, afterFrame_delimit]
  have hge : (u s).length ≤ 3 * (delimit (u s) ++ encodeNat 0).length + 1 := by
    simp only [List.length_append, length_delimit]; omega
  rw [Nat.min_eq_right hge, Nat.zero_add]

/-! ### Bounded range loop

Iterates `rStep` over this state to concatenate `f (ctx x) (encodeNat i)` for
`i = 0, ..., M - 1`; see `rangeLoop_eq` for the bound and fuel conditions. -/

/-- Pack the context, bound, index and fuel bitstrings as four delimited frames, followed by the
undelimited accumulator. -/
private def rState (c b idx fuel acc : List Bool) : List Bool :=
  delimit c ++ (delimit b ++ (delimit idx ++ (delimit fuel ++ acc)))

private def rF1 (s : List Bool) : List Bool := firstFrame s
private def rF2 (s : List Bool) : List Bool := firstFrame (afterFrame s)
private def rF3 (s : List Bool) : List Bool := firstFrame (afterFrame (afterFrame s))
private def rF4 (s : List Bool) : List Bool := firstFrame (afterFrame (afterFrame (afterFrame s)))
private def rF5 (s : List Bool) : List Bool := afterFrame (afterFrame (afterFrame (afterFrame s)))

private theorem rF_state (c b idx fuel acc : List Bool) :
    rF1 (rState c b idx fuel acc) = c ∧
    rF2 (rState c b idx fuel acc) = b ∧
    rF3 (rState c b idx fuel acc) = idx ∧
    rF4 (rState c b idx fuel acc) = fuel ∧
    rF5 (rState c b idx fuel acc) = acc := by
  simp [rState, rF1, rF2, rF3, rF4, rF5]

private def rStep (f : List Bool → List Bool → List Bool) (s : List Bool) : List Bool :=
  let c := rF1 s
  let b := rF2 s
  let idx := rF3 s
  let fuel := rF4 s
  let acc := rF5 s
  let chunk := f c idx
  let s' := rState c b (Cslib.Complexity.ClosestBinarySucc.incBits idx)
    (fuel.drop chunk.length) (acc ++ chunk)
  if decide (decodeNat idx < decodeNat b) && decide (chunk.length ≤ fuel.length) &&
      decide (s'.length ≤ (false :: false :: s).length) then s' else s

private theorem polyRStep {f : List Bool → List Bool → List Bool}
    (hf : IsPolyTime fun s => f (firstFrame s) (afterFrame s)) : IsPolyTime (rStep f) := by
  have h1 : IsPolyTime rF1 := polyFirstFrame
  have h2 : IsPolyTime rF2 := polyAfterFrame.comp polyFirstFrame
  have h3 : IsPolyTime rF3 := (polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame
  have h4 : IsPolyTime rF4 :=
    ((polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame).comp polyFirstFrame
  have h5 : IsPolyTime rF5 :=
    ((polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame).comp polyAfterFrame
  have hch : IsPolyTime fun s => f (rF1 s) (rF3 s) := by
    have h := (polyPack h1 h3).comp hf
    simpa only [Function.comp_def, firstFrame_delimit, afterFrame_delimit] using h
  have hs' : IsPolyTime fun s => rState (rF1 s) (rF2 s)
      (Cslib.Complexity.ClosestBinarySucc.incBits (rF3 s))
      ((rF4 s).drop (f (rF1 s) (rF3 s)).length) (rF5 s ++ f (rF1 s) (rF3 s)) :=
    polyPack h1 (polyPack h2 (polyPack (h3.comp polyIncBits)
      (polyPack (polyDropLen hch h4) (polyAppend h5 hch))))
  have hcond := combine Bool.and
    (combine Bool.and (polyNatLt h3 h2) (polyLengthLeRaw hch h4))
    (polyLengthLeRaw hs' (polyAppend (polyConst [false, false]) polyId))
  exact polyIte hcond hs' polyId

private theorem rStep_length_le (f : List Bool → List Bool → List Bool) (s : List Bool) :
    (rStep f s).length ≤ s.length + 2 := by
  unfold rStep; dsimp only
  split_ifs with h
  · simp only [Bool.and_eq_true, decide_eq_true_eq, List.length_cons] at h
    omega
  · omega

private def rangeLoop (ctx bound : List Bool → List Bool) (f : List Bool → List Bool → List Bool)
    (budget : Polynomial ℕ) (x : List Bool) : List Bool :=
  let init := rState (ctx x) (bound x) [] (List.replicate (budget.eval x.length) false) []
  rF5 ((rStep f)^[(bitEncode init).length + 1] init)

private theorem polyRangeLoop {ctx bound : List Bool → List Bool}
    {f : List Bool → List Bool → List Bool} (hctx : IsPolyTime ctx) (hbd : IsPolyTime bound)
    (hf : IsPolyTime fun s => f (firstFrame s) (afterFrame s)) (budget : Polynomial ℕ) :
    IsPolyTime (rangeLoop ctx bound f budget) := by
  have hinit : IsPolyTime fun x =>
      rState (ctx x) (bound x) [] (List.replicate (budget.eval x.length) false) [] :=
    polyPack hctx (polyPack hbd (polyPack (polyConst [])
      (polyPack (polySize budget) (polyConst []))))
  have hit := (polyRStep hf).iterate 6 (fun s => by
    rw [Cslib.Complexity.DenseSAT.Converter.length_bitEncode_list,
      Cslib.Complexity.DenseSAT.Converter.length_bitEncode_list]
    have := rStep_length_le f s; omega)
  have h5 : IsPolyTime rF5 :=
    ((polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame).comp polyAfterFrame
  exact (hinit.comp hit).comp h5

private theorem rStep_iterate (f : List Bool → List Bool → List Bool) (c : List Bool) (M : ℕ) :
    ∀ (k i : ℕ) (fuel acc : List Bool),
      i + k ≤ M →
      ((List.range k).map fun t => (f c (encodeNat (i + t))).length).sum ≤ fuel.length →
      (rStep f)^[k] (rState c (encodeNat M) (encodeNat i) fuel acc) =
        rState c (encodeNat M) (encodeNat (i + k))
          (fuel.drop ((List.range k).map fun t => (f c (encodeNat (i + t))).length).sum)
          (acc ++ (List.range k).flatMap fun t => f c (encodeNat (i + t))) := by
  intro k
  induction k with
  | zero => intro i fuel acc _ _; simp
  | succ k ih =>
    intro i fuel acc hle hfuel
    rw [Function.iterate_succ_apply]
    have hsum : ((List.range (k + 1)).map fun t => (f c (encodeNat (i + t))).length).sum =
        (f c (encodeNat i)).length +
          ((List.range k).map fun t => (f c (encodeNat (i + 1 + t))).length).sum := by
      rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
      congr 2; apply List.map_congr_left; intro t _
      simp only [Function.comp_def, show i + (t + 1) = i + 1 + t by omega]
    have hch_le : (f c (encodeNat i)).length ≤ fuel.length := by omega
    have hltM : decodeNat (encodeNat i) < decodeNat (encodeNat M) := by
      rw [decode_encodeNat, decode_encodeNat]; omega
    have hslen : (rState c (encodeNat M) (encodeNat (i + 1))
        (fuel.drop (f c (encodeNat i)).length) (acc ++ f c (encodeNat i))).length ≤
        (false :: false :: rState c (encodeNat M) (encodeNat i) fuel acc).length := by
      have hinc : (encodeNat (i + 1)).length ≤ (encodeNat i).length + 1 := by
        rw [← Cslib.Complexity.ClosestBinarySucc.incBits_encodeNat]
        exact length_incBits_le _
      simp only [rState, List.length_append, length_delimit, List.length_drop, List.length_cons]
      omega
    have hstep1 : rStep f (rState c (encodeNat M) (encodeNat i) fuel acc) =
        rState c (encodeNat M) (encodeNat (i + 1))
          (fuel.drop (f c (encodeNat i)).length) (acc ++ f c (encodeNat i)) := by
      unfold rStep
      simp only [rF_state, Cslib.Complexity.ClosestBinarySucc.incBits_encodeNat,
        hltM, hch_le, hslen, decide_true, Bool.and_self, ↓reduceIte]
    rw [hstep1, ih (i + 1) _ _ (by omega) (by simp only [List.length_drop]; omega)]
    have hidx : i + 1 + k = i + (k + 1) := by omega
    have hdrop : (fuel.drop (f c (encodeNat i)).length).drop
        ((List.range k).map fun t => (f c (encodeNat (i + 1 + t))).length).sum =
        fuel.drop ((List.range (k + 1)).map fun t => (f c (encodeNat (i + t))).length).sum := by
      rw [List.drop_drop, hsum, Nat.add_comm]
    have hacc : acc ++ f c (encodeNat i) ++
        (List.range k).flatMap (fun t => f c (encodeNat (i + 1 + t))) =
        acc ++ (List.range (k + 1)).flatMap fun t => f c (encodeNat (i + t)) := by
      rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map, List.append_assoc]
      congr 2; apply List.flatMap_congr; intro t _
      simp only [show i + (t + 1) = i + 1 + t by omega]
    rw [hidx, hdrop, hacc]

private theorem rStep_done (f : List Bool → List Bool → List Bool) (c : List Bool) (M : ℕ)
    (fuel acc : List Bool) (k : ℕ) :
    (rStep f)^[k] (rState c (encodeNat M) (encodeNat M) fuel acc) =
      rState c (encodeNat M) (encodeNat M) fuel acc := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    have h1 : rStep f (rState c (encodeNat M) (encodeNat M) fuel acc) =
        rState c (encodeNat M) (encodeNat M) fuel acc := by
      unfold rStep
      simp only [rF_state, decode_encodeNat, Nat.lt_irrefl, decide_false, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte]
    rw [h1, ih]

private theorem rangeLoop_eq {ctx bound : List Bool → List Bool}
    {f : List Bool → List Bool → List Bool} {budget : Polynomial ℕ} {x : List Bool} {M : ℕ}
    (hbd : bound x = encodeNat M)
    (hsum : ((List.range M).map fun i => (f (ctx x) (encodeNat i)).length).sum ≤
      budget.eval x.length)
    (hM : M ≤ budget.eval x.length) :
    rangeLoop ctx bound f budget x =
      (List.range M).flatMap fun i => f (ctx x) (encodeNat i) := by
  unfold rangeLoop
  dsimp only
  rw [hbd]
  let init := rState (ctx x) (encodeNat M) [] (List.replicate (budget.eval x.length) false) []
  have hsteps : M ≤ (bitEncode init).length + 1 := by
    rw [Cslib.Complexity.DenseSAT.Converter.length_bitEncode_list]
    have : budget.eval x.length ≤ init.length := by
      simp only [init, rState, List.length_append, length_delimit, List.length_replicate]; omega
    omega
  have hsplit : (bitEncode init).length + 1 = ((bitEncode init).length + 1 - M) + M := by omega
  rw [hsplit, Function.iterate_add_apply]
  have h0 : ([] : List Bool) = encodeNat 0 := rfl
  change rF5 ((rStep f)^[_] ((rStep f)^[M] (rState (ctx x) (encodeNat M) (encodeNat 0)
    (List.replicate (budget.eval x.length) false) []))) = _
  rw [rStep_iterate f (ctx x) M M 0 _ [] (by omega) (by simpa using hsum)]
  simp only [Nat.zero_add, List.nil_append]
  rw [rStep_done, (rF_state _ _ _ _ _).2.2.2.2]

attribute [irreducible] rangeLoop

/-! ### Parsing `encodeE n es` and computing parameters -/

private def getNU : List Bool → List Bool :=
  scan (fun done b => if done then (true, []) else if b then (false, [true]) else (true, []))
    (fun _ => []) false

private def getMU : List Bool → List Bool :=
  scan (fun q b => match q with
    | (0 : Fin 3) => if b then (0, []) else (1, [])
    | 1 => if b then (1, []) else (2, [])
    | _ => if b then (2, []) else (1, [true])) (fun _ => []) 0

private def getEsU : List Bool → List Bool :=
  scan (fun q b => match q with
    | (0 : Fin 3) => if b then (0, []) else (1, [])
    | 1 => if b then (1, [true, true, true, true]) else (2, [true, false])
    | _ => if b then (2, [true, true]) else (1, [false])) (fun _ => []) 0

private theorem getNU_encodeE (n : ℕ) (es : List (ℕ × ℕ)) :
    getNU (encodeE n es) = List.replicate n true := by
  have hdone : ∀ r, scan (fun done b =>
      if done then (true, []) else if b then (false, [true]) else (true, []))
      (fun _ => []) true r = [] := by
    intro r; induction r with | nil => rfl | cons b r ih => simp [scan, ih]
  unfold getNU encodeE
  induction n with
  | zero => simpa [scan] using hdone _
  | succ n ih => simp [List.replicate_succ, scan, ih]

private theorem getMU_encodeE (n : ℕ) (es : List (ℕ × ℕ)) :
    getMU (encodeE n es) = List.replicate es.length true := by
  let st : Fin 3 → Bool → Fin 3 × List Bool := fun q b => match q with
    | (0 : Fin 3) => if b then (0, []) else (1, [])
    | 1 => if b then (1, []) else (2, [])
    | _ => if b then (2, []) else (1, [true])
  have h0 : ∀ k r, scan st (fun _ => []) 0 (List.replicate k true ++ false :: r) =
      scan st (fun _ => []) 1 r := by
    intro k r;
      induction k with | zero => rfl | succ k ih => simp [List.replicate_succ, scan, st, ih]
  have h1 : ∀ k r, scan st (fun _ => []) 1 (List.replicate k true ++ false :: r) =
      scan st (fun _ => []) 2 r := by
    intro k r;
      induction k with | zero => rfl | succ k ih => simp [List.replicate_succ, scan, st, ih]
  have h2 : ∀ k r, scan st (fun _ => []) 2 (List.replicate k true ++ false :: r) =
      true :: scan st (fun _ => []) 1 r := by
    intro k r;
      induction k with | zero => rfl | succ k ih => simp [List.replicate_succ, scan, st, ih]
  change scan st (fun _ => []) 0 (encodeE n es) = _
  rw [encodeE, h0]
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [List.flatMap_cons, List.append_assoc, List.cons_append, List.nil_append,
      List.length_cons, List.replicate_succ]
    rw [h1, h2, ih]

private theorem getEsU_encodeE (n : ℕ) (es : List (ℕ × ℕ)) :
    getEsU (encodeE n es) =
      (es.map fun e =>
        delimit (delimit (List.replicate e.1 true) ++ List.replicate e.2 true)).flatten := by
  let st : Fin 3 → Bool → Fin 3 × List Bool := fun q b => match q with
    | (0 : Fin 3) => if b then (0, []) else (1, [])
    | 1 => if b then (1, [true, true, true, true]) else (2, [true, false])
    | _ => if b then (2, [true, true]) else (1, [false])
  have h0 : ∀ k r, scan st (fun _ => []) 0 (List.replicate k true ++ false :: r) =
      scan st (fun _ => []) 1 r := by
    intro k r;
      induction k with | zero => rfl | succ k ih => simp [List.replicate_succ, scan, st, ih]
  have h2 : ∀ k r, scan st (fun _ => []) 2 (List.replicate k true ++ false :: r) =
      delimit (List.replicate k true) ++ scan st (fun _ => []) 1 r := by
    intro k r; induction k with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ, scan, st, delimit, ih]
  have h1 : ∀ u v r, scan st (fun _ => []) 1
      (List.replicate u true ++ false :: (List.replicate v true ++ [false]) ++ r) =
      delimit (delimit (List.replicate u true) ++ List.replicate v true) ++
        scan st (fun _ => []) 1 r := by
    intro u v r
    induction u with
    | zero =>
      simp only [List.replicate_zero, List.nil_append, List.cons_append, scan, st, delimit,
        Bool.false_eq_true, ↓reduceIte, List.append_assoc]
      rw [h2]
    | succ u ih =>
      simp only [List.replicate_succ, List.cons_append, scan, st, delimit,
        List.append_assoc] at ih ⊢
      exact congrArg (fun l => true :: true :: true :: true :: l) ih
  change scan st (fun _ => []) 0 (encodeE n es) = _
  rw [encodeE, h0]
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [List.flatMap_cons, List.map_cons, List.flatten_cons]
    have hsplit : (List.replicate e.1 true ++ false :: (List.replicate e.2 true ++ [false])) ++
        es.flatMap (fun e =>
          List.replicate e.1 true ++ false :: (List.replicate e.2 true ++ [false])) =
        List.replicate e.1 true ++ false :: (List.replicate e.2 true ++ [false]) ++
        es.flatMap (fun e =>
          List.replicate e.1 true ++ false :: (List.replicate e.2 true ++ [false])) := by
      simp [List.append_assoc]
    rw [hsplit, h1, ih]

private theorem polyGetNU : IsPolyTime getNU := polyScan _ _ _
private theorem polyGetMU : IsPolyTime getMU := polyScan _ _ _
private theorem polyGetEsU : IsPolyTime getEsU := polyScan _ _ _

private theorem frameAt_frames (ps : List (List Bool)) (j : ℕ) :
    frameAt (encodeNat j) (ps.map delimit).flatten = ps.getD j [] := by
  simp [frameAt, MetaMathlibExt.BitstringEncoding.undelimitBlocks_flatten_delimit, decode_encodeNat]

private theorem length_encodeNat_le (a : ℕ) : (encodeNat a).length ≤ a := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [← Cslib.Complexity.ClosestBinarySucc.incBits_encodeNat]
    have := length_incBits_le (encodeNat a)
    omega

private theorem length_encodeE_ge (n : ℕ) (es : List (ℕ × ℕ)) :
    n + es.length ≤ (encodeE n es).length := by
  have hes : ∀ l : List (ℕ × ℕ), l.length ≤
      (l.flatMap fun e =>
        List.replicate e.1 true ++ false :: (List.replicate e.2 true ++ [false])).length := by
    intro l
    induction l with
    | nil => simp
    | cons e l ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_replicate]
      omega
  unfold encodeE
  simp only [List.length_append, List.length_cons, List.length_replicate]
  have := hes es; omega

/-! ### Raw binary constructors for shapes, bars, and pieces -/

private def rawShape (tag a b c : List Bool) : List Bool :=
  delimit tag ++ (delimit a ++ (delimit b ++ (c ++ [true])))

private def rawFlat : List Bool := [false]
private def rawTab (s : List Bool) : List Bool := [true, true, false] ++ s
private def rawPkt (s : List Bool) : List Bool := [true, false, true, true, false] ++ s

private def rawBar (lenB lE rE : List Bool) : List Bool :=
  delimit (delimit lenB ++ (delimit lE ++ rE))

private def rawPiece (rE lE : List Bool) : List Bool :=
  delimit (delimit [false] ++ (delimit rE ++ (delimit [false] ++ lE)))

private def encodeBar (b : Bar) : List Bool :=
  rawBar (encodeNat b.len) (bitEncode (optLeft b.left)) (bitEncode (optRight b.right))

private theorem rawShape_eq (tag a b c : ℕ) :
    rawShape (encodeNat tag) (encodeNat a) (encodeNat b) (encodeNat c) =
      encodeNat (shapeCode tag a b c) := by
  change rawShape (bitEncode tag) (bitEncode a) (bitEncode b) (bitEncode c) =
    bitEncode (shapeCode tag a b c)
  rw [shapeCode, bitEncode_natOfBits]
  change delimit (bitEncode tag) ++ (delimit (bitEncode a) ++ (delimit (bitEncode b) ++
    (bitEncode c ++ [true]))) =
    (delimit (bitEncode tag) ++ (delimit (bitEncode a) ++ (delimit (bitEncode b) ++
    bitEncode c))) ++ [true]
  simp only [List.append_assoc]

private theorem bitEncode_optLeft (o : Option ℕ) :
    bitEncode (optLeft o) = match o with | none => rawFlat | some s => rawPkt (encodeNat s) := by
  cases o with
  | none => rfl
  | some s =>
    change BitstringEncoding.delimit (bitEncode (2 : ℕ)) ++ bitEncode s =
      [true, false, true, true, false] ++ encodeNat s
    rfl

private theorem bitEncode_optRight (o : Option ℕ) :
    bitEncode (optRight o) = match o with | none => rawFlat | some s => rawTab (encodeNat s) := by
  cases o with
  | none => rfl
  | some s =>
    change BitstringEncoding.delimit (bitEncode (1 : ℕ)) ++ bitEncode s =
      [true, true, false] ++ encodeNat s
    rfl

private theorem rawPiece_eq (r l : Edge) :
    rawPiece (bitEncode r) (bitEncode l) = delimit (bitEncode (((0, 0), r, (0, 0), l) : Piece)) :=
  rfl

private theorem polyRawShape {t a b c : List Bool → List Bool} (ht : IsPolyTime t)
    (ha : IsPolyTime a) (hb : IsPolyTime b) (hc : IsPolyTime c) :
    IsPolyTime fun s => rawShape (t s) (a s) (b s) (c s) :=
  polyPack ht (polyPack ha (polyPack hb (polyAppend hc (polyConst [true]))))

private theorem polyRawBar {lenB lE rE : List Bool → List Bool} (hl : IsPolyTime lenB)
    (hle : IsPolyTime lE) (hre : IsPolyTime rE) :
    IsPolyTime fun s => rawBar (lenB s) (lE s) (rE s) :=
  (polyPack hl (polyPack hle hre)).comp polyDelimit

private theorem polyRawTab {f : List Bool → List Bool} (hf : IsPolyTime f) :
    IsPolyTime fun s => rawTab (f s) :=
  polyAppend (polyConst [true, true, false]) hf

private theorem polyRawPkt {f : List Bool → List Bool} (hf : IsPolyTime f) :
    IsPolyTime fun s => rawPkt (f s) :=
  polyAppend (polyConst [true, false, true, true, false]) hf

private theorem length_rawShape (t a b c : List Bool) :
    (rawShape t a b c).length = 2 * t.length + 2 * a.length + 2 * b.length + c.length + 4 := by
  simp only [rawShape, List.length_append, length_delimit, List.length_singleton]; omega

private theorem length_rawBar (lenB lE rE : List Bool) :
    (rawBar lenB lE rE).length = 4 * lenB.length + 4 * lE.length + 2 * rE.length + 5 := by
  simp only [rawBar, List.length_append, length_delimit]; omega

private theorem sum_map_le_mul {α : Type} (l : List α) (f : α → ℕ) (B : ℕ)
    (hf : ∀ a ∈ l, f a ≤ B) : (l.map f).sum ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have ha := hf a List.mem_cons_self
    have hl := ih fun x hx => hf x (List.mem_cons_of_mem a hx)
    nlinarith

/-! ### Parameter context and 7 bar-group emitters -/

private def esBinBody (esU jB : List Bool) : List Bool :=
  let blk := frameAt jB esU
  delimit (delimit (encodeNat (firstFrame blk).length) ++ encodeNat (afterFrame blk).length)

private def getEsBin (x : List Bool) : List Bool :=
  rangeLoop getEsU (fun s => encodeNat (getMU s).length) esBinBody
    (Polynomial.C 20 * (Polynomial.X + Polynomial.C 4) ^ 2) x

private def getNMU (x : List Bool) : List Bool :=
  rangeLoop getMU (fun s => encodeNat (getNU s).length) (fun mu _ => mu)
    ((Polynomial.X + Polynomial.C 1) ^ 2) x

private def getHU (x : List Bool) : List Bool :=
  let nu := getNU x; let mu := getMU x
  nu ++ nu ++ nu ++ nu ++ nu ++ getNMU x ++ mu

private def getDU (x : List Bool) : List Bool :=
  let mu := getMU x
  getHU x ++ (true :: mu) ++ (true :: mu) ++ (true :: mu) ++ [true, true, true, true]

private def getWU (x : List Bool) : List Bool :=
  let du := getDU x; let mu := getMU x
  du ++ du ++ du ++ mu ++ mu ++ mu ++ [true, true, true, true, true, true]

private def paramCtx (x : List Bool) : List Bool :=
  delimit (encodeNat (getNU x).length) ++
  (delimit (encodeNat (getMU x).length) ++
  (delimit (Cslib.Complexity.ClosestBinarySucc.incBits (encodeNat (getMU x).length)) ++
  (delimit (encodeNat (getDU x).length) ++
  (delimit (encodeNat (true :: (getDU x ++ getDU x ++ getDU x)).length) ++
  (delimit (encodeNat (true :: true :: getMU x).length) ++
  (delimit (encodeNat (true :: true :: (getMU x ++ getMU x ++ getMU x)).length) ++
  (delimit (encodeNat (getDU x ++ getDU x).length) ++
  (delimit (getEsBin x) ++
  (delimit (encodeNat (getHU x).length) ++
  (delimit (encodeNat (getWU x).length) ++
  (delimit (getWU x) ++
  (delimit (getNU x ++ getMU x) ++ []))))))))))))

private theorem polyEsBin : IsPolyTime getEsBin := by
  have hf : IsPolyTime fun s => esBinBody (firstFrame s) (afterFrame s) := by
    have hblk := polyFrameAt polyAfterFrame polyFirstFrame
    exact (polyPack (polyUnaryToBin (hblk.comp polyFirstFrame))
      (polyUnaryToBin (hblk.comp polyAfterFrame))).comp polyDelimit
  exact polyRangeLoop polyGetEsU (polyUnaryToBin polyGetMU) hf _

private theorem polyNMU : IsPolyTime getNMU :=
  polyRangeLoop polyGetMU (polyUnaryToBin polyGetNU) polyFirstFrame _

private theorem polyHU : IsPolyTime getHU :=
  polyAppend (polyAppend (polyAppend (polyAppend (polyAppend (polyAppend
    polyGetNU polyGetNU) polyGetNU) polyGetNU) polyGetNU) polyNMU) polyGetMU

private theorem polyDU : IsPolyTime getDU := by
  have htm : IsPolyTime fun x => true :: getMU x := polyAppend (polyConst [true]) polyGetMU
  exact polyAppend (polyAppend (polyAppend (polyAppend polyHU htm) htm) htm)
    (polyConst [true, true, true, true])

private theorem polyWU : IsPolyTime getWU :=
  polyAppend (polyAppend (polyAppend (polyAppend (polyAppend (polyAppend
    polyDU polyDU) polyDU) polyGetMU) polyGetMU) polyGetMU)
    (polyConst [true, true, true, true, true, true])

private theorem polyParamCtx : IsPolyTime paramCtx := by
  have hn := polyUnaryToBin polyGetNU
  have hm := polyUnaryToBin polyGetMU
  have hk := hm.comp polyIncBits
  have hd := polyUnaryToBin polyDU
  have h3d1 := polyUnaryToBin
    (polyAppend (polyConst [true]) (polyAppend (polyAppend polyDU polyDU) polyDU))
  have h1k := polyUnaryToBin (polyAppend (polyConst [true, true]) polyGetMU)
  have h3m2 := polyUnaryToBin
    (polyAppend (polyConst [true, true]) (polyAppend (polyAppend polyGetMU polyGetMU) polyGetMU))
  have h2d := polyUnaryToBin (polyAppend polyDU polyDU)
  have hh := polyUnaryToBin polyHU
  have hw := polyUnaryToBin polyWU
  have hnm := polyAppend polyGetNU polyGetMU
  exact polyPack hn (polyPack hm (polyPack hk (polyPack hd (polyPack h3d1 (polyPack h1k
    (polyPack h3m2 (polyPack h2d (polyPack polyEsBin (polyPack hh (polyPack hw
      (polyPack polyWU (polyPack hnm (polyConst [])))))))))))))

private theorem getEsBin_encodeE {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    getEsBin (encodeE n es) =
      (es.map fun e => delimit (delimit (encodeNat e.1) ++ encodeNat e.2)).flatten := by
  have hL := length_encodeE_ge n es
  unfold getEsBin
  rw [rangeLoop_eq (M := es.length)]
  · rw [List.flatMap_def]
    congr 1
    apply List.ext_getElem (by simp)
    intro j hj _
    simp only [List.length_map, List.length_range] at hj
    simp only [List.getElem_map, List.getElem_range, esBinBody, getEsU_encodeE]
    have hfr := frameAt_frames
      (es.map fun e => delimit (List.replicate e.1 true) ++ List.replicate e.2 true) j
    have hmap : ((es.map fun e =>
        delimit (List.replicate e.1 true) ++ List.replicate e.2 true).map delimit).flatten =
        (es.map fun e =>
          delimit (delimit (List.replicate e.1 true) ++ List.replicate e.2 true)).flatten := by
      rw [List.map_map]; rfl
    rw [← hmap, hfr, List.getD_eq_getElem _ _ (by simp [hj])]
    simp [firstFrame_delimit, afterFrame_delimit]
  · simp [getMU_encodeE]
  · refine (sum_map_le_mul _ _ (20 * ((encodeE n es).length + 4)) fun j hj => ?_).trans ?_
    · have hjlt : j < es.length := List.mem_range.1 hj
      simp only [esBinBody, getEsU_encodeE]
      have hfr := frameAt_frames
        (es.map fun e => delimit (List.replicate e.1 true) ++ List.replicate e.2 true) j
      have hmap : ((es.map fun e =>
          delimit (List.replicate e.1 true) ++ List.replicate e.2 true).map delimit).flatten =
          (es.map fun e =>
            delimit (delimit (List.replicate e.1 true) ++ List.replicate e.2 true)).flatten := by
        rw [List.map_map]; rfl
      rw [← hmap, hfr, List.getD_eq_getElem _ _ (by simp [hjlt])]
      simp only [List.getElem_map, firstFrame_delimit, afterFrame_delimit, List.length_replicate,
        length_delimit, List.length_append]
      have he := hb es[j] (List.getElem_mem hjlt)
      have h1 := length_encodeNat_le es[j].1
      have h2 := length_encodeNat_le es[j].2
      omega
    · simp only [List.length_range, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_add, Polynomial.eval_X]
      nlinarith
  · simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_add, Polynomial.eval_X]
    nlinarith

private theorem getNMU_encodeE (n : ℕ) (es : List (ℕ × ℕ)) :
    getNMU (encodeE n es) = List.replicate (n * es.length) true := by
  have hL := length_encodeE_ge n es
  unfold getNMU
  rw [rangeLoop_eq (M := n)]
  · simp only [getMU_encodeE]
    clear hL
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ih,
        ← List.replicate_add, Nat.succ_mul]
  · simp [getNU_encodeE]
  · refine (sum_map_le_mul _ _ es.length fun _ _ => by simp [getMU_encodeE]).trans ?_
    simp only [List.length_range, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_C]
    nlinarith
  · simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    nlinarith

private theorem paramLengths_encodeE (n : ℕ) (es : List (ℕ × ℕ)) :
    (getHU (encodeE n es)).length = paramH n es.length ∧
    (getDU (encodeE n es)).length = paramD n es.length ∧
    (getWU (encodeE n es)).length = paramW n es.length := by
  simp only [getHU, getDU, getWU, getNU_encodeE, getMU_encodeE, getNMU_encodeE,
    List.length_append, List.length_cons, List.length_nil, List.length_replicate,
    paramH, paramD, paramW, paramK]
  omega

private theorem paramCtx_frame {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    frameAt (encodeNat 0) (paramCtx (encodeE n es)) = encodeNat n ∧
    frameAt (encodeNat 1) (paramCtx (encodeE n es)) = encodeNat es.length ∧
    frameAt (encodeNat 2) (paramCtx (encodeE n es)) = encodeNat (paramK es.length) ∧
    frameAt (encodeNat 3) (paramCtx (encodeE n es)) = encodeNat (paramD n es.length) ∧
    frameAt (encodeNat 4) (paramCtx (encodeE n es)) = encodeNat (3 * paramD n es.length + 1) ∧
    frameAt (encodeNat 5) (paramCtx (encodeE n es)) = encodeNat (1 + paramK es.length) ∧
    frameAt (encodeNat 6) (paramCtx (encodeE n es)) = encodeNat (3 * es.length + 2) ∧
    frameAt (encodeNat 7) (paramCtx (encodeE n es)) = encodeNat (2 * paramD n es.length) ∧
    frameAt (encodeNat 8) (paramCtx (encodeE n es)) =
      (es.map fun e => delimit (delimit (encodeNat e.1) ++ encodeNat e.2)).flatten ∧
    frameAt (encodeNat 9) (paramCtx (encodeE n es)) = encodeNat (paramH n es.length) ∧
    frameAt (encodeNat 10) (paramCtx (encodeE n es)) = encodeNat (paramW n es.length) ∧
    (frameAt (encodeNat 11) (paramCtx (encodeE n es))).length = paramW n es.length ∧
    (frameAt (encodeNat 12) (paramCtx (encodeE n es))).length = n + es.length := by
  have hL := paramLengths_encodeE n es
  have hctx_list : paramCtx (encodeE n es) =
      (([encodeNat (getNU (encodeE n es)).length,
        encodeNat (getMU (encodeE n es)).length,
        Cslib.Complexity.ClosestBinarySucc.incBits (encodeNat (getMU (encodeE n es)).length),
        encodeNat (getDU (encodeE n es)).length,
        encodeNat (true :: (getDU (encodeE n es) ++ getDU (encodeE n es) ++
          getDU (encodeE n es))).length,
        encodeNat (true :: true :: getMU (encodeE n es)).length,
        encodeNat (true :: true :: (getMU (encodeE n es) ++ getMU (encodeE n es) ++
          getMU (encodeE n es))).length,
        encodeNat (getDU (encodeE n es) ++ getDU (encodeE n es)).length,
        getEsBin (encodeE n es),
        encodeNat (getHU (encodeE n es)).length,
        encodeNat (getWU (encodeE n es)).length,
        getWU (encodeE n es),
        getNU (encodeE n es) ++ getMU (encodeE n es)]).map delimit).flatten := rfl
  rw [hctx_list]
  simp only [frameAt_frames, List.getD_eq_getElem, List.length_cons, List.length_nil,
    Nat.zero_lt_succ, Nat.succ_lt_succ_iff, List.getElem_cons_zero, List.getElem_cons_succ,
    getNU_encodeE, getMU_encodeE, getEsBin_encodeE hb,
    Cslib.Complexity.ClosestBinarySucc.incBits_encodeNat,
    List.length_replicate, List.length_cons, List.length_append, hL.1, hL.2.1, hL.2.2, paramK]
  refine ⟨trivial, trivial, trivial, trivial, ?_, ?_, ?_, ?_, trivial, trivial, trivial, trivial,
    trivial⟩
  · congr 1; omega
  · congr 1; omega
  · congr 1; omega
  · congr 1; omega

private def fAt (k : ℕ) (c : List Bool) : List Bool := frameAt (encodeNat k) c

private theorem polyFAt (k : ℕ) {g : List Bool → List Bool} (hg : IsPolyTime g) :
    IsPolyTime fun s => fAt k (g s) :=
  polyFrameAt (polyConst (encodeNat k)) hg

-- Helpers for emitting each of the 7 bar groups from `ctx = paramCtx x`.
private def sinkLoopBody (vcCtx jB : List Bool) : List Bool :=
  let vB := firstFrame vcCtx
  let cB := afterFrame vcCtx
  let j1 := Cslib.Complexity.ClosestBinarySucc.incBits jB
  rawBar [true] (rawPkt (rawShape [false, false, true] vB cB jB))
    (rawTab (rawShape [true, true] vB cB j1))

private def emitSinkForC (cB ctx vB : List Bool) : List Bool :=
  let len3D1 := fAt 4 ctx
  let mB := fAt 1 ctx
  let bStart := rawBar len3D1 rawFlat (rawTab (rawShape [true] vB cB []))
  let bStep0 := rawBar [true] (rawPkt (rawShape [false, true] vB cB []))
    (rawTab (rawShape [true, true] vB cB []))
  let inner := rangeLoop (fun s => delimit (firstFrame (afterFrame s)) ++ cB)
    (fun s => fAt 1 (firstFrame s)) sinkLoopBody
    (Polynomial.C 40 * (Polynomial.X + Polynomial.C 10) ^ 2)
    (delimit ctx ++ (delimit vB ++ []))
  let bEnd := rawBar [true] (rawPkt (rawShape [false, false, true] vB cB mB)) rawFlat
  bStart ++ bStep0 ++ inner ++ bEnd

private def emitSink (x : List Bool) : List Bool :=
  rangeLoop paramCtx (fun s => fAt 0 (paramCtx s))
    (fun ctx vB => emitSinkForC [] ctx vB ++ emitSinkForC [true] ctx vB ++
      emitSinkForC [false, true] ctx vB)
    (Polynomial.C 500 * (Polynomial.X + Polynomial.C 10) ^ 4) x

private def rootPoolBody (ctx vB : List Bool) : List Bool :=
  let len1K := fAt 5 ctx
  let one (cB : List Bool) :=
    let lE := rawPkt (rawShape [true] vB cB [])
    let rE := rawTab (rawShape [false, true] vB cB [])
    rawBar [true] lE rE ++ rawBar len1K lE rE
  one [] ++ one [true] ++ one [false, true]

private def emitRootPool (x : List Bool) : List Bool :=
  rangeLoop paramCtx (fun s => fAt 0 (paramCtx s)) rootPoolBody
    (Polynomial.C 200 * (Polynomial.X + Polynomial.C 10) ^ 3) x

private def cPoolInnerBody (vB jB : List Bool) : List Bool :=
  let one (cB : List Bool) :=
    let lE := rawPkt (rawShape [true, true] vB cB jB)
    let rE := rawTab (rawShape [false, false, true] vB cB jB)
    rawBar [true] lE rE ++ rawBar [false, true] lE rE
  one [] ++ one [true] ++ one [false, true]

private def emitCPool (x : List Bool) : List Bool :=
  rangeLoop paramCtx (fun s => fAt 0 (paramCtx s))
    (fun ctx vB => rangeLoop (fun s => firstFrame (afterFrame s))
      (fun s => fAt 2 (firstFrame s)) cPoolInnerBody
      (Polynomial.C 200 * (Polynomial.X + Polynomial.C 10) ^ 2)
      (delimit ctx ++ (delimit vB ++ [])))
    (Polynomial.C 500 * (Polynomial.X + Polynomial.C 10) ^ 4) x

private def rootSumBody (ctx vB : List Bool) : List Bool :=
  let kB := fAt 2 ctx; let dB := fAt 3 ctx
  rawBar kB rawFlat (rawTab (rawShape [true] vB [] [])) ++
  rawBar dB (rawPkt (rawShape [false, true] vB [] [])) (rawTab (rawShape [true] vB [true] [])) ++
  rawBar dB (rawPkt (rawShape [false, true] vB [true] []))
    (rawTab (rawShape [true] vB [false, true] [])) ++
  rawBar dB (rawPkt (rawShape [false, true] vB [false, true] [])) rawFlat

private def emitRootSum (x : List Bool) : List Bool :=
  rangeLoop paramCtx (fun s => fAt 0 (paramCtx s)) rootSumBody
    (Polynomial.C 300 * (Polynomial.X + Polynomial.C 10) ^ 4) x

private def vSumBars (len3m2 dB vB jB : List Bool) : List Bool :=
  rawBar len3m2 rawFlat (rawTab (rawShape [true, true] vB [] jB)) ++
  rawBar dB (rawPkt (rawShape [false, false, true] vB [] jB))
    (rawTab (rawShape [true, true] vB [true] jB)) ++
  rawBar dB (rawPkt (rawShape [false, false, true] vB [true] jB))
    (rawTab (rawShape [true, true] vB [false, true] jB)) ++
  rawBar dB (rawPkt (rawShape [false, false, true] vB [false, true] jB)) rawFlat

private def vSumEdgeInnerBody (cjk vB : List Bool) : List Bool :=
  let ctx := rF1 cjk; let jB := rF2 cjk; let uB := rF3 cjk; let wB := rF4 cjk
  if decide (decodeNat vB = decodeNat uB) || decide (decodeNat vB = decodeNat wB) then []
  else vSumBars (fAt 6 ctx) (fAt 3 ctx) vB jB

private def emitVSumEdge (x : List Bool) : List Bool :=
  rangeLoop paramCtx (fun s => fAt 1 (paramCtx s))
    (fun ctx jB =>
      rangeLoop
        (fun s => rState (firstFrame s) (firstFrame (afterFrame s))
          (firstFrame (frameAt (firstFrame (afterFrame s)) (fAt 8 (firstFrame s))))
          (afterFrame (frameAt (firstFrame (afterFrame s)) (fAt 8 (firstFrame s)))) [])
        (fun s => fAt 0 (firstFrame s)) vSumEdgeInnerBody
        (Polynomial.C 300 * (Polynomial.X + Polynomial.C 10) ^ 3)
        (delimit ctx ++ (delimit jB ++ [])))
    (Polynomial.C 600 * (Polynomial.X + Polynomial.C 10) ^ 5) x

private def emitVSumLast (x : List Bool) : List Bool :=
  rangeLoop paramCtx (fun s => fAt 0 (paramCtx s))
    (fun ctx vB => vSumBars (fAt 6 ctx) (fAt 3 ctx) vB (fAt 1 ctx))
    (Polynomial.C 300 * (Polynomial.X + Polynomial.C 10) ^ 4) x

private def edgeBody (ctx jB : List Bool) : List Bool :=
  let len3m2 := fAt 6 ctx; let dB := fAt 3 ctx; let len2D := fAt 7 ctx
  let eb := frameAt jB (fAt 8 ctx)
  let uB := firstFrame eb; let wB := afterFrame eb
  let sl := rawShape [true, false, true] jB [] []
  let one (cB : List Bool) :=
    rawBar len3m2 rawFlat (rawTab (rawShape [true, true] uB cB jB)) ++
    rawBar dB (rawPkt (rawShape [false, false, true] uB cB jB))
      (rawTab (rawShape [true, true] wB cB jB)) ++
    rawBar len2D (rawPkt (rawShape [false, false, true] wB cB jB)) (rawTab sl)
  one [] ++ one [true] ++ one [false, true] ++
  rawBar [true] (rawPkt sl) rawFlat ++
  rawBar [true] (rawPkt sl) rawFlat ++
  rawBar [false, true] (rawPkt sl) rawFlat

private def emitEdge (x : List Bool) : List Bool :=
  rangeLoop paramCtx (fun s => fAt 1 (paramCtx s)) edgeBody
    (Polynomial.C 500 * (Polynomial.X + Polynomial.C 10) ^ 4) x

private def barsRaw (x : List Bool) : List Bool :=
  emitSink x ++ emitRootPool x ++ emitCPool x ++ emitRootSum x ++
    emitVSumEdge x ++ emitVSumLast x ++ emitEdge x

/-! ### Expanding `barsRaw` into `bitEncode (buildJigsaw n es)` -/

private def expandBarStep (ctx tB : List Bool) : List Bool :=
  let bidB := rF1 ctx; let lenB := rF2 ctx; let lE := rF3 ctx; let rE := rF4 ctx
  let t1B := Cslib.Complexity.ClosestBinarySucc.incBits tB
  let lEdge := if tB.isEmpty then lE else rawPkt (rawShape [] bidB tB [])
  let rEdge := if decide (decodeNat t1B = decodeNat lenB) then rE
    else rawTab (rawShape [] bidB t1B [])
  rawPiece rEdge lEdge

private def expandOneBar (s : List Bool) : List Bool :=
  let bars := firstFrame s
  let wU := firstFrame (afterFrame s)
  let bidB := afterFrame (afterFrame s)
  rangeLoop
    (fun z =>
      let b := frameAt (afterFrame (afterFrame z)) (firstFrame z)
      rState (afterFrame (afterFrame z)) (firstFrame b) (firstFrame (afterFrame b))
        (afterFrame (afterFrame b)) [])
    (fun z => firstFrame (frameAt (afterFrame (afterFrame z)) (firstFrame z)))
    expandBarStep
    (Polynomial.C 50 * (Polynomial.X + Polynomial.C 10) ^ 2)
    (delimit bars ++ (delimit wU ++ bidB))

private def piecesRaw (x : List Bool) : List Bool :=
  rangeLoop (fun s => delimit (barsRaw s) ++ (delimit (fAt 11 (paramCtx s)) ++ []))
    (fun s =>
      encodeNat (Cslib.Complexity.PolynomialEncoding.FrameMap.frameMarks (barsRaw s)).length)
    (fun bw bidB =>
      expandOneBar (delimit (firstFrame bw) ++ (delimit (firstFrame (afterFrame bw)) ++ bidB)))
    (Polynomial.C 200000 * (Polynomial.X + Polynomial.C 10) ^ 6) x

private def emitJigsaw (x : List Bool) : List Bool :=
  let ctx := paramCtx x
  delimit (piecesRaw x) ++ (delimit (fAt 9 ctx) ++ fAt 10 ctx)

/-! ### Polynomial-time proofs for all emitters -/

private theorem polyEmitSinkForC (cB : List Bool) :
    IsPolyTime fun s => emitSinkForC cB (firstFrame s) (afterFrame s) := by
  have hctx := polyFirstFrame; have hv := polyAfterFrame
  have hStart := polyRawBar (polyFAt 4 hctx) (polyConst rawFlat)
    (polyRawTab (polyRawShape (polyConst [true]) hv (polyConst cB) (polyConst [])))
  have hStep0 := polyRawBar (polyConst [true])
    (polyRawPkt (polyRawShape (polyConst [false, true]) hv (polyConst cB) (polyConst [])))
    (polyRawTab (polyRawShape (polyConst [true, true]) hv (polyConst cB) (polyConst [])))
  have hEnd := polyRawBar (polyConst [true])
    (polyRawPkt (polyRawShape (polyConst [false, false, true]) hv (polyConst cB) (polyFAt 1 hctx)))
    (polyConst rawFlat)
  have hBody : IsPolyTime fun s => sinkLoopBody (firstFrame s) (afterFrame s) :=
    polyRawBar (polyConst [true])
      (polyRawPkt (polyRawShape (polyConst [false, false, true])
        (polyFirstFrame.comp polyFirstFrame) (polyFirstFrame.comp polyAfterFrame) polyAfterFrame))
      (polyRawTab (polyRawShape (polyConst [true, true])
        (polyFirstFrame.comp polyFirstFrame) (polyFirstFrame.comp polyAfterFrame)
        (polyAfterFrame.comp polyIncBits)))
  have hLoop := polyRangeLoop (f := sinkLoopBody)
    (polyPack (polyAfterFrame.comp polyFirstFrame) (polyConst cB))
    (polyFAt 1 polyFirstFrame) hBody (Polynomial.C 40 * (Polynomial.X + Polynomial.C 10) ^ 2)
  have hIn : IsPolyTime fun s => rangeLoop (fun z => delimit (firstFrame (afterFrame z)) ++ cB)
      (fun z => fAt 1 (firstFrame z)) sinkLoopBody
      (Polynomial.C 40 * (Polynomial.X + Polynomial.C 10) ^ 2)
      (delimit (firstFrame s) ++ (delimit (afterFrame s) ++ [])) :=
    (polyPack hctx (polyPack hv (polyConst []))).comp hLoop
  exact polyAppend (polyAppend (polyAppend hStart hStep0) hIn) hEnd

private theorem polyEmitSink : IsPolyTime emitSink :=
  polyRangeLoop (f := fun ctx vB => emitSinkForC [] ctx vB ++ emitSinkForC [true] ctx vB ++
      emitSinkForC [false, true] ctx vB)
    polyParamCtx (polyFAt 0 polyParamCtx)
    (polyAppend (polyAppend (polyEmitSinkForC []) (polyEmitSinkForC [true]))
      (polyEmitSinkForC [false, true]))
    (Polynomial.C 500 * (Polynomial.X + Polynomial.C 10) ^ 4)

private theorem polyEmitRootPool : IsPolyTime emitRootPool := by
  have hone (cB : List Bool) : IsPolyTime fun s =>
      let vB := afterFrame s
      let lE := rawPkt (rawShape [true] vB cB [])
      let rE := rawTab (rawShape [false, true] vB cB [])
      rawBar [true] lE rE ++ rawBar (fAt 5 (firstFrame s)) lE rE := by
    have hl := polyRawPkt (polyRawShape (polyConst [true]) polyAfterFrame (polyConst cB)
      (polyConst []))
    have hr := polyRawTab (polyRawShape (polyConst [false,
      true]) polyAfterFrame (polyConst cB) (polyConst []))
    exact polyAppend (polyRawBar (polyConst [true]) hl hr) (polyRawBar (polyFAt 5 polyFirstFrame)
      hl hr)
  have hBody : IsPolyTime fun s => rootPoolBody (firstFrame s) (afterFrame s) :=
    polyAppend (polyAppend (hone []) (hone [true])) (hone [false, true])
  exact polyRangeLoop (f := rootPoolBody) polyParamCtx (polyFAt 0 polyParamCtx) hBody
    (Polynomial.C 200 * (Polynomial.X + Polynomial.C 10) ^ 3)

private theorem polyEmitCPool : IsPolyTime emitCPool := by
  have hone (cB : List Bool) : IsPolyTime fun s =>
      let lE := rawPkt (rawShape [true, true] (firstFrame s) cB (afterFrame s))
      let rE := rawTab (rawShape [false, false, true] (firstFrame s) cB (afterFrame s))
      rawBar [true] lE rE ++ rawBar [false, true] lE rE := by
    have hl := polyRawPkt (polyRawShape (polyConst [true,
      true]) polyFirstFrame (polyConst cB) polyAfterFrame)
    have hr := polyRawTab (polyRawShape (polyConst [false, false,
      true]) polyFirstFrame (polyConst cB) polyAfterFrame)
    exact polyAppend (polyRawBar (polyConst [true]) hl hr) (polyRawBar (polyConst [false,
      true]) hl hr)
  have hInnerBody : IsPolyTime fun s => cPoolInnerBody (firstFrame s) (afterFrame s) :=
    polyAppend (polyAppend (hone []) (hone [true])) (hone [false, true])
  have hLoop := polyRangeLoop (f := cPoolInnerBody)
    (polyAfterFrame.comp polyFirstFrame) (polyFAt 2 polyFirstFrame)
    hInnerBody (Polynomial.C 200 * (Polynomial.X + Polynomial.C 10) ^ 2)
  have hIn : IsPolyTime fun s => rangeLoop (fun z => firstFrame (afterFrame z))
      (fun z => fAt 2 (firstFrame z)) cPoolInnerBody
      (Polynomial.C 200 * (Polynomial.X + Polynomial.C 10) ^ 2)
      (delimit (firstFrame s) ++ (delimit (afterFrame s) ++ [])) :=
    (polyPack polyFirstFrame (polyPack polyAfterFrame (polyConst []))).comp hLoop
  exact polyRangeLoop (f := fun ctx vB => rangeLoop (fun s => firstFrame (afterFrame s))
      (fun s => fAt 2 (firstFrame s)) cPoolInnerBody
      (Polynomial.C 200 * (Polynomial.X + Polynomial.C 10) ^ 2)
      (delimit ctx ++ (delimit vB ++ [])))
    polyParamCtx (polyFAt 0 polyParamCtx) hIn
    (Polynomial.C 500 * (Polynomial.X + Polynomial.C 10) ^ 4)

private theorem polyEmitRootSum : IsPolyTime emitRootSum := by
  have hctx := polyFirstFrame; have hv := polyAfterFrame
  have hk := polyFAt 2 hctx; have hd := polyFAt 3 hctx
  have b0 := polyRawBar hk (polyConst rawFlat)
    (polyRawTab (polyRawShape (polyConst [true]) hv (polyConst []) (polyConst [])))
  have b1 := polyRawBar hd
    (polyRawPkt (polyRawShape (polyConst [false, true]) hv (polyConst []) (polyConst [])))
    (polyRawTab (polyRawShape (polyConst [true]) hv (polyConst [true]) (polyConst [])))
  have b2 := polyRawBar hd
    (polyRawPkt (polyRawShape (polyConst [false, true]) hv (polyConst [true]) (polyConst [])))
    (polyRawTab (polyRawShape (polyConst [true]) hv (polyConst [false, true]) (polyConst [])))
  have b3 := polyRawBar hd
    (polyRawPkt (polyRawShape (polyConst [false, true]) hv (polyConst [false,
      true]) (polyConst [])))
    (polyConst rawFlat)
  have hBody : IsPolyTime fun s => rootSumBody (firstFrame s) (afterFrame s) :=
    polyAppend (polyAppend (polyAppend b0 b1) b2) b3
  exact polyRangeLoop (f := rootSumBody) polyParamCtx (polyFAt 0 polyParamCtx) hBody
    (Polynomial.C 300 * (Polynomial.X + Polynomial.C 10) ^ 4)

private theorem polyVSumBars {l3 d v j : List Bool → List Bool} (hl : IsPolyTime l3)
    (hd : IsPolyTime d) (hv : IsPolyTime v) (hj : IsPolyTime j) :
    IsPolyTime fun s => vSumBars (l3 s) (d s) (v s) (j s) := by
  have b0 := polyRawBar hl (polyConst rawFlat)
    (polyRawTab (polyRawShape (polyConst [true, true]) hv (polyConst []) hj))
  have b1 := polyRawBar hd
    (polyRawPkt (polyRawShape (polyConst [false, false, true]) hv (polyConst []) hj))
    (polyRawTab (polyRawShape (polyConst [true, true]) hv (polyConst [true]) hj))
  have b2 := polyRawBar hd
    (polyRawPkt (polyRawShape (polyConst [false, false, true]) hv (polyConst [true]) hj))
    (polyRawTab (polyRawShape (polyConst [true, true]) hv (polyConst [false, true]) hj))
  have b3 := polyRawBar hd
    (polyRawPkt (polyRawShape (polyConst [false, false, true]) hv (polyConst [false, true]) hj))
    (polyConst rawFlat)
  exact polyAppend (polyAppend (polyAppend b0 b1) b2) b3

private theorem polyEmitVSumEdge : IsPolyTime emitVSumEdge := by
  have h1 : IsPolyTime rF1 := polyFirstFrame
  have h2 : IsPolyTime rF2 := polyAfterFrame.comp polyFirstFrame
  have h3 : IsPolyTime rF3 := (polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame
  have h4 : IsPolyTime rF4 :=
    ((polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame).comp polyFirstFrame
  have hBody : IsPolyTime fun s => vSumEdgeInnerBody (firstFrame s) (afterFrame s) := by
    have hc := polyFirstFrame.comp h1
    have hj := polyFirstFrame.comp h2
    have hu := polyFirstFrame.comp h3
    have hw := polyFirstFrame.comp h4
    exact polyIte (combine Bool.or (polyNatEq polyAfterFrame hu) (polyNatEq polyAfterFrame hw))
      (polyConst []) (polyVSumBars (polyFAt 6 hc) (polyFAt 3 hc) polyAfterFrame hj)
  have hInCtx : IsPolyTime fun s => rState (firstFrame s) (firstFrame (afterFrame s))
      (firstFrame (frameAt (firstFrame (afterFrame s)) (fAt 8 (firstFrame s))))
      (afterFrame (frameAt (firstFrame (afterFrame s)) (fAt 8 (firstFrame s)))) [] := by
    have heb := polyFrameAt (polyAfterFrame.comp polyFirstFrame) (polyFAt 8 polyFirstFrame)
    exact polyPack polyFirstFrame (polyPack (polyAfterFrame.comp polyFirstFrame)
      (polyPack (heb.comp polyFirstFrame) (polyPack (heb.comp polyAfterFrame) (polyConst []))))
  have hLoop := polyRangeLoop (f := vSumEdgeInnerBody) hInCtx (polyFAt 0 polyFirstFrame) hBody
    (Polynomial.C 300 * (Polynomial.X + Polynomial.C 10) ^ 3)
  have hIn : IsPolyTime fun s => rangeLoop
      (fun z => rState (firstFrame z) (firstFrame (afterFrame z))
        (firstFrame (frameAt (firstFrame (afterFrame z)) (fAt 8 (firstFrame z))))
        (afterFrame (frameAt (firstFrame (afterFrame z)) (fAt 8 (firstFrame z)))) [])
      (fun z => fAt 0 (firstFrame z)) vSumEdgeInnerBody
      (Polynomial.C 300 * (Polynomial.X + Polynomial.C 10) ^ 3)
      (delimit (firstFrame s) ++ (delimit (afterFrame s) ++ [])) :=
    (polyPack polyFirstFrame (polyPack polyAfterFrame (polyConst []))).comp hLoop
  exact polyRangeLoop
    (f := fun ctx jB => rangeLoop
      (fun s => rState (firstFrame s) (firstFrame (afterFrame s))
        (firstFrame (frameAt (firstFrame (afterFrame s)) (fAt 8 (firstFrame s))))
        (afterFrame (frameAt (firstFrame (afterFrame s)) (fAt 8 (firstFrame s)))) [])
      (fun s => fAt 0 (firstFrame s)) vSumEdgeInnerBody
      (Polynomial.C 300 * (Polynomial.X + Polynomial.C 10) ^ 3)
      (delimit ctx ++ (delimit jB ++ [])))
    polyParamCtx (polyFAt 1 polyParamCtx) hIn
    (Polynomial.C 600 * (Polynomial.X + Polynomial.C 10) ^ 5)

private theorem polyEmitVSumLast : IsPolyTime emitVSumLast :=
  polyRangeLoop (f := fun ctx vB => vSumBars (fAt 6 ctx) (fAt 3 ctx) vB (fAt 1 ctx))
    polyParamCtx (polyFAt 0 polyParamCtx)
    (polyVSumBars (polyFAt 6 polyFirstFrame) (polyFAt 3 polyFirstFrame)
      polyAfterFrame (polyFAt 1 polyFirstFrame))
    (Polynomial.C 300 * (Polynomial.X + Polynomial.C 10) ^ 4)

private theorem polyEmitEdge : IsPolyTime emitEdge := by
  have hctx := polyFirstFrame; have hj := polyAfterFrame
  have heb := polyFrameAt hj (polyFAt 8 hctx)
  have hu := heb.comp polyFirstFrame; have hw := heb.comp polyAfterFrame
  have hsl := polyRawShape (polyConst [true, false, true]) hj (polyConst []) (polyConst [])
  have hone (cB : List Bool) : IsPolyTime fun s =>
      let ctx := firstFrame s; let jB := afterFrame s
      let eb := frameAt jB (fAt 8 ctx); let uB := firstFrame eb; let wB := afterFrame eb
      let sl := rawShape [true, false, true] jB [] []
      rawBar (fAt 6 ctx) rawFlat (rawTab (rawShape [true, true] uB cB jB)) ++
      rawBar (fAt 3 ctx) (rawPkt (rawShape [false, false, true] uB cB jB))
        (rawTab (rawShape [true, true] wB cB jB)) ++
      rawBar (fAt 7 ctx) (rawPkt (rawShape [false, false, true] wB cB jB)) (rawTab sl) :=
    polyAppend (polyAppend
      (polyRawBar (polyFAt 6 hctx) (polyConst rawFlat)
        (polyRawTab (polyRawShape (polyConst [true, true]) hu (polyConst cB) hj)))
      (polyRawBar (polyFAt 3 hctx)
        (polyRawPkt (polyRawShape (polyConst [false, false, true]) hu (polyConst cB) hj))
        (polyRawTab (polyRawShape (polyConst [true, true]) hw (polyConst cB) hj))))
      (polyRawBar (polyFAt 7 hctx)
        (polyRawPkt (polyRawShape (polyConst [false, false, true]) hw (polyConst cB) hj))
        (polyRawTab hsl))
  have hsl0 := polyRawBar (polyConst [true]) (polyRawPkt hsl) (polyConst rawFlat)
  have hsl2 := polyRawBar (polyConst [false, true]) (polyRawPkt hsl) (polyConst rawFlat)
  have hBody : IsPolyTime fun s => edgeBody (firstFrame s) (afterFrame s) :=
    polyAppend (polyAppend (polyAppend (polyAppend (polyAppend (hone []) (hone [true]))
      (hone [false, true])) hsl0) hsl0) hsl2
  exact polyRangeLoop (f := edgeBody) polyParamCtx (polyFAt 1 polyParamCtx) hBody
    (Polynomial.C 500 * (Polynomial.X + Polynomial.C 10) ^ 4)

private theorem polyBarsRaw : IsPolyTime barsRaw :=
  polyAppend (polyAppend (polyAppend (polyAppend (polyAppend (polyAppend
    polyEmitSink polyEmitRootPool) polyEmitCPool) polyEmitRootSum) polyEmitVSumEdge)
    polyEmitVSumLast) polyEmitEdge

private theorem polyExpandOneBar : IsPolyTime expandOneBar := by
  have h1 : IsPolyTime rF1 := polyFirstFrame
  have h2 : IsPolyTime rF2 := polyAfterFrame.comp polyFirstFrame
  have h3 : IsPolyTime rF3 := (polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame
  have h4 : IsPolyTime rF4 :=
    ((polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame).comp polyFirstFrame
  have hStep : IsPolyTime fun s => expandBarStep (firstFrame s) (afterFrame s) := by
    have hbid := polyFirstFrame.comp h1
    have hlen := polyFirstFrame.comp h2
    have hlE := polyFirstFrame.comp h3
    have hrE := polyFirstFrame.comp h4
    have ht1 := polyAfterFrame.comp polyIncBits
    have hle := polyIte (polyAfterFrame.comp polyIsEmpty) hlE
      (polyRawPkt (polyRawShape (polyConst []) hbid polyAfterFrame (polyConst [])))
    have hre := polyIte (polyNatEq ht1 hlen) hrE
      (polyRawTab (polyRawShape (polyConst []) hbid ht1 (polyConst [])))
    exact (polyPack (polyConst [false])
      (polyPack hre (polyPack (polyConst [false]) hle))).comp polyDelimit
  have hbf := polyFrameAt (polyAfterFrame.comp polyAfterFrame) polyFirstFrame
  have hCtx : IsPolyTime fun z =>
      let b := frameAt (afterFrame (afterFrame z)) (firstFrame z)
      rState (afterFrame (afterFrame z)) (firstFrame b) (firstFrame (afterFrame b))
        (afterFrame (afterFrame b)) [] :=
    polyPack (polyAfterFrame.comp polyAfterFrame)
      (polyPack (hbf.comp polyFirstFrame) (polyPack (hbf.comp (polyAfterFrame.comp polyFirstFrame))
        (polyPack (hbf.comp (polyAfterFrame.comp polyAfterFrame)) (polyConst []))))
  have hLoop := polyRangeLoop (f := expandBarStep) hCtx (hbf.comp polyFirstFrame) hStep
    (Polynomial.C 50 * (Polynomial.X + Polynomial.C 10) ^ 2)
  have hArg := polyPack polyFirstFrame
    (polyPack (polyAfterFrame.comp polyFirstFrame) (polyAfterFrame.comp polyAfterFrame))
  exact hArg.comp hLoop

private theorem polyPiecesRaw : IsPolyTime piecesRaw := by
  have hmarks : IsPolyTime Cslib.Complexity.PolynomialEncoding.FrameMap.frameMarks := polyScan _ _ _
  have hCtx := polyPack polyBarsRaw (polyPack (polyFAt 11 polyParamCtx) (polyConst []))
  have hBd := polyUnaryToBin (polyBarsRaw.comp hmarks)
  have hF : IsPolyTime fun s => expandOneBar (delimit (firstFrame (firstFrame s)) ++
      (delimit (firstFrame (afterFrame (firstFrame s))) ++ afterFrame s)) :=
    (polyPack (polyFirstFrame.comp polyFirstFrame)
      (polyPack (polyFirstFrame.comp (polyAfterFrame.comp polyFirstFrame)) polyAfterFrame)).comp
      polyExpandOneBar
  exact polyRangeLoop
    (f := fun bw bidB => expandOneBar (delimit (firstFrame bw) ++
      (delimit (firstFrame (afterFrame bw)) ++ bidB)))
    hCtx hBd hF (Polynomial.C 200000 * (Polynomial.X + Polynomial.C 10) ^ 6)

private theorem polyEmitJigsaw : IsPolyTime emitJigsaw :=
  polyPack polyPiecesRaw (polyPack (polyFAt 9 polyParamCtx) (polyFAt 10 polyParamCtx))

/-! ### Exact agreement `emitJigsaw (encodeE n es) = bitEncode (buildJigsaw n es)` -/

private theorem length_vSumBars_le (l3 d v j : ℕ) :
    (vSumBars (encodeNat l3) (encodeNat d) (encodeNat v) (encodeNat j)).length ≤
      4 * l3 + 12 * d + 48 * v + 24 * j + 400 := by
  simp only [vSumBars, List.length_append, length_rawBar, rawFlat, rawPkt, rawTab,
    List.length_cons, List.length_nil, length_rawShape]
  have := length_encodeNat_le l3; have := length_encodeNat_le d
  have := length_encodeNat_le v; have := length_encodeNat_le j
  omega

private theorem emitVSumEdgeIn_encodeE {n : ℕ} {es : List (ℕ × ℕ)} {ctx : List Bool} {j : ℕ}
    (hj : j < es.length)
    (h0 : frameAt (encodeNat 0) ctx = encodeNat n)
    (h3 : frameAt (encodeNat 3) ctx = encodeNat (paramD n es.length))
    (h6 : frameAt (encodeNat 6) ctx = encodeNat (3 * es.length + 2))
    (h8 : frameAt (encodeNat 8) ctx =
      (es.map fun e => delimit (delimit (encodeNat e.1) ++ encodeNat e.2)).flatten)
    (hlenCtx : n + es.length ≤ ctx.length)
    (hW_ctx : paramW n es.length ≤ ctx.length) :
    rangeLoop
      (fun s => rState (firstFrame s) (firstFrame (afterFrame s))
        (firstFrame (frameAt (firstFrame (afterFrame s)) (fAt 8 (firstFrame s))))
        (afterFrame (frameAt (firstFrame (afterFrame s)) (fAt 8 (firstFrame s)))) [])
      (fun s => fAt 0 (firstFrame s)) vSumEdgeInnerBody
      (Polynomial.C 300 * (Polynomial.X + Polynomial.C 10) ^ 3)
      (delimit ctx ++ (delimit (encodeNat j) ++ [])) =
    (((List.range n).flatMap fun v =>
      if v ≠ (es.getD j (0, 0)).1 ∧ v ≠ (es.getD j (0, 0)).2 then
        [BarTag.leftV v j, .midV1 v j, .midV2 v j, .rightV v j] else []).map
      fun t => encodeBar (barOfTag n es t)).flatten := by
  have he0 : encodeNat 0 = [] := rfl
  have he1 : encodeNat 1 = [true] := rfl
  have he2 : encodeNat 2 = [false, true] := rfl
  have he3 : encodeNat 3 = [true, true] := rfl
  have he4 : encodeNat 4 = [false, false, true] := rfl
  have hvSumEq : ∀ v, vSumBars (fAt 6 ctx) (fAt 3 ctx) (encodeNat v) (encodeNat j) =
      (([BarTag.leftV v j, .midV1 v j, .midV2 v j, .rightV v j]).map
        fun t => encodeBar (barOfTag n es t)).flatten := by
    intro v
    simp only [vSumBars, fAt, h3, h6, List.map_cons, List.map_nil, List.flatten_cons,
      List.flatten_nil, List.append_nil, encodeBar, barOfTag, bitEncode_optLeft,
      bitEncode_optRight, sCIn, sCOut]
    rw [← rawShape_eq 3 v 0 j, ← rawShape_eq 4 v 0 j, ← rawShape_eq 3 v 1 j,
      ← rawShape_eq 4 v 1 j, ← rawShape_eq 3 v 2 j, ← rawShape_eq 4 v 2 j]
    simp only [he0, he1, he2, he3, he4, List.append_assoc]
  have harg_len : n + es.length ≤ (delimit ctx ++ (delimit (encodeNat j) ++ [])).length := by
    simp only [List.length_append, length_delimit]; omega
  have heb_j : frameAt (encodeNat j) (fAt 8 ctx) =
      delimit (encodeNat (es.getD j (0, 0)).1) ++ encodeNat (es.getD j (0, 0)).2 := by
    simp only [fAt, h8]
    have hmap : ((es.map fun e => delimit (encodeNat e.1) ++ encodeNat e.2).map delimit).flatten =
        (es.map fun e => delimit (delimit (encodeNat e.1) ++ encodeNat e.2)).flatten := by
      rw [List.map_map]; rfl
    rw [← hmap, frameAt_frames, List.getD_eq_getElem _ _ (by simp [hj]),
      List.getD_eq_getElem _ _ hj]
    simp
  rw [rangeLoop_eq (M := n)]
  · rw [List.flatMap_def, List.flatMap_def, List.map_flatten,
      List.flatten_flatten, List.map_map]
    congr 1; apply List.ext_getElem (by simp)
    intro v hv _
    simp only [List.length_map, List.length_range] at hv
    simp only [List.getElem_map, List.getElem_range, Function.comp_def, vSumEdgeInnerBody,
      firstFrame_delimit, afterFrame_delimit, heb_j, rF_state, decode_encodeNat]
    by_cases hvw : v = (es.getD j (0, 0)).1 ∨ v = (es.getD j (0, 0)).2
    · have h1 : (decide (v = (es.getD j (0, 0)).1) || decide (v = (es.getD j (0,
      0)).2)) = true := by
        rcases hvw with rfl | rfl <;> simp
      have h2 : ¬ (v ≠ (es.getD j (0, 0)).1 ∧ v ≠ (es.getD j (0, 0)).2) := by tauto
      rw [h1, ite_eq_left rfl, ite_eq_right h2]; rfl
    · have h1 : (decide (v = (es.getD j (0, 0)).1) || decide (v = (es.getD j (0,
      0)).2)) = false := by
        simp; tauto
      have h2 : v ≠ (es.getD j (0, 0)).1 ∧ v ≠ (es.getD j (0, 0)).2 := by tauto
      rw [h1, ite_eq_right (by decide : false ≠ true), ite_eq_left h2]
      exact hvSumEq v
  · simp [fAt, h0]
  · have hW_arg : paramW n es.length ≤ (delimit ctx ++ (delimit (encodeNat j) ++ [])).length := by
      simp only [List.length_append, length_delimit]; omega
    generalize (delimit ctx ++ (delimit (encodeNat j) ++ [])).length = A at harg_len hW_arg ⊢
    have hD_A : paramD n es.length ≤ A := by simp only [paramW] at hW_arg; omega
    refine (sum_map_le_mul _ _ (300 * (A + 10) ^ 2) fun v hv => ?_).trans ?_
    · have hvlt : v < n := List.mem_range.1 hv
      have hvlen : (vSumBars (fAt 6 ctx) (fAt 3 ctx) (encodeNat v) (encodeNat j)).length ≤
          300 * (A + 10) ^ 2 := by
        have hf3 : fAt 3 ctx = encodeNat (paramD n es.length) := h3
        have hf6 : fAt 6 ctx = encodeNat (3 * es.length + 2) := h6
        rw [hf3, hf6]
        have hvb := length_vSumBars_le (3 * es.length + 2) (paramD n es.length) v j
        have h5 : A + 10 ≤ (A + 10) ^ 2 := Nat.le_self_pow (by decide) _
        omega
      dsimp only [vSumEdgeInnerBody]
      rw [firstFrame_delimit, afterFrame_delimit, firstFrame_delimit]
      rw [(rF_state _ _ _ _ _).1, (rF_state _ _ _ _ _).2.1]
      split_ifs
      · exact Nat.zero_le _
      · exact hvlen
    · simp only [List.length_range, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_add, Polynomial.eval_X]
      have hnA : n ≤ A + 10 :=
        (Nat.le_add_right n es.length).trans (harg_len.trans (Nat.le_add_right A 10))
      have h1 : n * (300 * (A + 10) ^ 2) ≤ (A + 10) * (300 * (A + 10) ^ 2) :=
        Nat.mul_le_mul_right _ hnA
      have h2 : (A + 10) * (300 * (A + 10) ^ 2) = 300 * (A + 10) ^ 3 := by ring
      rw [← h2]; exact h1
  · simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_add, Polynomial.eval_X]
    have h1 : (delimit ctx ++ (delimit (encodeNat j) ++ [])).length + 10 ≤
        ((delimit ctx ++ (delimit (encodeNat j) ++ [])).length + 10) ^ 3 :=
      Nat.le_self_pow (by decide) _
    omega

private theorem emitEdge_encodeE {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    emitEdge (encodeE n es) =
      ((edgeTags es.length).map fun t => encodeBar (barOfTag n es t)).flatten := by
  have hL := length_encodeE_ge n es
  have hP := paramCtx_frame hb
  set x := encodeE n es
  generalize hctx_eq : paramCtx x = ctx at hP
  set m := es.length
  set L := x.length
  have hLx : x.length = L := rfl
  have he0 : encodeNat 0 = [] := rfl
  have he1 : encodeNat 1 = [true] := rfl
  have he2 : encodeNat 2 = [false, true] := rfl
  have he3 : encodeNat 3 = [true, true] := rfl
  have he4 : encodeNat 4 = [false, false, true] := rfl
  have he5 : encodeNat 5 = [true, false, true] := rfl
  have hD_le : paramD n m ≤ L ^ 2 + 10 * L + 10 := by
    simp only [paramD, paramH, paramK]; nlinarith
  unfold emitEdge
  rw [rangeLoop_eq (M := m)]
  · rw [List.flatMap_def, edgeTags, List.flatMap_def, List.map_flatten,
      List.flatten_flatten, List.map_map]
    congr 1; apply List.ext_getElem (by simp [m])
    intro j hj _
    simp only [List.length_map, List.length_range] at hj
    have hj' : j < es.length := hj
    have heb_j : frameAt (encodeNat j) (fAt 8 ctx) =
        delimit (encodeNat (es.getD j (0, 0)).1) ++ encodeNat (es.getD j (0, 0)).2 := by
      simp only [fAt, hP.2.2.2.2.2.2.2.2.1]
      have hmap : ((es.map fun e => delimit (encodeNat e.1) ++ encodeNat e.2).map delimit).flatten =
          (es.map fun e => delimit (delimit (encodeNat e.1) ++ encodeNat e.2)).flatten := by
        rw [List.map_map]; rfl
      rw [← hmap, frameAt_frames, List.getD_eq_getElem _ _ (by simp [hj']),
        List.getD_eq_getElem _ _ hj']
      simp
    simp only [List.getElem_map, List.getElem_range, Function.comp_def, hctx_eq]
    dsimp only [edgeBody]
    rw [heb_j]
    simp only [firstFrame_delimit, afterFrame_delimit, fAt, hP.2.2.2.1, hP.2.2.2.2.2.2.1,
      hP.2.2.2.2.2.2.2.1, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
      List.append_nil, encodeBar, barOfTag, bitEncode_optLeft, bitEncode_optRight,
      sCIn, sCOut, sSlack]
    rw [← rawShape_eq 5 j 0 0,
      ← rawShape_eq 3 (es.getD j (0, 0)).1 0 j, ← rawShape_eq 4 (es.getD j (0, 0)).1 0 j,
      ← rawShape_eq 3 (es.getD j (0, 0)).2 0 j, ← rawShape_eq 4 (es.getD j (0, 0)).2 0 j,
      ← rawShape_eq 3 (es.getD j (0, 0)).1 1 j, ← rawShape_eq 4 (es.getD j (0, 0)).1 1 j,
      ← rawShape_eq 3 (es.getD j (0, 0)).2 1 j, ← rawShape_eq 4 (es.getD j (0, 0)).2 1 j,
      ← rawShape_eq 3 (es.getD j (0, 0)).1 2 j, ← rawShape_eq 4 (es.getD j (0, 0)).1 2 j,
      ← rawShape_eq 3 (es.getD j (0, 0)).2 2 j, ← rawShape_eq 4 (es.getD j (0, 0)).2 2 j]
    have hsl0 : (if (0 : Fin 3).val = 2 then 2 else 1) = 1 := rfl
    have hsl1 : (if (1 : Fin 3).val = 2 then 2 else 1) = 1 := rfl
    have hsl2 : (if (2 : Fin 3).val = 2 then 2 else 1) = 2 := rfl
    simp only [he0, he1, he2, he3, he4, he5, hsl0, hsl1, hsl2, List.append_assoc, m]
  · simp [fAt, hctx_eq, hP.2.1]
  · refine (sum_map_le_mul _ _ (500 * (L + 10) ^ 3) fun j hj => ?_).trans ?_
    · have hjlt : j < m := List.mem_range.1 hj
      have hj' : j < es.length := hjlt
      have heb_j : frameAt (encodeNat j) (fAt 8 ctx) =
          delimit (encodeNat (es.getD j (0, 0)).1) ++ encodeNat (es.getD j (0, 0)).2 := by
        simp only [fAt, hP.2.2.2.2.2.2.2.2.1]
        have hmap : ((es.map fun e =>
          delimit (encodeNat e.1) ++ encodeNat e.2).map delimit).flatten =
            (es.map fun e => delimit (delimit (encodeNat e.1) ++ encodeNat e.2)).flatten := by
          rw [List.map_map]; rfl
        rw [← hmap, frameAt_frames, List.getD_eq_getElem _ _ (by simp [hj']),
          List.getD_eq_getElem _ _ hj']
        simp
      have he := hb (es.getD j (0, 0))
        (by rw [List.getD_eq_getElem _ _ hj']; exact List.getElem_mem hj')
      rw [hctx_eq]
      dsimp only [edgeBody]
      rw [heb_j]
      simp only [firstFrame_delimit, afterFrame_delimit, fAt,
        hP.2.2.2.1, hP.2.2.2.2.2.2.1, hP.2.2.2.2.2.2.2.1, List.length_append, length_rawBar,
        rawFlat, rawPkt, rawTab, List.length_cons, List.length_nil, length_rawShape]
      have h1 := length_encodeNat_le (3 * m + 2)
      have h2 := length_encodeNat_le (paramD n m)
      have h3 := length_encodeNat_le (2 * paramD n m)
      have h4 := length_encodeNat_le j
      have h5 := length_encodeNat_le (es.getD j (0, 0)).1
      have h6 := length_encodeNat_le (es.getD j (0, 0)).2
      have hpow : (L + 10) ^ 2 ≤ (L + 10) ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
      have hL0 : 0 ≤ L := Nat.zero_le L
      have hD2 : paramD n m ≤ 2 * (L + 10) ^ 2 := by nlinarith only [hD_le, hL0]
      have hL2 : L ≤ (L + 10) ^ 2 := (Nat.le_add_right L 10).trans (Nat.le_self_pow (by decide) _)
      have h1le : 1 ≤ (L + 10) ^ 2 := Nat.one_le_pow _ _ (by omega)
      omega
    · simp only [List.length_range, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_add, Polynomial.eval_X, hLx]
      have h1 : m * (500 * (L + 10) ^ 3) ≤ (L + 10) * (500 * (L + 10) ^ 3) :=
        Nat.mul_le_mul_right _ (by omega)
      have hmul : (L + 10) * (500 * (L + 10) ^ 3) = 500 * (L + 10) ^ 4 := by ring
      rw [← hmul]; exact h1
  · simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_add, Polynomial.eval_X, hLx]
    have h1 : (L + 10) ≤ (L + 10) ^ 4 := Nat.le_self_pow (by decide) _
    omega

private theorem barsRaw_tail_encodeE {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    emitVSumEdge (encodeE n es) ++ emitVSumLast (encodeE n es) ++ emitEdge (encodeE n es) =
      ((vSumEdgeTags n es ++ vSumLastTags n es.length ++ edgeTags es.length).map
        fun t => encodeBar (barOfTag n es t)).flatten := by
  have hL := length_encodeE_ge n es
  have hP := paramCtx_frame hb
  set x := encodeE n es
  have hlenCtx : n + es.length ≤ (paramCtx x).length := by
    unfold paramCtx
    simp only [List.length_append, length_delimit, x, getNU_encodeE, getMU_encodeE,
      List.length_replicate]
    omega
  have hW_ctx : paramW n es.length ≤ (paramCtx x).length := by
    have hWL := (paramLengths_encodeE n es).2.2
    unfold paramCtx
    simp only [List.length_append, length_delimit, x, hWL]
    omega
  generalize hctx_eq : paramCtx x = ctx at hP hlenCtx hW_ctx
  set m := es.length
  set L := x.length
  have hLx : x.length = L := rfl
  have he0 : encodeNat 0 = [] := rfl
  have he1 : encodeNat 1 = [true] := rfl
  have he2 : encodeNat 2 = [false, true] := rfl
  have he3 : encodeNat 3 = [true, true] := rfl
  have he4 : encodeNat 4 = [false, false, true] := rfl
  have he5 : encodeNat 5 = [true, false, true] := rfl
  have hD_le : paramD n m ≤ L ^ 2 + 10 * L + 10 := by
    simp only [paramD, paramH, paramK]; nlinarith
  have hlen_shape : ∀ t a b c : ℕ, t ≤ 5 → a ≤ L → b ≤ 3 → c ≤ m →
      (rawShape (encodeNat t) (encodeNat a) (encodeNat b) (encodeNat c)).length ≤ 4 * L + 25 := by
    intro t a b c ht ha hbb hc
    rw [length_rawShape]
    have := length_encodeNat_le t; have := length_encodeNat_le a
    have := length_encodeNat_le b; have := length_encodeNat_le c
    omega
  have hlen_bar : ∀ (len : ℕ) (lE rE : List Bool), len ≤ 3 * paramD n m + 2 →
      lE.length ≤ 4 * L + 30 → rE.length ≤ 4 * L + 30 →
      (rawBar (encodeNat len) lE rE).length ≤ 12 * L ^ 2 + 150 * L + 400 := by
    intro len lE rE hlen hl hr
    rw [length_rawBar]; have := length_encodeNat_le len; omega
  have hvSumEq : ∀ v j, vSumBars (fAt 6 ctx) (fAt 3 ctx) (encodeNat v) (encodeNat j) =
      (([BarTag.leftV v j, .midV1 v j, .midV2 v j, .rightV v j]).map
        fun t => encodeBar (barOfTag n es t)).flatten := by
    intro v j
    simp only [vSumBars, fAt, hP.2.2.2.1, hP.2.2.2.2.2.2.1, List.map_cons, List.map_nil,
      List.flatten_cons, List.flatten_nil, List.append_nil, encodeBar, barOfTag,
      bitEncode_optLeft, bitEncode_optRight, sCIn, sCOut]
    rw [← rawShape_eq 3 v 0 j, ← rawShape_eq 4 v 0 j, ← rawShape_eq 3 v 1 j,
      ← rawShape_eq 4 v 1 j, ← rawShape_eq 3 v 2 j, ← rawShape_eq 4 v 2 j]
    simp only [he0, he1, he2, he3, he4, List.append_assoc, m]
  have hVSumEdgeIn : ∀ j < m,
      rangeLoop
        (fun s => rState (firstFrame s) (firstFrame (afterFrame s))
          (firstFrame (frameAt (firstFrame (afterFrame s)) (fAt 8 (firstFrame s))))
          (afterFrame (frameAt (firstFrame (afterFrame s)) (fAt 8 (firstFrame s)))) [])
        (fun s => fAt 0 (firstFrame s)) vSumEdgeInnerBody
        (Polynomial.C 300 * (Polynomial.X + Polynomial.C 10) ^ 3)
        (delimit ctx ++ (delimit (encodeNat j) ++ [])) =
      (((List.range n).flatMap fun v =>
        if v ≠ (es.getD j (0, 0)).1 ∧ v ≠ (es.getD j (0, 0)).2 then
          [BarTag.leftV v j, .midV1 v j, .midV2 v j, .rightV v j] else []).map
        fun t => encodeBar (barOfTag n es t)).flatten :=
    fun j hj => emitVSumEdgeIn_encodeE hj hP.1 hP.2.2.2.1 hP.2.2.2.2.2.2.1
      hP.2.2.2.2.2.2.2.2.1 hlenCtx hW_ctx
  have hVSumEdge : emitVSumEdge x =
      ((vSumEdgeTags n es).map fun t => encodeBar (barOfTag n es t)).flatten := by
    unfold emitVSumEdge
    rw [rangeLoop_eq (M := m)]
    · rw [List.flatMap_def, vSumEdgeTags, List.flatMap_def, List.map_flatten,
        List.flatten_flatten, List.map_map]
      congr 1; apply List.ext_getElem (by simp [m])
      intro j hj _
      simp only [List.length_map, List.length_range] at hj
      simp only [List.getElem_map, List.getElem_range, Function.comp_def, hctx_eq]
      exact hVSumEdgeIn j hj
    · simp [fAt, hctx_eq, hP.2.1]
    · refine (sum_map_le_mul _ _ (600 * (L + 10) ^ 4) fun j hj => ?_).trans ?_
      · have hjlt : j < m := List.mem_range.1 hj
        rw [hctx_eq, hVSumEdgeIn j hjlt, List.length_flatten, List.map_map]
        have hlenL : ∀ k, ((List.range k).flatMap fun v =>
            if v ≠ (es.getD j (0, 0)).1 ∧ v ≠ (es.getD j (0, 0)).2 then
              [BarTag.leftV v j, .midV1 v j, .midV2 v j, .rightV v j] else []).length ≤ 4 * k := by
          intro k; induction k with | zero => simp | succ k ih =>
            rw [List.range_succ, List.flatMap_append, List.length_append, List.flatMap_singleton]
            split_ifs
            · simp only [List.length_cons, List.length_nil]; omega
            · simp only [List.length_nil]; omega
        refine (sum_map_le_mul _ _ (12 * L ^ 2 + 150 * L + 400) fun t ht => ?_).trans ?_
        · simp only [List.mem_flatMap, List.mem_range] at ht
          obtain ⟨v, hv, htv⟩ := ht
          split_ifs at htv
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at htv
            simp only [Function.comp_def, encodeBar, bitEncode_optLeft, bitEncode_optRight]
            rcases htv with rfl | rfl | rfl | rfl
            · exact hlen_bar _ _ _ (by simp [barOfTag, paramD, paramK, m]; omega)
                (by simp [barOfTag, rawFlat])
                (by
                  simp [barOfTag, sCIn, rawTab, ← rawShape_eq]
                  have := hlen_shape 3 v 0 j (by omega) (by omega) (by omega) (by omega); omega)
            · exact hlen_bar _ _ _ (by simp [barOfTag, m]; omega)
                (by
                  simp [barOfTag, sCOut, rawPkt, ← rawShape_eq]
                  have := hlen_shape 4 v 0 j (by omega) (by omega) (by omega) (by omega); omega)
                (by
                  simp [barOfTag, sCIn, rawTab, ← rawShape_eq]
                  have := hlen_shape 3 v 1 j (by omega) (by omega) (by omega) (by omega); omega)
            · exact hlen_bar _ _ _ (by simp [barOfTag, m]; omega)
                (by
                  simp [barOfTag, sCOut, rawPkt, ← rawShape_eq]
                  have := hlen_shape 4 v 1 j (by omega) (by omega) (by omega) (by omega); omega)
                (by
                  simp [barOfTag, sCIn, rawTab, ← rawShape_eq]
                  have := hlen_shape 3 v 2 j (by omega) (by omega) (by omega) (by omega); omega)
            · exact hlen_bar _ _ _ (by simp [barOfTag, m]; omega)
                (by
                  simp [barOfTag, sCOut, rawPkt, ← rawShape_eq]
                  have := hlen_shape 4 v 2 j (by omega) (by omega) (by omega) (by omega); omega)
                (by simp [barOfTag, rawFlat])
          · simp at htv
        · have h1 := hlenL n
          have h2 : 4 * n * (12 * L ^ 2 + 150 * L + 400) ≤ 600 * (L + 10) ^ 4 := by
            have ha : 4 * n ≤ 4 * (L + 10) := by omega
            have hb' : 12 * L ^ 2 + 150 * L + 400 ≤ 150 * (L + 10) ^ 2 := by
              have hL0 : 0 ≤ L := Nat.zero_le L; nlinarith only [hL0]
            have hc := Nat.mul_le_mul ha hb'
            have hmul : 4 * (L + 10) * (150 * (L + 10) ^ 2) = 600 * (L + 10) ^ 3 := by ring
            rw [hmul] at hc
            have hd : (L + 10) ^ 3 ≤ (L + 10) ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
            omega
          exact (Nat.mul_le_mul_right _ h1).trans h2
      · simp only [List.length_range, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
          Polynomial.eval_add, Polynomial.eval_X, hLx]
        have h1 : m * (600 * (L + 10) ^ 4) ≤ (L + 10) * (600 * (L + 10) ^ 4) :=
          Nat.mul_le_mul_right _ (by omega)
        have hmul : (L + 10) * (600 * (L + 10) ^ 4) = 600 * (L + 10) ^ 5 := by ring
        rw [← hmul]; exact h1
    · simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_add, Polynomial.eval_X, hLx]
      have h1 : (L + 10) ≤ (L + 10) ^ 5 := Nat.le_self_pow (by decide) _
      omega
  have hVSumLast : emitVSumLast x =
      ((vSumLastTags n m).map fun t => encodeBar (barOfTag n es t)).flatten := by
    unfold emitVSumLast
    rw [rangeLoop_eq (M := n)]
    · rw [List.flatMap_def, vSumLastTags, List.flatMap_def, List.map_flatten,
        List.flatten_flatten, List.map_map]
      congr 1; apply List.ext_getElem (by simp)
      intro v hv _
      simp only [List.length_map, List.length_range] at hv
      simp only [List.getElem_map, List.getElem_range, Function.comp_def, hctx_eq, fAt, hP.2.1]
      exact hvSumEq v m
    · simp [fAt, hctx_eq, hP.1]
    · refine (sum_map_le_mul _ _ (300 * (L + 10) ^ 3) fun v hv => ?_).trans ?_
      · have hvlt : v < n := List.mem_range.1 hv
        simp only [hctx_eq, vSumBars, fAt, hP.2.1, hP.2.2.2.1, hP.2.2.2.2.2.2.1, List.length_append,
          length_rawBar, rawFlat, rawPkt, rawTab, List.length_cons, List.length_nil,
            length_rawShape]
        have := length_encodeNat_le (3 * m + 2); have := length_encodeNat_le (paramD n m)
        have := length_encodeNat_le v; have := length_encodeNat_le m
        have h3 : (L + 10) ^ 2 ≤ (L + 10) ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
        nlinarith
      · simp only [List.length_range, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
          Polynomial.eval_add, Polynomial.eval_X, hLx]
        have h1 : n * (300 * (L + 10) ^ 3) ≤ (L + 10) * (300 * (L + 10) ^ 3) :=
          Nat.mul_le_mul_right _ (by omega)
        have hmul : (L + 10) * (300 * (L + 10) ^ 3) = 300 * (L + 10) ^ 4 := by ring
        rw [← hmul]; exact h1
    · simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_add, Polynomial.eval_X, hLx]
      have h1 : (L + 10) ≤ (L + 10) ^ 4 := Nat.le_self_pow (by decide) _
      omega
  have hEdge := emitEdge_encodeE hb
  rw [hVSumEdge, hVSumLast, hEdge]
  simp only [List.map_append, List.flatten_append, m]

private theorem barsRaw_encodeE {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    barsRaw (encodeE n es) = ((buildBars n es).map encodeBar).flatten := by
  have hL := length_encodeE_ge n es
  have hP := paramCtx_frame hb
  set x := encodeE n es
  have hlenCtx : n + es.length ≤ (paramCtx x).length := by
    unfold paramCtx
    simp only [List.length_append, length_delimit, x, getNU_encodeE, getMU_encodeE,
      List.length_replicate]
    omega
  have hW_ctx : paramW n es.length ≤ (paramCtx x).length := by
    have hWL := (paramLengths_encodeE n es).2.2
    unfold paramCtx
    simp only [List.length_append, length_delimit, x, hWL]
    omega
  generalize hctx_eq : paramCtx x = ctx at hP hlenCtx hW_ctx
  set m := es.length
  set L := x.length
  have hLx : x.length = L := rfl
  have he0 : encodeNat 0 = [] := rfl
  have he1 : encodeNat 1 = [true] := rfl
  have he2 : encodeNat 2 = [false, true] := rfl
  have he3 : encodeNat 3 = [true, true] := rfl
  have he4 : encodeNat 4 = [false, false, true] := rfl
  have he5 : encodeNat 5 = [true, false, true] := rfl
  have hD_le : paramD n m ≤ L ^ 2 + 10 * L + 10 := by
    simp only [paramD, paramH, paramK]; nlinarith
  have hW_le : paramW n m ≤ 3 * L ^ 2 + 35 * L + 40 := by
    simp only [paramW]; omega
  have hlen_shape : ∀ t a b c : ℕ, t ≤ 5 → a ≤ L → b ≤ 3 → c ≤ m →
      (rawShape (encodeNat t) (encodeNat a) (encodeNat b) (encodeNat c)).length ≤ 4 * L + 25 := by
    intro t a b c ht ha hbb hc
    rw [length_rawShape]
    have := length_encodeNat_le t; have := length_encodeNat_le a
    have := length_encodeNat_le b; have := length_encodeNat_le c
    omega
  have hlen_bar : ∀ (len : ℕ) (lE rE : List Bool), len ≤ 3 * paramD n m + 2 →
      lE.length ≤ 4 * L + 30 → rE.length ≤ 4 * L + 30 →
      (rawBar (encodeNat len) lE rE).length ≤ 12 * L ^ 2 + 150 * L + 400 := by
    intro len lE rE hlen hl hr
    rw [length_rawBar]; have := length_encodeNat_le len; omega
  -- 1. `emitSink`
  have hSinkFor : ∀ (v c : ℕ), v < n → c < 3 →
      emitSinkForC (encodeNat c) ctx (encodeNat v) =
        ((sinkTagsFor m v c).map fun t => encodeBar (barOfTag n es t)).flatten := by
    intro v c hv hc
    unfold emitSinkForC
    have harg_len : n + m ≤ (delimit ctx ++ (delimit (encodeNat v) ++ [])).length := by
      simp only [List.length_append, length_delimit]; omega
    have hIn : rangeLoop (fun s => delimit (firstFrame (afterFrame s)) ++ encodeNat c)
        (fun s => fAt 1 (firstFrame s)) sinkLoopBody
        (Polynomial.C 40 * (Polynomial.X + Polynomial.C 10) ^ 2)
        (delimit ctx ++ (delimit (encodeNat v) ++ [])) =
        ((List.range m).map fun j => encodeBar (barOfTag n es (.stepS v c (j + 1)))).flatten := by
      rw [rangeLoop_eq (M := m)]
      · rw [List.flatMap_def]; congr 1; apply List.ext_getElem (by simp)
        intro j hj _
        simp only [List.length_map, List.length_range] at hj
        simp only [List.getElem_map, List.getElem_range, sinkLoopBody, firstFrame_delimit,
          afterFrame_delimit, Cslib.Complexity.ClosestBinarySucc.incBits_encodeNat, encodeBar,
          barOfTag, bitEncode_optLeft, bitEncode_optRight, sCOut, sCIn]
        rw [← rawShape_eq, ← rawShape_eq]; rfl
      · simp [fAt, hP.2.1]
      · refine (sum_map_le_mul _ _ (40 * ((delimit ctx ++ (delimit (encodeNat v) ++
        [])).length + 10))
          fun j hj => ?_).trans ?_
        · have hjlt : j < m := List.mem_range.1 hj
          simp only [sinkLoopBody, firstFrame_delimit, afterFrame_delimit,
            Cslib.Complexity.ClosestBinarySucc.incBits_encodeNat, length_rawBar,
            rawPkt, rawTab, List.length_append, List.length_cons, List.length_nil,
            length_rawShape, length_delimit]
          have := length_encodeNat_le v; have := length_encodeNat_le c
          have := length_encodeNat_le j; have := length_encodeNat_le (j + 1)
          omega
        · simp only [List.length_range, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
            Polynomial.eval_add, Polynomial.eval_X]; nlinarith
      · simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
          Polynomial.eval_add, Polynomial.eval_X]; nlinarith
    rw [hIn]
    simp only [sinkTagsFor, List.map_append, List.map_cons, List.map_nil, List.flatten_append,
      List.flatten_cons, List.flatten_nil, List.append_nil, List.map_map, fAt, hP.2.1, hP.2.2.2.2.1,
      encodeBar, barOfTag, bitEncode_optLeft, bitEncode_optRight, sRootIn, sRootOut, sCIn, sCOut]
    rw [← rawShape_eq, ← rawShape_eq, ← rawShape_eq, ← rawShape_eq]
    simp only [he0, he1, he2, he3, he4, List.append_assoc, Function.comp_def, m]
  have hSink : emitSink x = ((sinkTags n m).map fun t => encodeBar (barOfTag n es t)).flatten := by
    unfold emitSink
    rw [rangeLoop_eq (M := n)]
    · rw [List.flatMap_def, sinkTags, List.flatMap_def, List.map_flatten,
        List.flatten_flatten, List.map_map]
      congr 1; apply List.ext_getElem (by simp)
      intro v hv _
      simp only [List.length_map, List.length_range] at hv
      simp only [List.getElem_map, List.getElem_range, Function.comp_def, List.map_append,
        List.flatten_append, hctx_eq]
      rw [← hSinkFor v 0 hv (by omega), ← hSinkFor v 1 hv (by omega),
        ← hSinkFor v 2 hv (by omega)]
      rfl
    · simp [fAt, hctx_eq, hP.1]
    · refine (sum_map_le_mul _ _ (500 * (L + 10) ^ 3) fun v hv => ?_).trans ?_
      · have hvlt : v < n := List.mem_range.1 hv
        rw [hctx_eq]
        change (emitSinkForC (encodeNat 0) ctx (encodeNat v) ++
          emitSinkForC (encodeNat 1) ctx (encodeNat v) ++
          emitSinkForC (encodeNat 2) ctx (encodeNat v)).length ≤ _
        rw [hSinkFor v 0 hvlt (by omega), hSinkFor v 1 hvlt (by omega),
          hSinkFor v 2 hvlt (by omega)]
        have hlen1 : ∀ c < 3,
            (((sinkTagsFor m v c).map fun t => encodeBar (barOfTag n es t)).flatten).length ≤
              (m + 3) * (12 * L ^ 2 + 150 * L + 400) := by
          intro c hc
          rw [List.length_flatten, List.map_map]
          have hsz : (sinkTagsFor m v c).length = m + 3 := by simp [sinkTagsFor]
          rw [← hsz]
          refine sum_map_le_mul _ _ _ fun t ht => ?_
          simp only [Function.comp_def, encodeBar, bitEncode_optLeft, bitEncode_optRight]
          simp only [sinkTagsFor, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
            List.mem_map, List.mem_range] at ht
          rcases ht with ((rfl | rfl) | ⟨j, hj, rfl⟩) | rfl
          · exact hlen_bar _ _ _ (by simp [barOfTag, m]) (by simp [barOfTag, rawFlat])
              (by
                simp [barOfTag, sRootIn, rawTab, ← rawShape_eq]
                have := hlen_shape 1 v c 0 (by omega) (by omega) (by omega) (by omega); omega)
          · exact hlen_bar _ _ _ (by simp [barOfTag, m])
              (by
                simp [barOfTag, sRootOut, rawPkt, ← rawShape_eq]
                have := hlen_shape 2 v c 0 (by omega) (by omega) (by omega) (by omega); omega)
              (by
                simp [barOfTag, sCIn, rawTab, ← rawShape_eq]
                have := hlen_shape 3 v c 0 (by omega) (by omega) (by omega) (by omega); omega)
          · exact hlen_bar _ _ _ (by simp [barOfTag, m])
              (by
                simp [barOfTag, sCOut, rawPkt, ← rawShape_eq]
                have := hlen_shape 4 v c j (by omega) (by omega) (by omega) (by omega); omega)
              (by
                simp [barOfTag, sCIn, rawTab, ← rawShape_eq]
                have := hlen_shape 3 v c (j + 1) (by omega) (by omega) (by omega) (by omega); omega)
          · exact hlen_bar _ _ _ (by simp [barOfTag, m])
              (by
                simp [barOfTag, sCOut, rawPkt, ← rawShape_eq]
                have := hlen_shape 4 v c m (by omega) (by omega) (by omega) (by omega); omega)
              (by simp [barOfTag, rawFlat])
        have h0 := hlen1 0 (by omega); have h1 := hlen1 1 (by omega); have h2 := hlen1 2 (by omega)
        simp only [List.length_append]
        nlinarith
      · simp only [List.length_range, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
          Polynomial.eval_add, Polynomial.eval_X, hLx]
        have h1 : n * (500 * (L + 10) ^ 3) ≤ (L + 10) * (500 * (L + 10) ^ 3) :=
          Nat.mul_le_mul_right _ (by omega)
        linarith [show (L + 10) * (500 * (L + 10) ^ 3) = 500 * (L + 10) ^ 4 by ring]
    · simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_add, Polynomial.eval_X, hLx]
      have h1 : (L + 10) ≤ (L + 10) ^ 4 := Nat.le_self_pow (by decide) _
      omega
  -- 2. `emitRootPool`
  have hRootPool : emitRootPool x =
      ((rootPoolTags n).map fun t => encodeBar (barOfTag n es t)).flatten := by
    unfold emitRootPool
    rw [rangeLoop_eq (M := n)]
    · rw [List.flatMap_def, rootPoolTags, List.flatMap_def, List.map_flatten,
        List.flatten_flatten, List.map_map]
      congr 1; apply List.ext_getElem (by simp)
      intro v hv _
      simp only [List.length_map, List.length_range] at hv
      simp only [List.getElem_map, List.getElem_range, Function.comp_def, hctx_eq, rootPoolBody,
        fAt, hP.2.2.2.2.2.1, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
        List.append_nil, encodeBar, barOfTag, bitEncode_optLeft, bitEncode_optRight, sRootIn,
          sRootOut]
      rw [← rawShape_eq 1 v 0 0, ← rawShape_eq 2 v 0 0, ← rawShape_eq 1 v 1 0,
        ← rawShape_eq 2 v 1 0, ← rawShape_eq 1 v 2 0, ← rawShape_eq 2 v 2 0]
      simp only [he0, he1, he2, List.append_assoc, m]
    · simp [fAt, hctx_eq, hP.1]
    · refine (sum_map_le_mul _ _ (200 * (L + 10) ^ 2) fun v hv => ?_).trans ?_
      · have hvlt : v < n := List.mem_range.1 hv
        simp only [hctx_eq, rootPoolBody, fAt, hP.2.2.2.2.2.1, List.length_append, length_rawBar,
          rawPkt, rawTab, List.length_cons, List.length_nil, length_rawShape]
        have := length_encodeNat_le v; have := length_encodeNat_le (1 + paramK m)
        simp only [paramK] at *; nlinarith
      · simp only [List.length_range, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
          Polynomial.eval_add, Polynomial.eval_X, hLx]
        have h1 : n * (200 * (L + 10) ^ 2) ≤ (L + 10) * (200 * (L + 10) ^ 2) :=
          Nat.mul_le_mul_right _ (by omega)
        linarith [show (L + 10) * (200 * (L + 10) ^ 2) = 200 * (L + 10) ^ 3 by ring]
    · simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_add, Polynomial.eval_X, hLx]
      have h1 : (L + 10) ≤ (L + 10) ^ 3 := Nat.le_self_pow (by decide) _
      omega
  -- 3. `emitCPool`
  have hCPoolIn : ∀ v < n,
      rangeLoop (fun s => firstFrame (afterFrame s)) (fun s => fAt 2 (firstFrame s)) cPoolInnerBody
        (Polynomial.C 200 * (Polynomial.X + Polynomial.C 10) ^ 2)
        (delimit ctx ++ (delimit (encodeNat v) ++ [])) =
      (((List.range (m + 1)).flatMap fun j =>
        [.cBar v 0 j false, .cBar v 0 j true, .cBar v 1 j false, .cBar v 1 j true,
         .cBar v 2 j false, .cBar v 2 j true]).map fun t =>
           encodeBar (barOfTag n es t)).flatten := by
    intro v hv
    have harg_len : n + m ≤ (delimit ctx ++ (delimit (encodeNat v) ++ [])).length := by
      simp only [List.length_append, length_delimit]; omega
    rw [rangeLoop_eq (M := m + 1)]
    · rw [List.flatMap_def, List.flatMap_def, List.map_flatten,
        List.flatten_flatten, List.map_map]
      congr 1; apply List.ext_getElem (by simp)
      intro j hj _
      simp only [List.length_map, List.length_range] at hj
      have hfdv : firstFrame (delimit (encodeNat v)) = encodeNat v := by
        simpa using firstFrame_delimit (encodeNat v) []
      simp only [List.getElem_map, List.getElem_range, Function.comp_def, cPoolInnerBody,
        afterFrame_delimit, List.append_nil, hfdv, List.map_cons, List.map_nil, List.flatten_cons,
        List.flatten_nil, encodeBar, barOfTag, bitEncode_optLeft, bitEncode_optRight, sCIn, sCOut]
      rw [← rawShape_eq 3 v 0 j, ← rawShape_eq 4 v 0 j, ← rawShape_eq 3 v 1 j,
        ← rawShape_eq 4 v 1 j, ← rawShape_eq 3 v 2 j, ← rawShape_eq 4 v 2 j]
      simp only [he0, he1, he2, he3, he4, List.append_assoc]
    · simp [fAt, hP.2.2.1, paramK]
    · refine (sum_map_le_mul _ _ (200 * ((delimit ctx ++ (delimit (encodeNat v) ++
      [])).length + 10))
        fun j hj => ?_).trans ?_
      · have hjlt : j < m + 1 := List.mem_range.1 hj
        simp only [cPoolInnerBody, firstFrame_delimit, afterFrame_delimit, List.length_append,
          length_rawBar, rawPkt, rawTab, List.length_cons, List.length_nil, length_rawShape,
          length_delimit]
        have := length_encodeNat_le v; have := length_encodeNat_le j; omega
      · simp only [List.length_range, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
          Polynomial.eval_add, Polynomial.eval_X]; nlinarith
    · simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_add, Polynomial.eval_X]; nlinarith
  have hCPool : emitCPool x =
      ((cPoolTags n m).map fun t => encodeBar (barOfTag n es t)).flatten := by
    unfold emitCPool
    rw [rangeLoop_eq (M := n)]
    · rw [List.flatMap_def, cPoolTags, List.flatMap_def, List.map_flatten,
        List.flatten_flatten, List.map_map]
      congr 1; apply List.ext_getElem (by simp)
      intro v hv _
      simp only [List.length_map, List.length_range] at hv
      simp only [List.getElem_map, List.getElem_range, Function.comp_def, hctx_eq]
      exact hCPoolIn v hv
    · simp [fAt, hctx_eq, hP.1]
    · refine (sum_map_le_mul _ _ (500 * (L + 10) ^ 3) fun v hv => ?_).trans ?_
      · have hvlt : v < n := List.mem_range.1 hv
        rw [hctx_eq, hCPoolIn v hvlt, List.length_flatten, List.map_map]
        have hlenL : ∀ k, ((List.range k).flatMap fun j =>
            [BarTag.cBar v 0 j false, .cBar v 0 j true, .cBar v 1 j false, .cBar v 1 j true,
             .cBar v 2 j false, .cBar v 2 j true]).length = 6 * k := by
          intro k; induction k with | zero => simp | succ k ih =>
            rw [List.range_succ, List.flatMap_append, List.length_append, List.flatMap_singleton,
              ih]
            simp; omega
        refine (sum_map_le_mul _ _ (12 * L ^ 2 + 150 * L + 400) fun t ht => ?_).trans ?_
        · simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
            or_false] at ht
          have hcbar : ∀ c j b, c < 3 → j ≤ m →
              (encodeBar (barOfTag n es (.cBar v c j b))).length ≤ 12 * L ^ 2 + 150 * L + 400 := by
            intro c j b hc hj'
            cases b
            · simp only [encodeBar, barOfTag, bitEncode_optLeft, bitEncode_optRight, sCIn, sCOut]
              exact hlen_bar _ _ _ (by omega)
                (by
                  simp [rawPkt, ← rawShape_eq]
                  have := hlen_shape 3 v c j (by omega) (by omega) (by omega) hj'; omega)
                (by
                  simp [rawTab, ← rawShape_eq]
                  have := hlen_shape 4 v c j (by omega) (by omega) (by omega) hj'; omega)
            · simp only [encodeBar, barOfTag, bitEncode_optLeft, bitEncode_optRight, sCIn, sCOut]
              exact hlen_bar _ _ _ (by omega)
                (by
                  simp [rawPkt, ← rawShape_eq]
                  have := hlen_shape 3 v c j (by omega) (by omega) (by omega) hj'; omega)
                (by
                  simp [rawTab, ← rawShape_eq]
                  have := hlen_shape 4 v c j (by omega) (by omega) (by omega) hj'; omega)
          obtain ⟨j, hj, rfl | rfl | rfl | rfl | rfl | rfl⟩ := ht
          · exact hcbar 0 j false (by omega) (by omega)
          · exact hcbar 0 j true (by omega) (by omega)
          · exact hcbar 1 j false (by omega) (by omega)
          · exact hcbar 1 j true (by omega) (by omega)
          · exact hcbar 2 j false (by omega) (by omega)
          · exact hcbar 2 j true (by omega) (by omega)
        · rw [hlenL]; nlinarith
      · simp only [List.length_range, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
          Polynomial.eval_add, Polynomial.eval_X, hLx]
        have h1 : n * (500 * (L + 10) ^ 3) ≤ (L + 10) * (500 * (L + 10) ^ 3) :=
          Nat.mul_le_mul_right _ (by omega)
        linarith [show (L + 10) * (500 * (L + 10) ^ 3) = 500 * (L + 10) ^ 4 by ring]
    · simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_add, Polynomial.eval_X, hLx]
      have h1 : (L + 10) ≤ (L + 10) ^ 4 := Nat.le_self_pow (by decide) _
      omega
  -- 4. `emitRootSum`
  have hRootSum : emitRootSum x =
      ((rootSumTags n).map fun t => encodeBar (barOfTag n es t)).flatten := by
    unfold emitRootSum
    rw [rangeLoop_eq (M := n)]
    · rw [List.flatMap_def, rootSumTags, List.flatMap_def, List.map_flatten,
        List.flatten_flatten, List.map_map]
      congr 1; apply List.ext_getElem (by simp)
      intro v hv _
      simp only [List.length_map, List.length_range] at hv
      simp only [List.getElem_map, List.getElem_range, Function.comp_def, hctx_eq, rootSumBody,
        fAt, hP.2.2.1, hP.2.2.2.1, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
        List.append_nil, encodeBar, barOfTag, bitEncode_optLeft, bitEncode_optRight, sRootIn,
          sRootOut]
      rw [← rawShape_eq 1 v 0 0, ← rawShape_eq 2 v 0 0, ← rawShape_eq 1 v 1 0,
        ← rawShape_eq 2 v 1 0, ← rawShape_eq 1 v 2 0, ← rawShape_eq 2 v 2 0]
      simp only [he0, he1, he2, List.append_assoc, m]
    · simp [fAt, hctx_eq, hP.1]
    · refine (sum_map_le_mul _ _ (300 * (L + 10) ^ 3) fun v hv => ?_).trans ?_
      · have hvlt : v < n := List.mem_range.1 hv
        simp only [hctx_eq, rootSumBody, fAt, hP.2.2.1, hP.2.2.2.1, List.length_append,
          length_rawBar,
          rawFlat, rawPkt, rawTab, List.length_cons, List.length_nil, length_rawShape]
        have := length_encodeNat_le v; have := length_encodeNat_le (paramK m)
        have := length_encodeNat_le (paramD n m); simp only [paramK] at *
        have h3 : (L + 10) ^ 2 ≤ (L + 10) ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
        nlinarith
      · simp only [List.length_range, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
          Polynomial.eval_add, Polynomial.eval_X, hLx]
        have h1 : n * (300 * (L + 10) ^ 3) ≤ (L + 10) * (300 * (L + 10) ^ 3) :=
          Nat.mul_le_mul_right _ (by omega)
        linarith [show (L + 10) * (300 * (L + 10) ^ 3) = 300 * (L + 10) ^ 4 by ring]
    · simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_add, Polynomial.eval_X, hLx]
      have h1 : (L + 10) ≤ (L + 10) ^ 4 := Nat.le_self_pow (by decide) _
      omega
  -- Combine the 7 groups.
  have hTail := barsRaw_tail_encodeE hb
  simp only [List.append_assoc] at hTail
  unfold barsRaw
  simp only [List.append_assoc]
  rw [hSink, hRootPool, hCPool, hRootSum, hTail]
  simp only [buildBars, allTags, List.map_append, List.flatten_append, List.map_map,
    Function.comp_def, List.append_assoc, m]

private theorem emitJigsaw_encodeE {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    emitJigsaw (encodeE n es) = bitEncode (buildJigsaw n es) := by
  have hL := length_encodeE_ge n es
  have hP := paramCtx_frame hb
  have hBars := barsRaw_encodeE hb
  set x := encodeE n es
  set bs := buildBars n es
  set m := es.length
  set L := x.length
  have hLx : x.length = L := rfl
  have hbars_blocks : barsRaw x =
      ((bs.map fun b => delimit (encodeNat b.len) ++
        (delimit (bitEncode (optLeft b.left)) ++
          bitEncode (optRight b.right))).map delimit).flatten := by
    rw [hBars, List.map_map]; rfl
  have hlen_le_W : ∀ b ∈ bs, b.len ≤ paramW n m := by
    intro b hb'
    obtain ⟨t, _, rfl⟩ := List.mem_map.1 hb'
    cases t with
    | stepS _ _ j => cases j <;> simp only [barOfTag, paramW, paramD, paramH, paramK, m] <;> omega
    | rootBar _ _ b => cases b <;> simp only [barOfTag, paramW, paramD, paramH, paramK, m] <;> omega
    | cBar _ _ _ b => cases b <;> simp only [barOfTag, paramW, paramD, paramH, paramK, m] <;> omega
    | slack _ k => simp only [barOfTag, paramW, paramD, paramH, paramK, m]; split_ifs <;> omega
    | _ => simp only [barOfTag, paramW, paramD, paramH, paramK, m]; omega
  have hbs_len_le : bs.length ≤ 30 * (L + 2) ^ 2 := by
    have htags : bs.length = (allTags n es).length := List.length_map _
    rw [htags]
    have h1 : (sinkTags n m).length ≤ 3 * n * (m + 3) := by
      have : ∀ k, ((List.range k).flatMap fun v =>
          sinkTagsFor m v 0 ++ sinkTagsFor m v 1 ++
            sinkTagsFor m v 2).length = k * (3 * (m + 3)) := by
        intro k; induction k with | zero => simp | succ k ih =>
          rw [List.range_succ, List.flatMap_append, List.length_append, List.flatMap_singleton, ih]
          simp [sinkTagsFor]; ring
      rw [sinkTags, this]; nlinarith
    have h2 : (rootPoolTags n).length = 6 * n := by
      have : ∀ k, (rootPoolTags k).length = 6 * k := fun k => by
        unfold rootPoolTags; induction k with | zero => simp | succ k ih =>
          rw [List.range_succ, List.flatMap_append, List.length_append, List.flatMap_singleton,
            ih]; simp; omega
      exact this n
    have h3 : (cPoolTags n m).length = 6 * n * (m + 1) := by
      simp only [cPoolTags, List.length_flatMap, List.length_cons, List.length_nil,
        List.map_const', List.sum_replicate, smul_eq_mul, List.length_range]
      ring
    have h4 : (rootSumTags n).length = 4 * n := by
      have : ∀ k, (rootSumTags k).length = 4 * k := fun k => by
        unfold rootSumTags; induction k with | zero => simp | succ k ih =>
          rw [List.range_succ, List.flatMap_append, List.length_append, List.flatMap_singleton,
            ih]; simp; omega
      exact this n
    have h5 : (vSumEdgeTags n es).length ≤ 4 * n * m := by
      have hin : ∀ j k, ((List.range k).flatMap fun v =>
          if v ≠ (es.getD j (0, 0)).1 ∧ v ≠ (es.getD j (0, 0)).2 then
            [BarTag.leftV v j, .midV1 v j, .midV2 v j, .rightV v j] else []).length ≤ 4 * k := by
        intro j k; induction k with | zero => simp | succ k ih =>
          rw [List.range_succ, List.flatMap_append, List.length_append, List.flatMap_singleton]
          split_ifs
          · simp only [List.length_cons, List.length_nil]; omega
          · simp only [List.length_nil]; omega
      have : ∀ k, ((List.range k).flatMap fun j => (List.range n).flatMap fun v =>
          if v ≠ (es.getD j (0, 0)).1 ∧ v ≠ (es.getD j (0, 0)).2 then
            [BarTag.leftV v j, .midV1 v j, .midV2 v j,
              .rightV v j] else []).length ≤ 4 * n * k := by
        intro k; induction k with | zero => simp | succ k ih =>
          rw [List.range_succ, List.flatMap_append, List.length_append, List.flatMap_singleton]
          have := hin k n; nlinarith
      exact this m
    have h6 : (vSumLastTags n m).length = 4 * n := by
      have : ∀ k, (vSumLastTags k m).length = 4 * k := fun k => by
        unfold vSumLastTags; induction k with | zero => simp | succ k ih =>
          rw [List.range_succ, List.flatMap_append, List.length_append, List.flatMap_singleton,
            ih]; simp; omega
      exact this n
    have h7 : (edgeTags m).length = 12 * m := by
      have : ∀ k, (edgeTags k).length = 12 * k := fun k => by
        unfold edgeTags; induction k with | zero => simp | succ k ih =>
          rw [List.range_succ, List.flatMap_append, List.length_append, List.flatMap_singleton,
            ih]; simp; omega
      exact this m
    simp only [allTags, List.length_append]
    nlinarith
  -- Each bar expands to `(barPieces bid b).map (delimit ∘ bitEncode)`.
  have hexp1 : ∀ bid (hbid : bid < bs.length),
      expandOneBar (delimit (barsRaw x) ++ (delimit (fAt 11 (paramCtx x)) ++ encodeNat bid)) =
        ((barPieces bid bs[bid]).map fun p => delimit (bitEncode p)).flatten := by
    intro bid hbid
    set wU := fAt 11 (paramCtx x)
    have hbm : bs[bid] ∈ bs := List.getElem_mem hbid
    have hbf : frameAt (encodeNat bid) (barsRaw x) =
        delimit (encodeNat bs[bid].len) ++
          (delimit (bitEncode (optLeft bs[bid].left)) ++ bitEncode (optRight bs[bid].right)) := by
      rw [hbars_blocks, frameAt_frames, List.getD_eq_getElem _ _ (by simp [hbid])]
      simp
    have hlen_S_aux : bs[bid].len ≤ paramW n m := hlen_le_W _ hbm
    have hbf_len_aux : (frameAt (encodeNat bid) (barsRaw x)).length ≤ (barsRaw x).length := by
      rw [hbars_blocks, frameAt_frames, List.getD_eq_getElem _ _ (by simp [hbid]),
        List.length_flatten, List.map_map]
      let f0 : Bar → List Bool := fun b => delimit (encodeNat b.len) ++
        (delimit (bitEncode (optLeft b.left)) ++ bitEncode (optRight b.right))
      have hmem : (delimit (f0 bs[bid])).length ∈
          ((bs.map f0).map (fun l => (delimit l).length)) :=
        List.mem_map.2 ⟨f0 bs[bid], List.mem_map.2 ⟨bs[bid], hbm, rfl⟩, rfl⟩
      have hle := List.le_sum_of_mem hmem
      simp only [List.getElem_map, length_delimit, f0, Function.comp_def] at hle ⊢; omega
    generalize bs[bid] = b at hbf hlen_S_aux ⊢
    set S := (delimit (barsRaw x) ++ (delimit wU ++ encodeNat bid)).length
    have hSx : (delimit (barsRaw x) ++ (delimit wU ++ encodeNat bid)).length = S := rfl
    have hW_S : paramW n m ≤ S := by
      have := hP.2.2.2.2.2.2.2.2.2.2.2.1
      simp only [S, wU, fAt, List.length_append, length_delimit]; omega
    have hlen_S : b.len ≤ S := hlen_S_aux.trans hW_S
    have hbid_S : (encodeNat bid).length ≤ S := by
      simp only [S, List.length_append, length_delimit]; omega
    have hbf_S : (bitEncode (optLeft b.left)).length + (bitEncode (optRight b.right)).length ≤
      S := by
      rw [hbf] at hbf_len_aux
      simp only [List.length_append, length_delimit] at hbf_len_aux
      simp only [S, List.length_append, length_delimit]; omega
    unfold expandOneBar
    rw [rangeLoop_eq (M := b.len)]
    · rw [List.flatMap_def, barPieces, List.map_map]
      congr 1; apply List.ext_getElem (by simp)
      intro t ht _
      simp only [List.length_map, List.length_range] at ht
      simp only [List.getElem_map, List.getElem_range, Function.comp_def, expandBarStep,
        firstFrame_delimit, afterFrame_delimit, hbf, rF_state,
        Cslib.Complexity.ClosestBinarySucc.incBits_encodeNat, decode_encodeNat]
      have hte : (encodeNat t).isEmpty = decide (t = 0) := by
        cases t with
        | zero => rfl
        | succ t =>
          rw [← Cslib.Complexity.ClosestBinarySucc.incBits_encodeNat]
          cases h : encodeNat t with
          | nil => rfl
          | cons bit rest => cases bit <;> rfl
      have he0' : ([] : List Bool) = encodeNat 0 := rfl
      have hoptL : ∀ s, rawPkt (encodeNat s) = bitEncode (optLeft (some s)) := fun s =>
        (bitEncode_optLeft (some s)).symm
      have hoptR : ∀ s, rawTab (encodeNat s) = bitEncode (optRight (some s)) := fun s =>
        (bitEncode_optRight (some s)).symm
      rw [hte, he0', rawShape_eq 0 bid t 0, rawShape_eq 0 bid (t + 1) 0, hoptL, hoptR]
      change rawPiece (if decide (t + 1 = b.len) = true then bitEncode (optRight b.right)
          else bitEncode (optRight (some (shapeCode 0 bid (t + 1) 0))))
        (if decide (t = 0) = true then bitEncode (optLeft b.left)
          else bitEncode (optLeft (some (shapeCode 0 bid t 0)))) = _
      dsimp only [barPiece]
      by_cases ht0 : t = 0 <;> by_cases htl : t + 1 = b.len
      · rw [decide_eq_true ht0, decide_eq_true htl, ite_eq_left rfl, ite_eq_left rfl,
          ite_eq_left ht0, ite_eq_left htl]
        exact rawPiece_eq _ _
      · rw [decide_eq_true ht0, decide_eq_false htl, ite_eq_left rfl,
          ite_eq_right (by decide : false ≠ true), ite_eq_left ht0, ite_eq_right htl]
        exact rawPiece_eq _ _
      · rw [decide_eq_false ht0, decide_eq_true htl, ite_eq_left rfl,
          ite_eq_right (by decide : false ≠ true), ite_eq_right ht0, ite_eq_left htl]
        exact rawPiece_eq _ _
      · rw [decide_eq_false ht0, decide_eq_false htl,
          ite_eq_right (by decide : false ≠ true), ite_eq_right (by decide : false ≠ true),
          ite_eq_right ht0, ite_eq_right htl]
        exact rawPiece_eq _ _
    · simp [firstFrame_delimit, afterFrame_delimit, hbf]
    · refine (sum_map_le_mul _ _ (50 * (S + 10)) fun t ht => ?_).trans ?_
      · have htlt : t < b.len := List.mem_range.1 ht
        simp only [expandBarStep, firstFrame_delimit, afterFrame_delimit, hbf, rF_state,
          Cslib.Complexity.ClosestBinarySucc.incBits_encodeNat, rawPiece, List.length_append,
          length_delimit, List.length_singleton]
        have h1 : (if (encodeNat t).isEmpty then bitEncode (optLeft b.left)
            else rawPkt (rawShape [] (encodeNat bid) (encodeNat t) [])).length ≤ 4 * S + 20 := by
          split_ifs
          · omega
          · simp only [rawPkt, List.length_append, List.length_cons, List.length_nil,
            length_rawShape]
            have := length_encodeNat_le t; omega
        have h2 : (if decide (decodeNat (encodeNat (t + 1)) = decodeNat (encodeNat b.len)) then
            bitEncode (optRight b.right)
            else rawTab (rawShape [] (encodeNat bid) (encodeNat (t + 1)) [])).length ≤
              4 * S + 20 := by
          split_ifs
          · omega
          · simp only [rawTab, List.length_append, List.length_cons, List.length_nil,
            length_rawShape]
            have := length_encodeNat_le (t + 1); omega
        omega
      · simp only [List.length_range, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
          Polynomial.eval_add, Polynomial.eval_X, firstFrame_delimit, afterFrame_delimit, hSx]
        have h1 : b.len * (50 * (S + 10)) ≤ (S + 10) * (50 * (S + 10)) :=
          Nat.mul_le_mul_right _ (by omega)
        have h2 : (S + 10) * (50 * (S + 10)) = 50 * (S + 10) ^ 2 := by ring
        rw [← h2]; exact h1
    · simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_add, Polynomial.eval_X, firstFrame_delimit, afterFrame_delimit, hSx]
      have h1 : S + 10 ≤ (S + 10) ^ 2 := Nat.le_self_pow (by decide) _
      omega
  -- Outer `piecesRaw` loop.
  have hPieces : piecesRaw x = bitEncode (expandBars bs) := by
    unfold piecesRaw
    rw [rangeLoop_eq (M := bs.length)]
    · rw [Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap, expandBars]
      rw [List.flatMap_def, List.flatMap_def, List.flatMap_def,
        List.map_flatten, List.flatten_flatten, List.map_map]
      congr 1; apply List.ext_getElem (by simp)
      intro bid hbid _
      simp only [List.length_map, List.length_range] at hbid
      simp only [List.getElem_map, List.getElem_range, Function.comp_def, firstFrame_delimit,
        afterFrame_delimit]
      rw [hexp1 bid hbid]
      have hzip : bs.zipIdx[bid]'(by simp [hbid]) = (bs[bid], bid) := by simp
      rw [hzip]
    · rw [hbars_blocks, Cslib.Complexity.PolynomialEncoding.FrameMap.frameMarks_frames]
      simp
    · refine (sum_map_le_mul _ _ (4000 * (L + 10) ^ 4) fun bid hbid => ?_).trans ?_
      · have hbid_lt : bid < bs.length := List.mem_range.1 hbid
        simp only [firstFrame_delimit, afterFrame_delimit]
        rw [hexp1 bid hbid_lt, List.length_flatten, List.map_map]
        have hD_le : paramD n m ≤ L ^ 2 + 10 * L + 10 := by
          simp only [paramD, paramH, paramK]; nlinarith
        have hW_le : paramW n m ≤ 3 * L ^ 2 + 35 * L + 40 := by simp only [paramW]; omega
        have hbl := hlen_le_W bs[bid] (List.getElem_mem hbid_lt)
        have hlen_exp : (barPieces bid bs[bid]).length = bs[bid].len := by simp [barPieces]
        have he_lens : (encodeNat 0).length = 0 ∧ (encodeNat 1).length = 1 ∧
            (encodeNat 2).length = 2 ∧ (encodeNat 3).length = 2 ∧
            (encodeNat 4).length = 3 ∧ (encodeNat 5).length = 3 := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        refine (sum_map_le_mul _ _ (1000 * (L + 10) ^ 2) fun p hp => ?_).trans ?_
        · simp only [barPieces, List.mem_map, List.mem_range] at hp
          obtain ⟨t, ht, rfl⟩ := hp
          simp only [Function.comp_def, barPiece, ← rawPiece_eq]
          have hpiece_len : ∀ (rE lE : List Bool), rE.length ≤ 100 * (L + 10) ^ 2 →
              lE.length ≤ 100 * (L + 10) ^ 2 → (rawPiece rE lE).length ≤ 1000 * (L + 10) ^ 2 := by
            intro rE lE hr hl
            have hL2 : 1 ≤ (L + 10) ^ 2 := by nlinarith
            simp only [rawPiece, List.length_append, length_delimit, List.length_singleton]; omega
          apply hpiece_len
          · by_cases htl : t + 1 = bs[bid].len
            · simp only [ite_eq_left htl, bitEncode_optRight]
              cases ho : bs[bid].right with
              | none =>
                have hL1 : 1 ≤ (L + 10) ^ 2 := Nat.one_le_pow _ _ (by omega)
                simp only [rawFlat, List.length_singleton]; omega
              | some s =>
                have htag : ∃ tg ∈ allTags n es, barOfTag n es tg = bs[bid] :=
                  List.mem_map.1 (List.getElem_mem hbid_lt)
                obtain ⟨tg, htg, hbeq⟩ := htag
                rw [← hbeq] at ho
                simp only [rawTab, List.length_append, List.length_cons, List.length_nil]
                rw [mem_allTags_iff] at htg
                have hs_le : (encodeNat s).length ≤ 4 * L + 25 := by
                  cases tg with
                  | startS v c =>
                    simp only [barOfTag, Option.some.injEq] at ho; subst ho
                    rw [sRootIn, ← rawShape_eq, length_rawShape]
                    have := length_encodeNat_le v; have := length_encodeNat_le c
                    simp only [he_lens]; omega
                  | stepS v c j =>
                    cases j with
                    | zero =>
                      simp only [barOfTag, Option.some.injEq] at ho; subst ho
                      rw [sCIn, ← rawShape_eq, length_rawShape]
                      have := length_encodeNat_le v; have := length_encodeNat_le c
                      simp only [he_lens]; omega
                    | succ k =>
                      simp only [barOfTag, Option.some.injEq] at ho; subst ho
                      rw [sCIn, ← rawShape_eq, length_rawShape]
                      have := length_encodeNat_le v; have := length_encodeNat_le c
                      have := length_encodeNat_le (k + 1)
                      simp only [he_lens]; omega
                  | endS _ _ | rightRS _ | rightV _ _ | slack _ _ => simp [barOfTag] at ho
                  | rootBar v c b =>
                    cases b with
                    | false =>
                      simp only [barOfTag, Option.some.injEq] at ho; subst ho
                      rw [sRootOut, ← rawShape_eq, length_rawShape]
                      have := length_encodeNat_le v; have := length_encodeNat_le c
                      simp only [he_lens]; omega
                    | true =>
                      simp only [barOfTag, Option.some.injEq] at ho; subst ho
                      rw [sRootOut, ← rawShape_eq, length_rawShape]
                      have := length_encodeNat_le v; have := length_encodeNat_le c
                      simp only [he_lens]; omega
                  | cBar v c j b =>
                    cases b with
                    | false =>
                      simp only [barOfTag, Option.some.injEq] at ho; subst ho
                      rw [sCOut, ← rawShape_eq, length_rawShape]
                      have := length_encodeNat_le v; have := length_encodeNat_le c
                      have := length_encodeNat_le j
                      simp only [he_lens]; omega
                    | true =>
                      simp only [barOfTag, Option.some.injEq] at ho; subst ho
                      rw [sCOut, ← rawShape_eq, length_rawShape]
                      have := length_encodeNat_le v; have := length_encodeNat_le c
                      have := length_encodeNat_le j
                      simp only [he_lens]; omega
                  | leftRS v | midRS1 v | midRS2 v =>
                    simp only [barOfTag, Option.some.injEq] at ho; subst ho
                    rw [sRootIn, ← rawShape_eq, length_rawShape]
                    have := length_encodeNat_le v
                    simp only [he_lens]; omega
                  | leftV v j | midV1 v j | midV2 v j =>
                    simp only [barOfTag, Option.some.injEq] at ho; subst ho
                    have hjle : j ≤ m := by
                      rcases htg.2 with rfl | h'
                      · exact le_rfl
                      · exact le_of_lt h'.1
                    rw [sCIn, ← rawShape_eq, length_rawShape]
                    have := length_encodeNat_le v; have := length_encodeNat_le j
                    simp only [he_lens]; omega
                  | leftE j c | midE j c =>
                    simp only [barOfTag, Option.some.injEq] at ho; subst ho
                    have he := hb (es.getD j (0, 0))
                      (by rw [List.getD_eq_getElem _ _ htg.1]; exact List.getElem_mem htg.1)
                    rw [sCIn, ← rawShape_eq, length_rawShape]
                    have := length_encodeNat_le (es.getD j (0, 0)).1
                    have := length_encodeNat_le (es.getD j (0, 0)).2
                    have := length_encodeNat_le c; have := length_encodeNat_le j
                    simp only [he_lens]; omega
                  | preSlack j c =>
                    simp only [barOfTag, Option.some.injEq] at ho; subst ho
                    rw [sSlack, ← rawShape_eq, length_rawShape]
                    have := length_encodeNat_le j
                    simp only [he_lens]; omega
                nlinarith only [hs_le]
            · rw [ite_eq_right htl]
              change (bitEncode (optRight (some (shapeCode 0 bid (t + 1) 0)))).length ≤ _
              rw [bitEncode_optRight]; dsimp only; rw [← rawShape_eq]
              simp only [rawTab, List.length_append, List.length_cons, List.length_nil,
                length_rawShape, he_lens]
              have h1 := length_encodeNat_le bid
              have h2 := length_encodeNat_le (t + 1)
              have h3 : bid ≤ 30 * (L + 2) ^ 2 := by omega
              have h4 : (L + 2) ^ 2 ≤ (L + 10) ^ 2 := Nat.pow_le_pow_left (by omega) 2
              have h5 : t + 1 ≤ 3 * L ^ 2 + 35 * L + 40 := by omega
              have h6 : 3 * L ^ 2 + 35 * L + 40 ≤ 4 * (L + 10) ^ 2 := by
                have hL0 : 0 ≤ L := Nat.zero_le L; nlinarith only [hL0]
              have h7 : 1 ≤ (L + 10) ^ 2 := Nat.one_le_pow _ _ (by omega)
              omega
          · by_cases ht0 : t = 0
            · simp only [ite_eq_left ht0, bitEncode_optLeft]
              cases ho : bs[bid].left with
              | none =>
                have hL1 : 1 ≤ (L + 10) ^ 2 := Nat.one_le_pow _ _ (by omega)
                simp only [rawFlat, List.length_singleton]; omega
              | some s =>
                have htag : ∃ tg ∈ allTags n es, barOfTag n es tg = bs[bid] :=
                  List.mem_map.1 (List.getElem_mem hbid_lt)
                obtain ⟨tg, htg, hbeq⟩ := htag
                rw [← hbeq] at ho
                simp only [rawPkt, List.length_append, List.length_cons, List.length_nil]
                rw [mem_allTags_iff] at htg
                have hs_le : (encodeNat s).length ≤ 4 * L + 25 := by
                  cases tg with
                  | startS _ _ | leftRS _ | leftV _ _ | leftE _ _ => simp [barOfTag] at ho
                  | stepS v c j =>
                    cases j with
                    | zero =>
                      simp only [barOfTag, Option.some.injEq] at ho; subst ho
                      rw [sRootOut, ← rawShape_eq, length_rawShape]
                      have := length_encodeNat_le v; have := length_encodeNat_le c
                      simp only [he_lens]; omega
                    | succ k =>
                      simp only [barOfTag, Option.some.injEq] at ho; subst ho
                      rw [sCOut, ← rawShape_eq, length_rawShape]
                      have := length_encodeNat_le v; have := length_encodeNat_le c
                      have := length_encodeNat_le k
                      simp only [he_lens]; omega
                  | endS v c =>
                    simp only [barOfTag, Option.some.injEq] at ho; subst ho
                    rw [sCOut, ← rawShape_eq, length_rawShape]
                    have := length_encodeNat_le v; have := length_encodeNat_le c
                    have := length_encodeNat_le es.length
                    simp only [he_lens]; omega
                  | rootBar v c b =>
                    cases b with
                    | false =>
                      simp only [barOfTag, Option.some.injEq] at ho; subst ho
                      rw [sRootIn, ← rawShape_eq, length_rawShape]
                      have := length_encodeNat_le v; have := length_encodeNat_le c
                      simp only [he_lens]; omega
                    | true =>
                      simp only [barOfTag, Option.some.injEq] at ho; subst ho
                      rw [sRootIn, ← rawShape_eq, length_rawShape]
                      have := length_encodeNat_le v; have := length_encodeNat_le c
                      simp only [he_lens]; omega
                  | cBar v c j b =>
                    cases b with
                    | false =>
                      simp only [barOfTag, Option.some.injEq] at ho; subst ho
                      rw [sCIn, ← rawShape_eq, length_rawShape]
                      have := length_encodeNat_le v; have := length_encodeNat_le c
                      have := length_encodeNat_le j
                      simp only [he_lens]; omega
                    | true =>
                      simp only [barOfTag, Option.some.injEq] at ho; subst ho
                      rw [sCIn, ← rawShape_eq, length_rawShape]
                      have := length_encodeNat_le v; have := length_encodeNat_le c
                      have := length_encodeNat_le j
                      simp only [he_lens]; omega
                  | midRS1 v | midRS2 v | rightRS v =>
                    simp only [barOfTag, Option.some.injEq] at ho; subst ho
                    rw [sRootOut, ← rawShape_eq, length_rawShape]
                    have := length_encodeNat_le v
                    simp only [he_lens]; omega
                  | midV1 v j | midV2 v j | rightV v j =>
                    simp only [barOfTag, Option.some.injEq] at ho; subst ho
                    have hjle : j ≤ m := by
                      rcases htg.2 with rfl | h'
                      · exact le_rfl
                      · exact le_of_lt h'.1
                    rw [sCOut, ← rawShape_eq, length_rawShape]
                    have := length_encodeNat_le v; have := length_encodeNat_le j
                    simp only [he_lens]; omega
                  | midE j c | preSlack j c =>
                    simp only [barOfTag, Option.some.injEq] at ho; subst ho
                    have he := hb (es.getD j (0, 0))
                      (by rw [List.getD_eq_getElem _ _ htg.1]; exact List.getElem_mem htg.1)
                    rw [sCOut, ← rawShape_eq, length_rawShape]
                    have := length_encodeNat_le (es.getD j (0, 0)).1
                    have := length_encodeNat_le (es.getD j (0, 0)).2
                    have := length_encodeNat_le c; have := length_encodeNat_le j
                    simp only [he_lens]; omega
                  | slack j _ =>
                    simp only [barOfTag, Option.some.injEq] at ho; subst ho
                    rw [sSlack, ← rawShape_eq, length_rawShape]
                    have := length_encodeNat_le j
                    simp only [he_lens]; omega
                nlinarith only [hs_le]
            · rw [ite_eq_right ht0]
              change (bitEncode (optLeft (some (shapeCode 0 bid t 0)))).length ≤ _
              rw [bitEncode_optLeft]; dsimp only; rw [← rawShape_eq]
              simp only [rawPkt, List.length_append, List.length_cons, List.length_nil,
                length_rawShape, he_lens]
              have h1 := length_encodeNat_le bid
              have h2 := length_encodeNat_le t
              have h3 : bid ≤ 30 * (L + 2) ^ 2 := by omega
              have h4 : (L + 2) ^ 2 ≤ (L + 10) ^ 2 := Nat.pow_le_pow_left (by omega) 2
              have h5 : t ≤ 3 * L ^ 2 + 35 * L + 40 := by omega
              have h6 : 3 * L ^ 2 + 35 * L + 40 ≤ 4 * (L + 10) ^ 2 := by
                have hL0 : 0 ≤ L := Nat.zero_le L; nlinarith only [hL0]
              have h7 : 1 ≤ (L + 10) ^ 2 := Nat.one_le_pow _ _ (by omega)
              omega
        · rw [hlen_exp]
          have hbl' : bs[bid].len ≤ 4 * (L + 10) ^ 2 := by
            have hL0 : 0 ≤ L := Nat.zero_le L; nlinarith only [hbl, hW_le, hL0]
          have hm := Nat.mul_le_mul_right (1000 * (L + 10) ^ 2) hbl'
          have hmul : 4 * (L + 10) ^ 2 * (1000 * (L + 10) ^ 2) = 4000 * (L + 10) ^ 4 := by ring
          rw [← hmul]; exact hm
      · simp only [List.length_range, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
          Polynomial.eval_add, Polynomial.eval_X, hLx]
        have h1 : bs.length ≤ 30 * (L + 10) ^ 2 := by
          have hL2 : (L + 2) ^ 2 ≤ (L + 10) ^ 2 := Nat.pow_le_pow_left (by omega) 2; omega
        have h2 := Nat.mul_le_mul_right (4000 * (L + 10) ^ 4) h1
        have hmul : 30 * (L + 10) ^ 2 * (4000 * (L + 10) ^ 4) = 120000 * (L + 10) ^ 6 := by ring
        rw [hmul] at h2; omega
    · simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_add, Polynomial.eval_X, hLx]
      have h1 : bs.length ≤ 30 * (L + 10) ^ 2 := by
        have hL2 : (L + 2) ^ 2 ≤ (L + 10) ^ 2 := Nat.pow_le_pow_left (by omega) 2; omega
      have h2 : (L + 10) ^ 2 ≤ (L + 10) ^ 6 := Nat.pow_le_pow_right (by omega) (by decide)
      omega
  -- Assemble final `JigsawPuzzleInstance` bitstring.
  unfold emitJigsaw buildJigsaw
  rw [hPieces]
  simp only [fAt, hP.2.2.2.2.2.2.2.2.2.1, hP.2.2.2.2.2.2.2.2.2.2.1]
  rfl

/-- **SAT reduces to JIGSAW PUZZLE.** The reduction is polynomial-time and preserves the decision
on every bit string.

For the underlying NP-hardness result: Demaine and Demaine (2007), Corollary 2. -/
public theorem satDec_polyManyOneRed_jigsawPuzzle :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec jigsawPuzzleDec := by
  refine ⟨emitJigsaw ∘ Cslib.Complexity.Karp.reduceCol,
    Cslib.Complexity.Karp.isPolyTime_reduceCol.comp polyEmitJigsaw, fun x => ?_⟩
  rw [Cslib.Complexity.Karp.satDec_eq_col3Dec_reduceCol]
  have hcol : ∀ (n : ℕ) (hn : 0 < n) (es : List (ℕ × ℕ)),
      (∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) →
      Cslib.Complexity.Karp.col3Dec (encodeE n es) =
        jigsawPuzzleDec (emitJigsaw (encodeE n es)) := by
    intro n hn es hb
    rw [emitJigsaw_encodeE hb]
    have hwf : WellFormed (buildJigsaw n es) := wellFormed_buildJigsaw hn es
    have hiff := buildJigsaw_feasible_iff hb
    apply Bool.eq_iff_iff.2
    rw [Cslib.Complexity.Karp.col3Dec_encodeE_eq_true,
      Cslib.Complexity.Karp.colorable_iff_exists_colProper hb]
    simp only [jigsawPuzzleDec, MetaMathlibExt.BitstringEncoding.bitDecode_bitEncode,
      decide_eq_true_eq, hwf, true_and]
    exact ⟨fun ⟨_, h⟩ => hiff.2 h, fun h => ⟨fun e he => ⟨(hb e he).1, (hb e he).2.1⟩, hiff.1 h⟩⟩
  simp only [Function.comp_apply, Cslib.Complexity.Karp.reduceCol]
  cases h : Cslib.CookLevin.decodeCNF x with
  | none =>
    exact hcol 4 (by omega) [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)] (by decide)
  | some φ =>
    exact hcol (Cslib.Complexity.Karp.colSt φ).next
      (by have := (Cslib.Complexity.Karp.colGood_colSt φ).three_le; omega)
      (Cslib.Complexity.Karp.colSt φ).em.reverse
      fun e he => (Cslib.Complexity.Karp.colGood_colSt φ).em_lt e (List.mem_reverse.1 he)

end

end MetaMathlibExt.Complexity.NPComplete.JigsawPuzzle
