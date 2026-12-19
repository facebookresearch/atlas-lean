/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.PolynomialEncoding.ScanIterate
import CSLibExt.Complexity.NPComplete.ThreeDimensionalMatching.Internal.UnaryEmitter

/-! # Tests for `ScanIterate` and `ThreeDimensionalMatching.Internal.UnaryEmitter` -/

namespace MetaMathlibExt.Complexity.NPComplete.ThreeDimensionalMatching.Internal

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open Cslib.Complexity.PolynomialEncoding.StreamScan

-- `scan_length_le` and `isPolyTime_iter` on the identity scan.
example (l : List Bool) :
    (scan (fun (_ : Unit) b => ((), [b])) (fun _ => []) () l).length ≤ l.length + 0 :=
  scan_length_le _ _ (fun _ => 0) (fun _ _ => by simp) (fun _ => by simp) () l

example :
    MetaMathlibExt.ComplexityTheory.IsPolyTime
      (fun x => prependConst []
        ((scan (fun (_ : Unit) b => ((), [b])) (fun _ => []) ())^[3 * (prependConst [] x).length + 1]
          (prependConst [] x))) :=
  isPolyTime_iter (isPolyTime_prependConst []) (isPolyTime_prependConst [])
    (fun (_ : Unit) b => ((), [b])) (fun _ => []) () 0
    (fun l => scan_length_le _ _ (fun _ => 0) (fun _ _ => by simp) (fun _ => by simp) () l)

-- `prependConst` on nonempty and empty inputs, and its polynomial-time certificate.
example : prependConst [true, false] [true] = [true, false, true] :=
  prependConst_eq [true, false] [true]

example : prependConst [true, false] [] = [true, false] :=
  prependConst_eq [true, false] []

example : prependConst [] [] = [] :=
  prependConst_eq [] []

example : MetaMathlibExt.ComplexityTheory.IsPolyTime (prependConst [false]) :=
  isPolyTime_prependConst [false]

-- `padN` length lower bounds at depths 0, 1, and 2, and its polynomial-time certificate.
example : 7 ≤ (padN 0 []).length :=
  padN_length_ge 0 []

example : 49 ≤ (padN 1 []).length :=
  padN_length_ge 1 []

example : 2401 ≤ (padN 2 []).length :=
  padN_length_ge 2 []

example : MetaMathlibExt.ComplexityTheory.IsPolyTime (padN 2) :=
  isPolyTime_padN 2

-- `runPadded` on the identity scan preserves the input and is polynomial-time.
example (x : List Bool) :
    runPadded 0 (fun (_ : Unit) b => ((), [b])) (fun _ => []) ()
      (prependConst []) (prependConst []) x = x := by
  rw [runPadded_eq, prependConst_eq, prependConst_eq, List.nil_append, List.nil_append]
  have hid : ∀ y, scan (fun (_ : Unit) b => ((), [b])) (fun _ => []) () y = y := fun y => by
    induction y with
    | nil => rfl
    | cons b y ih => simp [scan, ih]
  have hiter : ∀ k y,
      (scan (fun (_ : Unit) b => ((), [b])) (fun _ => []) ())^[k] y = y := fun k y => by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply, hid, ih]
  exact hiter _ x

example :
    MetaMathlibExt.ComplexityTheory.IsPolyTime
      (runPadded 0 (fun (_ : Unit) b => ((), [b])) (fun _ => []) ()
        (prependConst []) (prependConst [])) :=
  isPolyTime_runPadded 0 (fun (_ : Unit) b => ((), [b])) (fun _ => []) ()
    (isPolyTime_prependConst []) (isPolyTime_prependConst []) 0
    (fun l => scan_length_le _ _ (fun _ => 0) (fun _ _ => by simp) (fun _ => by simp) () l)

-- `code5`, `ofBits5`, `Buf5.len`, and `feed5` concrete evaluations, length, and scan step.
example : code5 0 = [false, false, false, false, false] := rfl
example : code5 31 = [true, true, true, true, true] := rfl
example (n : Fin 32) : (code5 n).length = 5 := length_code5 n
example : ofBits5 true false true false true = 21 := rfl
example : (Buf5.b4 true false true false).len = 4 := rfl

example (n : Fin 32) (rest : List Bool) :
    scan (fun buf b => feed5 id (fun m => (.b0, code5 m)) buf b) (fun _ => []) .b0
        (code5 n ++ rest) =
      code5 n ++ scan (fun buf b => feed5 id (fun m => (.b0, code5 m)) buf b) (fun _ => [])
        .b0 rest :=
  scan_feed5 id (fun m => (.b0, code5 m)) (fun _ _ => rfl) n rest

-- `uNum`, `uTriple`, `uInst`, and `unaryInstToBin` on concrete, empty, and malformed instances.
example : uNum 0 = [false] := rfl
example : uNum 2 = [true, true, true, true, false] := rfl
example : uTriple (0, 1, 0) = [false, true, true, false, false] := rfl

example :
    unaryInstToBin (uInst (2, [(0, 0, 0), (1, 1, 1)])) =
      bitEncode ((2, [(0, 0, 0), (1, 1, 1)]) : ThreeDimensionalMatchingInstance) :=
  unaryInstToBin_uInst _

example :
    bitDecode (α := ThreeDimensionalMatchingInstance)
      (unaryInstToBin (uInst (1, [(0, 0, 0)]))) = some (1, [(0, 0, 0)]) := by
  rw [unaryInstToBin_uInst, bitDecode_bitEncode]

example :
    unaryInstToBin (uInst (0, [])) =
      bitEncode ((0, []) : ThreeDimensionalMatchingInstance) :=
  unaryInstToBin_uInst (0, [])

example :
    bitDecode (α := ThreeDimensionalMatchingInstance)
      (unaryInstToBin (uInst (0, []))) = some (0, []) := by
  rw [unaryInstToBin_uInst, bitDecode_bitEncode]

example :
    threeDimensionalMatchingDec (unaryInstToBin (uInst (0, []))) = true := by
  classical
  rw [unaryInstToBin_uInst]
  simp only [threeDimensionalMatchingDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by unfold WellFormed; decide, [], List.nil_sublist _, rfl, ?_, ?_, ?_⟩ <;>
    intro a ha <;> cases ha

example :
    threeDimensionalMatchingDec (unaryInstToBin (uInst (1, [(0, 1, 0)]))) = false := by
  classical
  rw [unaryInstToBin_uInst]
  simp only [threeDimensionalMatchingDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨hwf, -⟩
  have h := hwf (0, 1, 0) List.mem_cons_self
  dsimp only at h
  omega

example : MetaMathlibExt.ComplexityTheory.IsPolyTime unaryInstToBin :=
  isPolyTime_unaryInstToBin

-- Minimal concrete `RQMachine` checking `rqStep`, `rqInit`, `rqRun`, and `isPolyTime_rqRun`.
private def oneShotMachine : RQMachine 1 0 1 where
  hFit := by decide
  coeff _ _ := 0
  const _ := 1
  afterEmit := 0
  flagA := 0
  flagB := 0
  rewrite _ t := t
  rewrite_inl _ _ := rfl
  pushData d _ := [.inl d]
  readsBit _ := false
  pushCtrl _ _ _ := []
  onBit _ _ := []
  maxPush := 1
  pushData_le _ _ := by simp
  pushCtrl_le _ _ := by simp
  onBit_le _ _ := by simp

example :
    rqStep oneShotMachine ([.inr (.ctrl 0), .inl 0], [], []) = ([.inl 0], [], []) := rfl

example :
    rqRun oneShotMachine (rqInit oneShotMachine Nat.zero_lt_two (fun _ => [0]) 0)
        [false, false] = [] := by
  have hinit :
      rqInit oneShotMachine Nat.zero_lt_two (fun _ => [0]) 0 [false, false] =
        rqFlat oneShotMachine ([.inr (.ctrl 0)], [], []) := by
    simpa using rqInit_eq2 oneShotMachine (fun _ => [0]) 0 0 0 []
  exact rqRun_eq oneShotMachine _ _ ([.inr (.ctrl 0)], [], []) hinit (fun _ => rfl)
    1 [] [] [] (fun _ h => by cases h) rfl (by decide)

example :
    MetaMathlibExt.ComplexityTheory.IsPolyTime
      (rqRun oneShotMachine (rqInit oneShotMachine Nat.zero_lt_two (fun _ => [0]) 0)) :=
  isPolyTime_rqRun oneShotMachine (isPolyTime_rqInit oneShotMachine Nat.zero_lt_two _ 0)

-- `gridEmit` on a concrete nonempty grid and degenerate zero-step grids.
example :
    gridEmit (K := 0) (by omega) (fun _ => (1, 2, 1))
      (List.replicate 1 true ++ false :: (List.replicate 2 true ++ false ::
        (List.replicate 2 true ++ [false]))) =
      gridOut (K := 0) (fun _ => (1, 2, 1)) 1 2 2 :=
  gridEmit_eq (K := 0) (by omega) (fun _ => (1, 2, 1)) 1 2 2

example :
    gridEmit (K := 0) (by omega) (fun _ => (1, 2, 1))
      (List.replicate 1 true ++ false :: (List.replicate 0 true ++ false ::
        (List.replicate 2 true ++ [false]))) = [] :=
  gridEmit_eq (K := 0) (by omega) (fun _ => (1, 2, 1)) 1 0 2

example :
    gridEmit (K := 0) (by omega) (fun _ => (1, 2, 1))
      (List.replicate 1 true ++ false :: (List.replicate 2 true ++ false ::
        (List.replicate 0 true ++ [false]))) = [] :=
  gridEmit_eq (K := 0) (by omega) (fun _ => (1, 2, 1)) 1 2 0

-- `mulUnary` on `2 * 3` and degenerate zero factors `0 * 3` and `3 * 0`.
example :
    mulUnary (List.replicate 2 true ++ false :: (List.replicate 3 true ++ [false])) =
      List.replicate 6 true :=
  mulUnary_eq 2 3

example :
    mulUnary (List.replicate 0 true ++ false :: (List.replicate 3 true ++ [false])) = [] :=
  mulUnary_eq 0 3

example :
    mulUnary (List.replicate 3 true ++ false :: (List.replicate 0 true ++ [false])) = [] :=
  mulUnary_eq 3 0

end MetaMathlibExt.Complexity.NPComplete.ThreeDimensionalMatching.Internal
