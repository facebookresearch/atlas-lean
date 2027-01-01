/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.Range
import CSLibExt.Computability.Complexity.PairEncodingConverter
import MathlibExt.Computability.TuringMachine.Composition

/-!
# Framing the padded input for Tatamibari

One scan converts both unary dimensions to frames, then emits one frame per bit
of the matrix. The frame lengths give the loop bounds and the remaining frames
are directly accessible to the gate selector.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.Tatamibari

open ComplexityTheory BitstringEncoding Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan

/-- The states `some true` and `some false` read the first and second headers respectively.
The remaining state reads matrix bits. -/
def matrixStep : Option Bool → Bool → Option Bool × List Bool
  | some a, true => (some a, [true, false])
  | some true, false => (some false, [false])
  | some false, false => (none, [false])
  | none, b => (none, delimit [b])

/-- Frame the two unary dimensions, then each matrix bit individually. -/
def frameMatrix := scan matrixStep (fun _ => []) (some true)

/-- Two terminated unary fields turn into two frames of the same lengths, and
the payload becomes its canonical list encoding. -/
theorem frameMatrix_eq (n m : ℕ) (bs : List Bool) :
    frameMatrix (List.replicate n true ++ false :: (List.replicate m true ++ false :: bs)) =
      delimit (List.replicate n false) ++ (delimit (List.replicate m false) ++ bitEncode bs) := by
  have body : scan matrixStep (fun _ => []) none bs = bitEncode bs := by
    rw [Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap]
    induction bs with
    | nil => rfl
    | cons b bs ih => simp only [scan, matrixStep, ih, List.flatMap_cons]; rfl
  have column : scan matrixStep (fun _ => []) (some false)
      (List.replicate m true ++ false :: bs) =
      delimit (List.replicate m false) ++ bitEncode bs := by
    induction m with
    | zero => exact congrArg (false :: ·) body
    | succ m ih =>
      rw [List.replicate_succ, List.cons_append, scan, List.replicate_succ]
      exact congrArg (true :: false :: ·) ih
  unfold frameMatrix
  induction n with
  | zero => exact congrArg (false :: ·) column
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, scan, List.replicate_succ]
    exact congrArg (true :: false :: ·) ih

/-- Dimension and payload framing is polynomial-time by `StreamScan.polyScan`. -/
theorem frameMatrix_poly : IsPolyTime frameMatrix := polyScan _ _ _

/-- Read bit k from the sequence of payload frames after both dimension frames. -/
def matrixBit (s : List Bool) (k : ℕ) : Bool :=
  (frameAt (bitEncode k) (afterFrame (afterFrame (frameMatrix s)))).headD false

/-- At every in-range payload index the bit reader recovers the original bit
after the two terminated headers by `FrameLoop.frameAt_decode`. -/
theorem matrixBit_eq (n m : ℕ) (bs : List Bool) (k : ℕ) (hk : k < bs.length) :
    matrixBit (List.replicate n true ++ false :: (List.replicate m true ++ false :: bs)) k =
      bs[k] := by
  rw [matrixBit, frameMatrix_eq, afterFrame_delimit, afterFrame_delimit,
    BinaryNatEncoding.bitEncode_nat]
  have h := frameAt_decode (bitDecode_bitEncode bs) (j := Computability.encodeNat k)
    (by rwa [Computability.decode_encodeNat])
  simp only [Computability.decode_encodeNat] at h
  generalize frameAt _ _ = x at h ⊢
  match x with
  | [] => contradiction
  | [b] => exact Option.some.inj h
  | _ :: _ :: _ => contradiction

/-- Reading a matrix bit at a polynomial-time unary index is polynomial-time
on any polynomial-time input, using `FrameLoop.polyFrameAt`. -/
theorem matrixBit_poly {s : List Bool → List Bool} (hs : IsPolyTime s) {k : List Bool → ℕ}
    (hk : PolyCount k) : IsPolyTime (fun w => matrixBit (s w) (k w)) :=
  polyHead (polyFrameAt hk.binary
    (((hs.comp frameMatrix_poly).comp polyAfterFrame).comp polyAfterFrame))

end MetaMathlibExt.Complexity.NPComplete.Tatamibari
