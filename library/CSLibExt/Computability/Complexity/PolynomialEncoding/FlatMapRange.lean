/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.MapFirst
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# Concatenating polynomially many polynomial-time outputs

Count down in unary, prepending each output to the accumulated suffix. The state also carries
padding: for a body with length bound `p`, allocate `m * p(m)` bits at argument length `m`.
Each iteration frees enough room for one output, so the bounded iteration theorem applies.
-/

namespace Cslib.Complexity.PolynomialEncoding.FrameLoop

open MetaMathlibExt ComplexityTheory BitstringEncoding
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polySize polyLengthLe polyDecode polyEncode)
open Cslib.Complexity.PolynomialEncoding.StreamScan

private abbrev Word := List Bool

private def padded (p : Polynomial ℕ) (i x acc : Word) : Word :=
  let m := (delimit i ++ x).length
  delimit i ++ (delimit x ++ (delimit (List.replicate (m * p.eval m) false) ++ acc))

private def rest (s : Word) := afterFrame (afterFrame (afterFrame s))

private def advance (p : Polynomial ℕ) (f : Word → ℕ → Word) (s : Word) :=
  let i := (firstFrame s).tail
  let x := firstFrame (afterFrame s)
  padded p i x (f x i.length ++ rest s)

private def nextState (p : Polynomial ℕ) (f : Word → ℕ → Word) (s : Word) :=
  if (firstFrame s).isEmpty then s
  else if decide ((advance p f s).length ≤ s.length) then advance p f s else s

private theorem padded_poly (p : Polynomial ℕ) {i x acc : Word → Word}
    (hi : IsPolyTime i) (hx : IsPolyTime x) (ha : IsPolyTime acc) :
    IsPolyTime (fun s => padded p (i s) (x s) (acc s)) := by
  have h := (polyPack hi hx).comp (polySize (Polynomial.X * p))
  simp only [Function.comp_def, Polynomial.eval_mul, Polynomial.eval_X] at h
  exact polyPack hi (polyPack hx (polyPack h ha))

private theorem rest_poly : IsPolyTime rest :=
  (polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame

private theorem nextState_poly (p : Polynomial ℕ) {f : Word → ℕ → Word}
    (hf : IsPolyTime fun s => f (afterFrame s) (firstFrame s).length) :
    IsPolyTime (nextState p f) := by
  have hi := polyFirstFrame.comp polyTail
  have hx := polyAfterFrame.comp polyFirstFrame
  have hb := (polyPack hi hx).comp hf
  simp only [Function.comp_def, afterFrame_delimit, firstFrame_delimit] at hb
  have ha : IsPolyTime (advance p f) := padded_poly p hi hx (polyAppend hb rest_poly)
  have hid : IsPolyTime (fun s : Word => s) := polyDecode polyEncode
  exact polyIte (polyFirstFrame.comp polyIsEmpty) hid
    (polyIte ((polyPair hid ha).comp polyLengthLe) ha hid)

private theorem nextState_run (p : Polynomial ℕ) (f : Word → ℕ → Word)
    (hp : ∀ s, (f (afterFrame s) (firstFrame s).length).length ≤ p.eval s.length)
    (x i acc : Word) (t : ℕ) (ht : i.length ≤ t) :
    rest ((nextState p f)^[t] (padded p i x acc)) =
      (List.range i.length).flatMap (f x) ++ acc := by
  induction t generalizing i acc with
  | zero =>
    have : i = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [this, rest, padded]
  | succ t ih =>
    rw [Function.iterate_succ_apply]
    cases i with
    | nil =>
      rw [show nextState p f (padded p [] x acc) = padded p [] x acc by
        simp [nextState, padded]]
      exact ih [] acc (by simp)
    | cons b i =>
      have hb := hp (delimit i ++ x)
      simp only [afterFrame_delimit, firstFrame_delimit] at hb
      let m := (delimit i ++ x).length
      have hmul : (m + 1) * p.eval m ≤ (m + 2) * p.eval (m + 2) :=
        Nat.mul_le_mul (by omega) (TM2Composition.eval_mono p (by omega))
      rw [Nat.succ_mul] at hmul
      have ha : advance p f (padded p (b :: i) x acc) =
          padded p i x (f x i.length ++ acc) := by
        simp [advance, padded, rest]
      have hl : (padded p i x (f x i.length ++ acc)).length ≤
          (padded p (b :: i) x acc).length := by
        have he : (delimit (b :: i) ++ x).length = m + 2 := by
          simp [m, length_delimit]; omega
        change (f x i.length).length ≤ p.eval m at hb
        unfold padded
        simp only [he, show (delimit i ++ x).length = m from rfl, List.length_append,
          length_delimit, List.length_replicate, List.length_cons]
        omega
      rw [show nextState p f (padded p (b :: i) x acc) =
        padded p i x (f x i.length ++ acc) by
          simp only [nextState, ha, hl, decide_true, ite_true]
          simp [padded]]
      rw [ih i _ (by simpa using ht)]
      simp [List.range_succ, List.append_assoc]

/-- If the unary bound `n` and the bit string `f x i` (given a framed unary index followed by
`x`) are polynomial-time computable, then so is the concatenation in increasing order over
`i < n x`. The index is read as the length of the first frame's payload. -/
public theorem polyFlatMapRange {n : List Bool → ℕ} {f : List Bool → ℕ → List Bool}
    (hn : IsPolyTime fun x => List.replicate (n x) false)
    (hf : IsPolyTime fun s => f (afterFrame s) (firstFrame s).length) :
    IsPolyTime (fun x => (List.range (n x)).flatMap (f x)) := by
  obtain ⟨p, hp⟩ := hf.length_bound
  have hs := (nextState_poly p hf).iterate 0 (fun s => by
    simp only [length_bitEncode_bits, nextState]
    split
    · omega
    · split
      · rename_i h
        simp only [decide_eq_true_eq] at h
        omega
      · omega)
  have hid : IsPolyTime (fun s : Word => s) := polyDecode polyEncode
  have h := (padded_poly p hn hid (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst
    [])).comp (hs.comp rest_poly)
  convert h using 2 with x
  simp only [Function.comp_apply]
  rw [nextState_run p f hp _ _ _ _ (by
    simp only [length_bitEncode_bits, padded, List.length_append, length_delimit]; omega)]
  simp

end Cslib.Complexity.PolynomialEncoding.FrameLoop
