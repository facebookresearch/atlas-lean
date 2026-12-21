/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# Tabulating polynomial-time bit string functions

A decreasing unary counter and a fixed context share a frame. Each pass prepends one
result to the output suffix, so no pass uses a previous result as input to the function.
-/

@[expose] public section

namespace Cslib.Complexity.PolynomialEncoding.FrameLoop

open MetaMathlibExt ComplexityTheory BitstringEncoding
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polySize)

private def tabStep (f : List Bool → List Bool) (s : List Bool) : List Bool :=
  let a := firstFrame s
  let b := delimit (firstFrame a).tail ++ afterFrame a
  if (firstFrame a).isEmpty then s else delimit b ++ (f b ++ afterFrame s)

private theorem tabStep_bound {f : List Bool → List Bool} {q : Polynomial ℕ}
    (hq : ∀ a, (f a).length ≤ q.eval a.length) (s : List Bool) (i : ℕ) :
    (firstFrame ((tabStep f)^[i] s)).length ≤ s.length ∧
    ((tabStep f)^[i] s).length ≤ s.length + i * q.eval s.length := by
  induction i with
  | zero => simp; have := length_frames s; omega
  | succ i ih =>
    rw [Function.iterate_succ_apply', Nat.succ_mul]
    generalize (tabStep f)^[i] s = t at *
    have h := length_frames t
    have ha := length_frames (firstFrame t)
    simp only [tabStep]
    split
    · exact ⟨ih.1, by omega⟩
    · rename_i hn
      have hn' : 0 < (firstFrame (firstFrame t)).length :=
        List.length_pos_iff.mpr (by simpa using hn)
      let b := delimit (firstFrame (firstFrame t)).tail ++ afterFrame (firstFrame t)
      have hb : b.length < (firstFrame t).length := by
        simp only [b, List.length_append, length_delimit, List.length_tail]
        omega
      have hf := (hq b).trans (TM2Composition.eval_mono q (hb.le.trans ih.1))
      change (firstFrame (delimit b ++ _)).length ≤ _ ∧ (delimit b ++ (f b ++ _)).length ≤ _
      simp only [firstFrame_delimit, List.length_append, length_delimit] at hb ⊢
      omega

private theorem tabStep_run (f : List Bool → List Bool) (c : List Bool) (n k : ℕ)
    (hk : n ≤ k) (out : List Bool) :
    afterFrame ((tabStep f)^[k] (delimit (delimit (List.replicate n false) ++ c) ++ out)) =
      (List.range n).flatMap (fun i => f (delimit (List.replicate i false) ++ c)) ++ out := by
  induction n generalizing k out with
  | zero =>
    rw [Function.iterate_fixed (f := tabStep f) (by simp [tabStep])]
    simp
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [Function.iterate_succ_apply]
      simp only [tabStep, firstFrame_delimit, afterFrame_delimit, List.replicate_succ,
        List.tail_cons, List.isEmpty_cons, Bool.false_eq_true, ite_false]
      rw [ih k (by omega), List.range_succ]
      simp

/-- Given polynomial-time bit string maps `n` and `c` and a polynomial-time computation of
`f i a` on a framed bit string `i` followed by `a`, concatenating the values of `f` at the
unary indices `0, …, |n(x)| - 1` (in zeros), with common context `c(x)`, takes polynomial time. -/
theorem polyTabulate {n c : List Bool → List Bool} (hn : IsPolyTime n) (hc : IsPolyTime c)
    {f : List Bool → List Bool → List Bool}
    (hf : IsPolyTime fun s => f (firstFrame s) (afterFrame s)) :
    IsPolyTime fun x => (List.range (n x).length).flatMap fun i =>
      f (List.replicate i false) (c x) := by
  let g (s : List Bool) := f (firstFrame s) (afterFrame s)
  have ht : IsPolyTime (tabStep g) := by
    have ha := polyFirstFrame.comp polyFirstFrame
    have hb := polyPack (ha.comp polyTail) (polyFirstFrame.comp polyAfterFrame)
    exact polyIte (ha.comp polyIsEmpty) ⟨Turing.idComputableInPolyTime _⟩
      (polyPack hb (polyAppend (hb.comp hf) polyAfterFrame))
  obtain ⟨q, hq⟩ := hf.length_bound
  have hit := ht.iterate_of_length_bound (Polynomial.C 3 *
      (Polynomial.X + (Polynomial.X + 1) * q)) (by
    intro s i hi
    rw [length_bitEncode_bits, length_bitEncode_bits]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_one]
    have h := (tabStep_bound (f := g) hq s i).2
    rw [length_bitEncode_bits] at hi
    have := Nat.mul_le_mul hi (TM2Composition.eval_mono q (show s.length ≤ 3 * s.length by omega))
    omega)
  have hinit := polyPack (polyPack (hn.comp (polySize Polynomial.X)) hc) (polyConst [])
  convert (hinit.comp hit).comp polyAfterFrame using 2 with x
  simp only [Function.comp_apply, Polynomial.eval_X]
  rw [tabStep_run g _ _ _ (by
    simp only [length_bitEncode_bits, List.length_append, length_delimit, List.length_replicate]
    omega)]
  simp [g]

end Cslib.Complexity.PolynomialEncoding.FrameLoop
