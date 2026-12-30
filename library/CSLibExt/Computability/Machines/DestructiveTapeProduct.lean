/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Basic
import Mathlib.Tactic

/-! # Multiplication of little-endian bit lists by repeated decrement and addition -/

@[expose] public section
namespace TapeProduct

private def val : List Bool → Nat
  | [] => 0 | b::w => b.toNat+2*val w
private def strip : List Bool → List Bool
  | [] => []
  | b::w => let u := strip w; if !b && u.isEmpty then [] else b::u
private theorem strip_val (w : List Bool) : val (strip w) = val w := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> cases e : strip w <;> simp_all [strip,val]; omega
private theorem zero_strip (w : List Bool) : strip w = [] ↔ val w = 0 := by
  induction w with
  | nil => simp [strip,val]
  | cons b w ih => cases b <;> cases e : strip w <;> simp_all [strip,val]

private def inc : List Bool → List Bool
  | [] => [true] | false::w => true::w | true::w => false::inc w
private def plus : List Bool → List Bool → List Bool
  | [],y => y | false::x,[] => false::x | true::x,[] => true::x
  | b::x,c::y => (xor b c)::(if b && c then inc (plus x y) else plus x y)
private def dec : List Bool → List Bool
  | [] => [] | true::w => false::w | false::w => true::dec w
private theorem inc_ok (w : List Bool) : val (inc w) = val w+1 := by
  induction w with | nil => rfl | cons b w ih => cases b <;> simp [inc,val,ih] <;> omega
private theorem plus_ok (x y : List Bool) : val (plus x y) = val x+val y := by
  induction x generalizing y with
  | nil => simp [plus,val]
  | cons b x ih => cases y with
    | nil => cases b <;> simp [plus,val]
    | cons c y => cases b <;> cases c <;> simp [val,plus,ih,inc_ok] <;> omega
private theorem dec_ok (x : List Bool) (h : 0 < val x) : val (dec x)+1 = val x := by
  induction x with
  | nil => simp [val] at h
  | cons b x ih => cases b <;> simp [val,dec] at * <;> omega

/-- **Repeated decrement and addition on bit lists, with bounded fuel.**
Bit lists are little-endian: the first entry is the least significant bit. Given fuel `n` and
bit lists `x`, `y`, `z`: if `y` has value zero, the result is `some` of two empty lists and
`z` with its trailing `false` entries removed, or `[false]` if `z` has value zero. Otherwise,
with fuel zero the result is `none`, and with fuel `m + 1` the result is that for fuel `m` on
`x`, `y` decremented by one, and the binary sum of `x` and `z`.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
Chapter 4, Exercise 4.8, pp. 154–155, with Exercises 4.5 and 4.7, p. 154,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. Exercise 4.8 asks for
a three-tape Turing machine that multiplies by repeated decrement and addition (hint: Exercises
4.5 and 4.7); this definition is that algorithm on little-endian bit lists, not a Turing
machine. -/
@[no_expose] def run : Nat → List Bool → List Bool → List Bool →
    Option (List Bool × List Bool × List Bool)
  | n,x,y,z => if (strip y).isEmpty then
      some ([],[],if (strip z).isEmpty then [false] else strip z)
    else match n with
      | 0 => none | m+1 => run m x (dec y) (plus x z)

private theorem spec (n : Nat) (x y z : List Bool) :
    (run n x y z).isSome = decide (val y ≤ n) ∧
    ∀ a b c, run n x y z = some (a,b,c) → a=[] ∧ b=[] ∧ val c = val x*val y+val z ∧
      (val c=0 → c=[false]) := by
  induction n generalizing y z with
  | zero =>
    by_cases h : val y = 0
    · have e := (zero_strip y).2 h
      simp [run,e,h]; split_ifs <;> simp_all [val,strip_val,zero_strip]
    · have e := mt (zero_strip y).1 h; simp [run,List.isEmpty_iff, e,h]
  | succ n ih =>
    by_cases h : val y = 0
    · have e := (zero_strip y).2 h
      simp [run,e,h]; split_ifs <;> simp_all [val,strip_val,zero_strip]
    · have e := mt (zero_strip y).1 h; have step := dec_ok y (Nat.pos_of_ne_zero h)
      have recIH := ih (dec y) (plus x z)
      have same : val (dec y) ≤ n ↔ val y ≤ n+1 := by omega
      have value : val x*val (dec y)+val (plus x z) = val x*val y+val z := by
        rw [plus_ok,←step]; ring
      simpa [run,e,List.isEmpty_iff,same,value] using recIH

/-- **Fuel and value of repeated decrement and addition.**
For all little-endian bit lists `x` and `y`, a fuel `n` and an empty third list, `run`
succeeds exactly when the value of `y` is at most `n`. On success with third output `c`, the
value of `c` is the product of the values of `x` and `y`, and if that value is zero then
`c = [false]`.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
Chapter 4, Exercise 4.8, pp. 154–155, with Exercises 4.5 and 4.7, p. 154,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. Exercise 4.8 asks for
a three-tape Turing machine that multiplies by repeated decrement and addition (hint: Exercises
4.5 and 4.7); this declaration states the correctness of that algorithm on little-endian bit
lists, not a Turing machine. -/
theorem product (n : Nat) (x y : List Bool) :
    let value := fun w : List Bool => w.foldr (fun b k => b.toNat+2*k) 0
    ((run n x y []).isSome = true ↔ value y ≤ n) ∧
    ∀ a b c, run n x y [] = some (a,b,c) → value c=value x*value y ∧
      (value c=0 → c=[false]) := by
  intro value
  have e (w : List Bool) : value w = val w := by
    induction w with | nil => rfl | cons b w ih => change b.toNat+2*value w = _; rw [ih]; rfl
  obtain ⟨budget,ok⟩ := spec n x y []
  refine ⟨by rw [budget,e,decide_eq_true_eq],?_⟩
  intro a b c h
  have := ok a b c h
  simp only [e]; simpa [val] using this.2.2

end TapeProduct
