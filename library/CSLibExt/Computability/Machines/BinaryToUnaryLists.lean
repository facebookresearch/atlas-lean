/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Basic
import Mathlib.Tactic

/-! # Binary-to-unary expansion on lists with a doubling block

A list model of binary-to-unary conversion: bits are read least significant first, a block
of units whose length is the current place value is doubled at each bit, and for a set bit a
copy of the block is prepended to the output. No Turing machine is constructed.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
Chapter 5, Exercise 5.5, p. 190,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The exercise asks for
a three-tape Turing machine and hints at keeping a block of ones whose length is a power of two
on the second tape; these declarations model the tapes as lists and each block copy as one
operation, and construct no machine. -/

@[expose] public section
namespace BinaryToUnaryLists

/-- **Prepend as many units as a source list has.**
`copy u v` is `v` with `u.length` units prepended (defined by recursion on `u`).

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
Chapter 5, Exercise 5.5, p. 190,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The exercise asks for
a three-tape Turing machine and hints at keeping a block of ones whose length is a power of two
on the second tape; these declarations model the tapes as lists and each block copy as one
operation, and construct no machine. -/
def copy : List Unit → List Unit → List Unit
  | [],dst => dst
  | _::w,dst => copy w (()::dst)

private theorem copied (u v : List Unit) : copy u v = List.replicate u.length () ++ v := by
  induction u generalizing v with
  | nil => rfl
  | cons a u ih => simp [copy,ih,List.replicate_succ',List.append_assoc]

/-- **Binary-to-unary conversion on lists, with a count of prepended units.**
`convert bs work out` reads the bit list `bs`, whose head is the least significant bit. On the
empty list it returns `(work, out, 0)`. On `b :: bs` it continues on `bs` with `work` replaced
by `copy work work` (its length doubled) and `out` replaced by `copy work out` if `b` is true
and unchanged otherwise, and adds `(1 + b.toNat) * work.length`, the number of units prepended
at this step, to the count returned for `bs`. It returns the final `work` list, the final `out`
list and the total count.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
Chapter 5, Exercise 5.5, p. 190,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The exercise asks for
a three-tape Turing machine and hints at keeping a block of ones whose length is a power of two
on the second tape; these declarations model the tapes as lists and each block copy as one
operation, and construct no machine. -/
def convert : List Bool → List Unit → List Unit → List Unit × List Unit × Nat
  | [],work,out => (work,out,0)
  | b::bs,work,out =>
    let z := convert bs (copy work work) (if b then copy work out else out)
    (z.1,z.2.1,(1+b.toNat)*work.length+z.2.2)

private def val : List Bool → Nat
  | [] => 0
  | b::bs => b.toNat + 2*val bs

private theorem invariant (bs : List Bool) (work out : List Unit) :
    let z := convert bs work out
    z.1.length = work.length*2^bs.length ∧ z.2.1.length = out.length+work.length*val bs ∧
    z.2.2 + work.length + out.length = z.1.length+z.2.1.length := by
  induction bs generalizing work out with
  | nil => simp [convert,val]
  | cons b bs ih =>
    cases b with
    | false =>
      have z := ih (copy work work) out
      simp only [convert,val,copied,pow_succ,List.length_append,List.length_replicate,
        List.length_cons,Bool.toNat_false,Bool.false_eq_true,ite_false] at z ⊢
      obtain ⟨h,j,c⟩ := z; refine ⟨?_,?_,?_⟩ <;> nlinarith
    | true =>
      have z := ih (copy work work) (copy work out)
      simp only [convert,val,copied,pow_succ,List.length_append,List.length_replicate,
        List.length_cons,Bool.toNat_true,ite_true] at z ⊢
      obtain ⟨h,j,c⟩ := z; refine ⟨?_,?_,?_⟩ <;> nlinarith

/-- **The list conversion outputs the value in unary, with an exact count.**
For every bit list `bs` of length $k$, read with its head as the least significant bit, let
$m$ be its value. Then `convert bs [()] []` equals
`(List.replicate (2 ^ k) (), List.replicate m (), 2 ^ k - 1 + m)`: the work list has $2^k$
units, the output list has $m$ units, and the count of prepended units is $2^k-1+m$.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
Chapter 5, Exercise 5.5, p. 190,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The exercise asks for
a three-tape Turing machine and hints at keeping a block of ones whose length is a power of two
on the second tape; these declarations model the tapes as lists and each block copy as one
operation, and construct no machine. -/
theorem result (bs : List Bool) :
    let m := bs.foldr (fun b n => b.toNat+2*n) 0
    convert bs [()] [] = (List.replicate (2^bs.length) (),List.replicate m (),2^bs.length-1+m) := by
  intro m; have v (w : List Bool) : w.foldr (fun b n => b.toNat+2*n) 0 = val w := by
    induction w with | nil => rfl | cons b bs ih => simp [val,ih]
  obtain ⟨x,h,c⟩ := invariant bs [()] []
  simp only [List.length_cons,List.length_nil,one_mul,zero_add] at x h c
  have unary (l : List Unit) : l = List.replicate l.length () := by
    induction l with | nil => rfl | cons a l ih => exact congrArg (()::·) ih
  generalize e : convert bs [()] [] = z at x h c ⊢
  obtain ⟨w,o,k⟩ := z; dsimp only at x h c; dsimp only [m]; rw [v]
  have hp : 0 < 2^bs.length := by positivity
  have charge : k = 2^bs.length-1+val bs := by omega
  exact Prod.ext (by simpa [x] using unary w) (Prod.ext (by simpa [h] using unary o) charge)

end BinaryToUnaryLists
