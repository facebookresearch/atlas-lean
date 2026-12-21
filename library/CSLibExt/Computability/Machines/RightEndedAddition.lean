/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Basic
public import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic

/-!
# A list-level ripple-carry adder with a return phase

A. Maheshwari and M. Smid, *Introduction to Theory of Computation*, Exercise 4.5, asks for a
two-tape Turing machine that adds two binary numbers. This file does not build a Turing machine
and relates its definitions to no machine model: it models the column-by-column computation on
lists of bits.
-/

@[expose] public section

namespace RightEndedAdder

private def digit (a b c : Bool) := xor (xor a b) c
private def carry (a b c : Bool) := (a && b) || (a && c) || (b && c)

/-- **States of the list-level adder.**
`add c x keep y out` holds a carry bit `c`, the unread parts `x` and `y` of the two operands
(low bits first), the already-read part `keep` of the first operand (high bits first) and the
sum bits written so far `out` (high bits first). `back keep out passed` is the return phase,
which moves the sum bits one at a time from `out` to `passed`. `stop keep result` is a final
state holding the first operand and the result.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
Exercise 4.5, p. 154, <https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>.
The exercise asks for a two-tape Turing machine; this list-level type is defined here and is
not a machine model. -/
inductive State where
  | add (c : Bool) (x keep y out : List Bool)
  | back (keep out passed : List Bool)
  | stop (keep result : List Bool)
  deriving DecidableEq, Repr

/-- **One step of the list-level adder.**
From `add c x k y o` with an unread bit in at least one operand, read the next bit of each
operand that has one (an exhausted operand contributes `false`), move a bit read from the first
operand onto `k`, push the full-adder sum digit onto `o` and replace `c` by the full-adder
carry. From `add c [] k [] o`, go to `back k o'`, where `o'` is `o` with `true` put in front
if `c` is set and `o` otherwise. From `back k (a :: o) p`, go to `back k o (a :: p)`; from
`back k [] p`, go to `stop k p`. A `stop` state is fixed.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
Exercise 4.5, p. 154, <https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>.
This step function is defined here. -/
@[no_expose] def tick : State → State
  | .add c (a::x) k (b::y) o => .add (carry a b c) x (a::k) y (digit a b c :: o)
  | .add c (a::x) k [] o => .add (carry a false c) x (a::k) [] (digit a false c :: o)
  | .add c [] k (b::y) o => .add (carry false b c) [] k y (digit false b c :: o)
  | .add c [] k [] o => .back k (if c then true :: o else o) []
  | .back k (a::o) p => .back k o (a::p)
  | .back k [] p => .stop k p
  | t@(.stop _ _) => t

/-- **Run the list-level adder for a given number of steps.**
With zero steps, return the current state unchanged; otherwise apply `tick` once and continue
with one step fewer.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
Exercise 4.5, p. 154, <https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>.
This uses the standard iteration of `tick`. -/
abbrev run (n : Nat) (s : State) := tick^[n] s

private def bits : List Bool → List Bool → Bool → List Bool
  | [],[],c => if c then [true] else []
  | a::x,[],c => digit a false c :: bits x [] (carry a false c)
  | [],b::y,c => digit false b c :: bits [] y (carry false b c)
  | a::x,b::y,c => digit a b c :: bits x y (carry a b c)
termination_by x y _ => x.length+y.length

private def val : List Bool → Nat
  | [] => 0
  | b::w => b.toNat + 2*val w

private theorem full (a b c : Bool) : (digit a b c).toNat + 2*(carry a b c).toNat =
    a.toNat + b.toNat + c.toNat := by cases a <;> cases b <;> cases c <;> rfl

private theorem value : ∀ (x y : List Bool) (c : Bool), val (bits x y c) = val x + val y + c.toNat
  | [],[],c => by cases c <;> simp [bits,val]
  | a::x,[],c => by
    rw [bits]; simp only [val,value x []]
    have h := full a false c; change _ = a.toNat+0+c.toNat at h; omega
  | [],b::y,c => by
    rw [bits]; simp only [val,value [] y]
    have h := full false b c; change _ = 0+b.toNat+c.toNat at h; omega
  | a::x,b::y,c => by rw [bits,val,value x y]; simp only [val]; linarith [full a b c]
termination_by x y _ => x.length+y.length

private theorem back (k o p : List Bool) : run (o.length+1) (.back k o p) =
    .stop k (o.reverse ++ p) := by
  induction o generalizing p with
  | nil => rfl
  | cons a o ih =>
    simpa [run, Function.iterate_succ_apply, tick, List.reverse_cons, List.append_assoc]
      using ih (a::p)

private theorem sweep (x y : List Bool) (c : Bool) (k o : List Bool) :
    ∃ t ≤ x.length+y.length+1, ∀ n, run (t+n) (.add c x k y o) =
      run n (.back (x.reverse ++ k) ((bits x y c).reverse ++ o) []) := by
  cases x with
  | nil => cases y with
    | nil =>
      refine ⟨1, by simp, ?_⟩; intro n
      cases c <;> simp [bits, Nat.add_comm 1 n, run, Function.iterate_succ_apply, tick]
    | cons b y =>
      obtain ⟨t,h,ih⟩ := sweep [] y (carry false b c) k (digit false b c :: o)
      refine ⟨t+1,by simpa using h,fun n => ?_⟩
      rw [show t+1+n = (t+n)+1 by omega, run, Function.iterate_succ_apply, tick, ← run, ih]
      simp [bits,List.append_assoc]
  | cons a x => cases y with
    | nil =>
      obtain ⟨t,h,ih⟩ := sweep x [] (carry a false c) (a::k) (digit a false c :: o)
      refine ⟨t+1,by simpa using h,fun n => ?_⟩
      rw [show t+1+n = (t+n)+1 by omega, run, Function.iterate_succ_apply, tick, ← run, ih]
      simp [bits,List.append_assoc]
    | cons b y =>
      obtain ⟨t,h,ih⟩ := sweep x y (carry a b c) (a::k) (digit a b c :: o)
      refine ⟨t+1,by simp_all; omega,fun n => ?_⟩
      rw [show t+1+n = (t+n)+1 by omega, run, Function.iterate_succ_apply, tick, ← run, ih]
      simp [bits,List.append_assoc]
termination_by x.length+y.length

/-- **Correctness of the list-level adder.**
For any lists of bits `x` and `y`, low bits first (empty lists and leading zeros allowed), there
are a list `out` and a number of steps `t ≤ |x| + |y| + |out| + 2` such that `t` steps of `run`
from `add false x [] y []` give `stop x.reverse out`, and the value of `out` is the sum of the
values of `x` and `y`. The value of a list `b₀, b₁, …` is $\sum_i b_i 2^i$.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
Exercise 4.5, p. 154, <https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>.
The exercise asks for a two-tape Turing machine; this list-level statement, which models no
tapes or heads, and its proof are given here. -/
theorem result (x y : List Bool) : ∃ (out : List Bool) (t : Nat),
    t ≤ x.length+y.length+out.length+2 ∧ run t (.add false x [] y []) = .stop x.reverse out ∧
    out.foldr (fun b z => b.toNat+2*z) 0 =
      x.foldr (fun b z => b.toNat+2*z) 0 + y.foldr (fun b z => b.toNat+2*z) 0 := by
  let out := bits x y false
  obtain ⟨t,h,ih⟩ := sweep x y false [] []
  refine ⟨out,t+(out.length+1),by omega,?_,?_⟩
  · rw [ih]; simp only [List.append_nil]; simpa [out] using back x.reverse out.reverse []
  · have fold_eq (l : List Bool) : l.foldr (fun b z => b.toNat+2*z) 0 = val l := by
      induction l with
      | nil => rfl
      | cons b l ih => simp [val,ih]
    simp [fold_eq,out,value]

end RightEndedAdder
