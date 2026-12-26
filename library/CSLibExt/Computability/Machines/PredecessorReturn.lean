/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Basic
import Mathlib.Tactic

/-! # Right-end binary subtraction with return -/

@[expose] public section
namespace PredecessorReturn

/-- **Zipper phases for borrow, leading-zero cleanup and head return.**
The initial left list starts at the rightmost physical bit and proceeds toward the high
end. The second list is the rewritten part to the right in physical order. In the stopped
phase the head is at the rightmost bit, and that bit is first in the returned list.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
Chapter 4, Exercise 4.7, p. 154,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. These phases
implement the exercise's specified head contract. -/
inductive State where
  | borrow (left right : List Bool) | trim (high right : List Bool)
  | back (left right : List Bool) | stopped (little : List Bool) | underflow
  deriving Repr, DecidableEq

/-- **Execute a local borrow or return action.**
While borrowing, replace each zero by one and move left. At the first one, clear it; the
cleanup phase tests the high boundary. If the cleared bit was leading and another bit
exists, erase it instead of retaining a leading zero. The special input one retains a zero.
Return over the rewritten suffix until the head is on the rightmost bit. The empty borrow
case records underflow, outside the positive-input contract.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
Chapter 4, Exercise 4.7, p. 154,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The cleanup and
detailed phase transitions are supplied here. -/
def tick : State → State
  | .borrow [] _ => .underflow
  | .borrow (false::hs) r => .borrow hs (true::r)
  | .borrow (true::hs) r => .trim hs r
  | .trim [] (a::r) => .back [] (a::r)
  | .trim hs r => .back (false::hs) r
  | .back l (a::r) => .back (a::l) r
  | .back l [] => .stopped l
  | .stopped l => .stopped l
  | .underflow => .underflow

private def run : Nat → State → State
  | 0,s => s | n+1,s => run n (tick s)
private def val : List Bool → Nat
  | [] => 0 | b::w => b.toNat + 2*val w
private theorem back (r l : List Bool) :
    run (r.length+1) (.back l r) = .stopped (r.reverse++l) := by
  induction r generalizing l with
  | nil => rfl
  | cons b r ih => simpa [run,tick,List.append_assoc] using ih (b::l)
private theorem scan (k m : Nat) (hs r : List Bool) :
    run (m+k) (.borrow (List.replicate k false ++ true::hs) r) =
      run m (.borrow (true::hs) (List.replicate k true ++ r)) := by
  induction k generalizing r with
  | zero => simp
  | succ k ih => rw [Nat.add_succ,List.replicate_succ,List.cons_append,run,tick,ih]
                 congr 2; simp [List.replicate_succ' (a := true),List.append_assoc]
private theorem digits (k : Nat) (hs : List Bool) :
    val (List.replicate k true ++ false::hs)+1 = val (List.replicate k false ++ true::hs) := by
  induction k with
  | zero => simp [val,Nat.add_comm]
  | succ k ih =>
    simp only [List.replicate_succ,List.cons_append,val,Bool.toNat_true,Bool.toNat_false] at *
    omega

/-- **Borrow through any number of trailing zeros and return to the low end.**
Suppose the least significant one is preceded, in little-endian order, by $k$ zeros and
followed by high part $h$. In $2k+3$ phase actions the machine returns $k$ low ones with
the borrowed bit cleared. If $h$ is empty and $k>0$, it omits that cleared bit. The returned
value plus one is the input value. This covers all positive canonical binary numerals and
also permits redundant zeros in $h$.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
Chapter 4, Exercise 4.7, p. 154,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The right-end
postcondition is requested by the exercise. The explicit output and local action clock are
proved here. -/
theorem predecessor (k : Nat) (h : List Bool) :
    let input := List.replicate k false ++ true::h
    let output := List.replicate k true ++ (if h.isEmpty && k != 0 then [] else false::h)
    (List.range (2*k+3)).foldl (fun s _ => tick s) (.borrow input []) = .stopped output ∧
      output.foldr (fun b n => b.toNat+2*n) 0 + 1 = input.foldr (fun b n => b.toNat+2*n) 0 := by
  intro input output
  have clock (ns : List Nat) (s) : ns.foldl (fun x _ => tick x) s = run ns.length s := by
    induction ns generalizing s with | nil => rfl | cons a ns ih => exact ih _
  have value (w : List Bool) : w.foldr (fun b n => b.toNat+2*n) 0 = val w := by
    induction w with | nil => rfl | cons a w ih => simp [val,ih]
  have trimval (u : List Bool) : val (u++[false]) = val u := by
    induction u with | nil => rfl | cons b u ih => simp [val,ih]
  constructor
  · rw [clock,List.length_range,show 2*k+3 = (k+3)+k by omega]; dsimp only [input]
    rw [scan,List.append_nil]
    let hi := if h.isEmpty && k != 0 then [] else false::h
    have t : tick (.trim h (List.replicate k true)) = .back hi (List.replicate k true) := by
      cases h <;> cases k <;> rfl
    change run (k+1) (tick (.trim h (List.replicate k true))) = .stopped output
    rw [t]; simpa [output,hi] using back (List.replicate k true) hi
  · rw [value,value]; have eq := digits k h
    cases h <;> cases k <;> simpa [input,output,trimval] using eq

end PredecessorReturn
