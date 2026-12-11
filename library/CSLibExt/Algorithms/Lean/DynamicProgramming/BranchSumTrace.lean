/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Basic
import Mathlib.Tactic

/-! # Skip-or-add computations with multiplicity -/

@[expose] public section

namespace BranchSum

/-- **Output leaves of the nondeterministic accumulator.**
Start from a natural running sum $s$. For each weight, branch first to skipping it and then
to adding it. The returned list records paths rather than distinct reachable sums.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§6.4, Algorithm SOS, pp. 211–212,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The source gives the
two branches; their outputs are retained in order here. -/
def leaves : List Nat → Nat → List Nat
  | [], s => [s]
  | a::as, s => leaves as s ++ leaves as (s+a)

/-- **All decision transcripts of a fixed length.**
Enumerate binary masks in skip-first order. The unique length-zero transcript is empty.
Repeated input weights do not identify two different masks.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§6.4, Algorithm SOS, pp. 211–212,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The masks record the
binary choices in the source's nondeterministic program. -/
def masks : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (masks n).map (false :: ·) ++ (masks n).map (true :: ·)

/-- **Replay a valid path and reject malformed transcripts.**
The Boolean row must have exactly one choice per weight. A successful replay returns its
final sum; a missing or extra bit returns no result.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§6.4, Algorithm SOS, pp. 211–212,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. Replay provides
explicit path semantics for the source program. -/
def replay : List Nat → Nat → List Bool → Option Nat
  | [], s, [] => some s
  | a::as, s, b::bs => replay as (if b then s+a else s) bs
  | _, _, _ => none

private theorem enumeration (xs : List Nat) (s : Nat) :
    (masks xs.length).map (replay xs s) = (leaves xs s).map some := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.length_cons,masks,List.map_append,List.map_map,leaves]
    change (masks xs.length).map (replay xs s) ++ (masks xs.length).map (replay xs (s+a)) = _
    rw [ih,ih]

/-- **Count accepting branches at a residual target.**
For target $t$, skipping the next weight leaves $t$ unchanged. Taking weight $a$ leaves
$t-a$ only if $a\le t$. If $a=0$ the two branches are still counted separately.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§6.4, Algorithm SOS, pp. 211–212,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The exact
multiplicity recurrence is derived here from the program's branch semantics. -/
def ways : List Nat → Nat → Nat
  | [], t => if t = 0 then 1 else 0
  | a::as, t => ways as t + (if a ≤ t then ways as (t-a) else 0)

private theorem count_leaves (xs : List Nat) (s t : Nat) : (leaves xs s).count t =
    if s ≤ t then ways xs (t-s) else 0 := by
  induction xs generalizing s t with
  | nil => simp [leaves,ways]; split_ifs <;> grind
  | cons a xs ih =>
    rw [leaves,List.count_append,ih,ih]
    by_cases h : s ≤ t
    · by_cases ha : s+a ≤ t
      · simp [h,ha,ways,show a ≤ t-s by omega,Nat.sub_sub]
      · simp [h,ha,ways,show ¬ a ≤ t-s by omega]
    · simp [h,show ¬s+a ≤ t by omega]

private theorem map_count {A B : Type*} [BEq B] (f : A → B) (b : B) (l : List A) :
    ((l.map f).filter (· == b)).length = (l.filter fun a => f a == b).length := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases h : f a == b <;> simp [h,ih]

/-- **Multiplicity counts exactly the accepting runs.**
With initial sum zero and target $t$, the residual recurrence counts the occurrences of $t$
among the leaves, equivalently the masks whose replay terminates at $t$. There are $2^n$
leaves for $n$ items regardless of repetitions, and the empty instance has one empty run.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§6.4, Algorithm SOS, pp. 211–212,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The source proves
existential acceptance; the equalities of counts are proved here. -/
theorem multiplicity (xs : List Nat) (t : Nat) : ways xs t = (leaves xs 0).count t ∧
    ways xs t = ((masks xs.length).filter fun m => replay xs 0 m == some t).length ∧
    (leaves xs 0).length = 2^xs.length := by
  have c := count_leaves xs 0 t
  simp only [Nat.zero_le,↓reduceIte,Nat.sub_zero] at c
  have lengths (ys : List Nat) (s : Nat) : (leaves ys s).length = 2^ys.length := by
    induction ys generalizing s with
    | nil => rfl
    | cons a ys ih => simp [leaves,ih,Nat.pow_succ]; omega
  refine ⟨c.symm,?_,lengths xs 0⟩
  have e := congrArg (List.count (some t)) (enumeration xs 0)
  rw [←c]
  simp only [List.count_eq_length_filter,map_count] at e ⊢
  simpa using e.symm

end BranchSum
