/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Basic
import Mathlib.Tactic

/-! # Zero-priority merging of binary words -/

@[expose] public section
namespace BitMerge

/-- **Recursive binary sorting by placing each bit at one end.**
The empty word stays empty. Each zero goes before the sorted tail, while a one goes
after it. False denotes zero throughout.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
Exercises 11–12, pp. 10–11,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This is the sort
recursion in Exercise 11. -/
def sort : List Bool → List Bool
  | [] => []
  | false :: w => false :: sort w
  | true :: w => sort w ++ [true]

/-- **Merge with priority for exposed zeros.**
When either input is empty return the other. Otherwise take a leading zero when present,
preferring the left in a tie; with two leading ones take the left one. This rule is defined
on unsorted inputs as well, but need not sort them.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
Exercises 11–12, pp. 10–11,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. Exercise 12
specifies these cases. -/
def merge : List Bool → List Bool → List Bool
  | [], y => y
  | x, [] => x
  | false::x, b::y => false :: merge x (b::y)
  | true::x, false::y => false :: merge (true::x) y
  | true::x, true::y => true :: merge x (true::y)
termination_by x y => x.length+y.length

private def blocks (z o : Nat) := List.replicate z false ++ List.replicate o true

private theorem snoc (n : Nat) :
    List.replicate n true ++ [true] = true :: List.replicate n true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simpa only [List.replicate_succ,List.cons_append,List.cons.injEq,true_and] using ih

private theorem sort_blocks (w : List Bool) : sort w = blocks (w.count false) (w.count true) := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp [sort,blocks,ih,List.replicate_succ,List.append_assoc,snoc]

private theorem bothOnes (m n : Nat) : merge (List.replicate m true) (List.replicate n true) =
    List.replicate (m+n) true := by
  induction m with
  | zero => simp [merge]
  | succ m ih => cases n with
    | zero => simp [merge]
    | succ n => simpa [List.replicate_succ,merge,Nat.succ_add] using ih

private theorem leading (x y : List Bool) (n : Nat) : merge (List.replicate n false ++ x) y =
    List.replicate n false ++ merge x y := by
  have right_nil (w : List Bool) : merge w [] = w := by cases w <;> simp [merge]
  induction n with
  | zero => simp
  | succ n ih => cases y <;> simp [List.replicate_succ,merge,ih,right_nil]

private theorem middle (m b n : Nat) : merge (List.replicate m true) (blocks b n) =
    blocks b (m+n) := by
  induction b with
  | zero => simpa [blocks] using bothOnes m n
  | succ b ih => cases m with
    | zero => simp [merge,blocks]
    | succ m => simpa [blocks,List.replicate_succ,merge] using ih

/-- **The binary merge is a specialisation of `List.merge`.**
For all binary words `x` and `y`, sorted or not, `merge x y` equals `List.merge x y` with the
comparison `fun a b => !a || b`, which is false only when `a` is true and `b` is false.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
Exercises 11–12, pp. 10–11,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This comparison with
the core list merge is proved here for the merge recursion of Exercise 12. -/
theorem merge_eq_listMerge (x y : List Bool) :
    merge x y = List.merge x y (fun a b => !a || b) := by
  induction x, y using merge.induct <;> simp_all [merge]

/-- **Merging preserves each bit multiplicity without any sortedness hypothesis.**
For either selected bit, its count in the output equals the sum of its counts in the two
inputs. This holds even for inputs on which the merge does not produce sorted output.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
Exercises 11–12, pp. 10–11,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This invariant is
proved here for the merge recursion of Exercise 12. -/
theorem counts (t : Bool) (x y : List Bool) : (merge x y).count t = x.count t + y.count t := by
  rw [merge_eq_listMerge, (List.merge_perm_append _).count_eq t, List.count_append]

/-- **Sorted concatenation factors through the binary merge.**
For any two binary inputs, merging their separately sorted versions gives exactly the
sorted concatenation. The zero and one run lengths of the result are the sums of the two
respective counts, including when an input or either run is empty.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
Exercises 11–12, pp. 10–11,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The exercises ask
for this fusion identity and the sorted-run description. -/
theorem fusion (x y : List Bool) : merge (sort x) (sort y) = sort (x ++ y) ∧
    sort (x ++ y) = List.replicate (x.count false + y.count false) false ++
      List.replicate (x.count true + y.count true) true := by
  have aux (a m b n : Nat) : merge (blocks a m) (blocks b n) = blocks (a+b) (m+n) := by
    change merge (List.replicate a false ++ _) _ = _
    rw [leading,middle]; simp only [blocks,List.replicate_add,List.append_assoc]
  simp only [sort_blocks,List.count_append]; exact ⟨aux _ _ _ _,rfl⟩

end BitMerge
