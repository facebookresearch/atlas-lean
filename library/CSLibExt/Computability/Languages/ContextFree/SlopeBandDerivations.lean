/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.List.Count
import Mathlib.Tactic

/-! # One or two closing symbols per grammar wrapper -/

@[expose] public section
namespace SlopeBand

/-- **Read the production choices in a one-variable wrapping grammar.**
An empty list selects the empty production. Each bit chooses either $S\to aSb$ or
$S\to aSbb$; here false as a terminal denotes $a$ and true denotes $b$. Distinct choice
lists are distinct derivations even when their resulting terminal words coincide.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
Exercise 3.9, p. 135, <https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>.
This specifies a concrete grammar for the two-block language in the exercise. -/
def yieldWord : List Bool → List Bool
  | [] => []
  | b::xs => false :: yieldWord xs ++ List.replicate (1+b.toNat) true

/-- **List the derivations with exactly the specified number of wraps.**
The order groups single-closing productions before double-closing productions. This list
keeps derivation multiplicities and does not deduplicate their outputs.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
Exercise 3.9, p. 135, <https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>.
This enumeration is used for counting the ambiguity of the grammar supplied here. -/
def choices : Nat → List (List Bool)
  | 0 => [[]]
  | m+1 => (choices m).map (false::·) ++ (choices m).map (true::·)

private theorem block (xs : List Bool) : yieldWord xs = List.replicate xs.length false ++
    List.replicate (xs.length+xs.count true) true := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    rw [yieldWord,ih,List.length_cons,
      (show List.replicate (xs.length+1) false = false::List.replicate xs.length false from rfl)]
    simp only [List.cons_append,List.append_assoc,←List.replicate_add,List.cons.injEq,true_and]
    congr 2; cases b <;> simp <;> omega

private theorem dist (m d : Nat) : ((choices m).map (List.count true)).count d = m.choose d := by
  induction m generalizing d with
  | zero => cases d <;> simp [choices]
  | succ m ih =>
    have add (l : List Nat) (k : Nat) : (l.map (·+1)).count (k+1) = l.count k := by
      induction l with | nil => simp | cons a l h => simp [List.count_cons,h]
    cases d with
    | zero =>
      have none : 0 ∉ (choices m).map (fun x => x.count true+1) := by simp
      simp [choices,List.map_map,Function.comp_def,ih,List.count_eq_zero_of_not_mem none]
    | succ d =>
      rw [Nat.choose_succ_succ]; simp only [choices,List.map_append,List.count_append,List.map_map]
      simp only [Function.comp_def,List.count_cons_of_ne (by decide : false ≠ true),
        List.count_cons_self]
      change ((choices m).map (List.count true)).count (d+1) +
        ((choices m).map (fun x => x.count true+1)).count (d+1) = _
      have h := add ((choices m).map (List.count true)) d
      simp only [List.map_map,Function.comp_def] at h
      rw [h,ih (d+1),ih d,Nat.add_comm]

/-- **The grammar has binomial multiplicity and exactly the prescribed interval of lengths.**
A derivation with $m$ opens and $d$ double closures has $m+d$ closing symbols. There are
exactly $\binom m d$ choices with that many double closures. Every yield is a block of $a$s
followed by a block of $b$s, and the yields are exactly the words $a^m b^n$ for natural numbers
$m$, $n$ with $m\le n\le 2m$, including the empty word.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
Exercise 3.9, p. 135, <https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>.
The exercise requests a grammar. The production coding and multiplicity are proved here. -/
theorem census (m d : Nat) :
    ((choices m).map (List.count true)).count d = m.choose d ∧
    (∀ xs, yieldWord xs = List.replicate xs.length false ++
      List.replicate (xs.length+xs.count true) true) ∧
    (∀ n, (∃ xs, yieldWord xs = List.replicate m false ++ List.replicate n true) ↔
      m ≤ n ∧ n ≤ 2*m) := by
  refine ⟨dist m d,block,?_⟩; intro n; constructor
  · rintro ⟨xs,e⟩; rw [block] at e
    have a := congrArg (List.count false) e; have b := congrArg (List.count true) e
    have q : xs.length = m := by simpa [List.count_replicate] using a
    have t : xs.length+xs.count true = n := by simpa [List.count_replicate] using b
    have := List.count_le_length (a := true) (l := xs); omega
  · rintro ⟨lo,hi⟩; refine ⟨List.replicate (n-m) true ++ List.replicate (m-(n-m)) false,?_⟩
    rw [block]; simp only [List.length_append,List.length_replicate,List.count_append,
      List.count_replicate]; simp; congr 2 <;> omega

end SlopeBand
