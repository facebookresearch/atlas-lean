/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic

/-! # Height histograms of nonempty binary-grammar derivations -/

@[expose] public section
namespace HeightCounts

/-- **Enumerate heights of binary parses of a prescribed positive yield length.**
Length is stored minus one. At length one each allowed terminal production contributes a
height-one tree; terminal labels may be counted without materializing their yield. A
binary rule contributes every ordered pair of child parses across all positive splits.
A list of rules treats separate rule entries as distinct production choices.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§3.4, Definition 3.4.1, p. 104 and §6.2, Theorem 6.2.3, p. 200,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. These are the
terminal and binary cases of the source's normal form. -/
def heights {Q : Type*} (term : Q → Nat) (rules : Q → List (Q × Q)) (q : Q) : Nat → List Nat
  | 0 => List.replicate (term q) 1
  | n+1 => (rules q).flatMap (fun (p,r) => (List.finRange (n+1)).flatMap (fun i =>
      (heights term rules p i.val).flatMap (fun l =>
        (heights term rules r (n-i.val)).map (fun h => max l h+1))))
termination_by n => n
decreasing_by all_goals omega

/-- **Count parses with a height cap by summing products of bounded child counts.**
The second size parameter is again yield length minus one. A zero height cap permits no
parse. For positive height a terminal or binary root consumes one level of the cap.
This recurrence does not enumerate the height lists.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§3.4, Definition 3.4.1, p. 104 and §6.2, Theorem 6.2.3, p. 200,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. This counts ordered
rule choices, refining the binary parse-tree semantics. -/
def bounded {Q : Type*} (term : Q → Nat) (rules : Q → List (Q × Q)) : Nat → Q → Nat → Nat
  | 0,_,_ => 0
  | _+1,q,0 => term q
  | h+1,q,n+1 => ((rules q).map (fun (p,r) => ((List.finRange (n+1)).map (fun i =>
      bounded term rules h p i.val * bounded term rules h r (n-i.val))).sum)).sum

/-- **Filtering the height histogram agrees with the bounded recurrence at every budget.**
For yield length $n+1$ these counts are of ordered parse trees with production
multiplicity, not of different expansion orders of a derivation. The bounded count at
height cap $h$ is the number of entries of the height histogram that are at most $h$; each
additional level contributes precisely the entries of that exact height; and at a cap of at
least $n+1$ all parse trees are counted. Heights count the terminal-producing node, not the
terminal leaf edge below it. Empty productions, including a special start-to-empty rule, are
outside this model.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§3.4, Definition 3.4.1, p. 104 and §6.2, Theorem 6.2.3, p. 200,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The book uses normal
forms and mentions dynamic programming for membership. Here the length and height indices
count parse trees rather than recognizing a given word. -/
theorem layers {Q : Type*} (term : Q → Nat) (rules : Q → List (Q × Q)) (q : Q) (n h : Nat) :
    let xs := heights term rules q n
    bounded term rules h q n=(xs.filter (· ≤ h)).length ∧
    bounded term rules (h+1) q n=bounded term rules h q n+xs.count (h+1) ∧
    (n+1≤h → bounded term rules h q n=xs.length) := by
  have bounds (a : Nat) (p : Q) (k : Nat) (m : k ∈ heights term rules p a) : 0<k ∧ k≤a+1 := by
    induction a using Nat.strong_induction_on generalizing p k with
    | ind a ih => cases a with
      | zero => simp [heights] at m; grind
      | succ a =>
        simp only [heights,List.mem_flatMap,List.mem_map] at m
        obtain ⟨⟨b,c⟩,_,i,_,l,hl,r,hr,rfl⟩ := m
        have left := ih i.val (by omega) b l hl
        have right := ih (a-i.val) (by omega) c r hr; omega
  have combine (ls rs : List Nat) (h : Nat) :
      (ls.filter (· ≤ h)).length*(rs.filter (· ≤ h)).length=
      (ls.map (fun l => ((rs.map (fun r => max l r+1)).filter (· ≤ h+1)).length)).sum := by
    induction ls with
    | nil => simp
    | cons l ls ih =>
      by_cases e : l≤h <;> simp [e,List.filter_map,Function.comp_def,max_le_iff,Nat.add_mul,ih]
      omega
  have tally (height size : Nat) (p : Q) : bounded term rules height p size=
      ((heights term rules p size).filter (· ≤ height)).length := by
    induction height generalizing size p with
    | zero => simp only [bounded]; symm; apply List.length_eq_zero_iff.mpr
              apply List.filter_eq_nil_iff.mpr; intro x hx; have := bounds _ _ _ hx; simp; omega
    | succ h ih => cases size with
      | zero => simp [bounded,heights]
      | succ n =>
        simp only [bounded,heights,List.filter_flatMap,List.length_flatMap,ih]
        congr 1; apply List.map_congr_left; rintro ⟨b,c⟩ _; congr 1; apply List.map_congr_left
        intro i _
        exact combine _ _ _
  have step (s : List Nat) :
      (s.filter (· ≤ h+1)).length=(s.filter (· ≤ h)).length+s.count (h+1) := by
    induction s with
    | nil => rfl
    | cons a s ih => by_cases e : a=h+1 <;> by_cases b : a≤h <;> by_cases c : a≤h+1 <;>
                     simp_all <;> omega
  intro xs; simp only [tally]; refine ⟨rfl,step _,?_⟩
  intro big; rw [List.filter_eq_self.mpr (fun i hi => by have := bounds _ _ _ hi; simp; omega)]

end HeightCounts
