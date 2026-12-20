/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic

/-! # Self-loop padding delays hitting at a fixed observation horizon -/

@[expose] public section
namespace WalkPadding

/-- **The finite-horizon probability of avoiding a target throughout the walk.**
The value is $0$ at a target state, for every horizon. At a safe state it is $1$ at horizon
$0$; at horizon $t+1$ it is the sum of the horizon-$t$ values over the outgoing port list,
counted with multiplicity, divided by the length of that list. When every port list is
nonempty this is the probability that the walk choosing a uniform entry of the port list at
each step avoids the target up to time $t$, the starting state included. At a safe state
with no ports and time remaining the value is $0$, by the convention that division by zero
gives zero.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 7 exercises, Exercise 9(e), p. 133,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This is the finite recursion used to
compare the two walks in the exercise. -/
def miss {Q : Type*} (ports : Q → List Q) (target : Q → Bool) : Nat → Q → ℚ
  | 0,q => if target q then 0 else 1
  | t+1,q => if target q then 0 else ((ports q).map (miss ports target t)).sum/(ports q).length

/-- **Add holding ports without erasing existing ports, including existing self-loops.**
The list at $q$ is the original port list followed by $\mathrm{extra}(q)$ copies of $q$; the
number added may depend on the vertex. When the resulting list is nonempty, uniform sampling
from all its entries gives the padded walk, not a walk uniform on its distinct neighbors.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 7 exercises, Exercise 9(e), p. 133,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This realizes the exercise's
parallel-loop padding at the level of port lists. -/
def hold {Q : Type*} (ports : Q → List Q) (extra : Q → Nat) (q : Q) :=
  ports q ++ List.replicate (extra q) q

/-- **Adding arbitrary self-loop ports cannot raise the chance of hitting by a fixed time.**
Take any target set given by a Boolean test, any starting vertex, and positive outdegree
at every vertex. Avoidance decreases with the horizon in the original walk, but at the
same horizon it is at least as large after padding. Hence any lower bound on the padded
hitting probability is already a lower bound for the original walk at that horizon.
No reversibility, regularity or bound on state-dependent holding times is required.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 7 exercises, Exercise 9(e), p. 133,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The exercise asks to compare hitting
after regularizing with loops. This gives the same-horizon inequality for the direction asked,
by an induction on the recursion. -/
theorem delay {Q : Type*} (ports : Q → List Q) (extra : Q → Nat) (target : Q → Bool)
    (positive : ∀ q, 0 < (ports q).length) (t : Nat) (q : Q) :
    miss ports target (t+1) q ≤ miss ports target t q ∧
    miss ports target t q ≤ miss (hold ports extra) target t q := by
  have sums (u : List Q) (f g : Q → ℚ) (le : ∀ x, f x ≤ g x) :
      (u.map f).sum ≤ (u.map g).sum := by
    induction u with | nil => rfl | cons x u ih => simpa using add_le_add (le x) ih
  have down (n : Nat) (x : Q) : miss ports target (n+1) x ≤ miss ports target n x := by
    induction n generalizing x with
    | zero =>
      cases h : target x with
      | true => simp [miss,h]
      | false =>
        simp only [miss,h,Bool.false_eq_true,ite_false]
        apply (div_le_iff₀ (by exact_mod_cast positive x)).2
        have z := sums (ports x) (miss ports target 0) (fun _ => 1)
          (fun y => by simp [miss]; split <;> norm_num)
        simpa [miss] using z
    | succ n ih =>
      cases h : target x with
      | true => simp [miss,h]
      | false =>
        have nn : (0:ℚ) ≤ (ports x).length := by positivity
        simpa only [miss,h,Bool.false_eq_true,ite_false] using
          (div_le_div_of_nonneg_right (sums (ports x) _ _ ih) nn)
  refine ⟨down ..,?_⟩; induction t generalizing q with
  | zero => rfl
  | succ t ih =>
    by_cases hit : target q=true
    · simp [miss,hit]
    have safe : target q=false := by simpa using hit
    let old := miss ports target (t+1) q
    have deg : (0:ℚ)<(ports q).length := by exact_mod_cast positive q
    have oldsum : old*(ports q).length=((ports q).map (miss ports target t)).sum := by
      simp [old,miss,safe,ne_of_gt deg]
    have e := down t q
    have z := sums (ports q) _ _ ih
    have stay : old*extra q ≤ miss (hold ports extra) target t q*extra q :=
      mul_le_mul_of_nonneg_right (e.trans (ih q)) (by positivity)
    change old ≤ _; simp only [miss,safe,Bool.false_eq_true,ite_false]; apply (le_div_iff₀ ?_).2
    · simp [hold,List.map_replicate,mul_add,nsmul_eq_mul] at *; nlinarith
    · simp only [hold,List.length_append,List.length_replicate,Nat.cast_pos]
      have := positive q; omega

end WalkPadding
