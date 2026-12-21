/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-! # Optimal Boolean prediction after resampling coordinates -/

@[expose] public section

namespace ResampledFiber
open Finset

private def count {B : Type*} [Fintype B] (f : B → Bool) (b : Bool) :=
  (univ.filter fun x => f x = b).card

private theorem counts {B : Type*} [Fintype B] (f : B → Bool) :
    count f false + count f true = Fintype.card B := by
  rw [←Finset.card_univ]; unfold count
  convert Finset.card_filter_add_card_filter_not (s := (univ : Finset B))
    (p := fun x => f x = false) using 2
  simp

/-- **Choose a Boolean majority independently on every retained-coordinate fiber.**
At fixed retained coordinates choose true when at least half of the finite fiber has value
true. Ties therefore round to true. No forgotten coordinate is read by the rounded function.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 19 exercises, Exercise 4, p. 399,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The Boolean rounding rule and its tie
convention are specified here. -/
@[no_expose] def roundBit {A B : Type*} [Fintype B] (f : A → B → Bool) (a : A) : Bool :=
  decide (count (f a) false ≤ count (f a) true)

private theorem miss {B : Type*} [Fintype B] (f : B → Bool) (b : Bool) :
    (univ.filter fun x => f x ≠ b).card = count f (!b) := by cases b <;> simp [count]

private theorem pair_count {B : Type*} [Fintype B] (f : B → Bool) :
    (univ.filter fun z : B × B => f z.1 ≠ f z.2).card = 2*count f false*count f true := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := fun p : B × B => f p.1) (t := univ)
    (fun _ _ => mem_univ _)]
  have fiber (b : Bool) : ((univ.filter fun p : B × B => f p.1 ≠ f p.2).filter
      (fun p => f p.1 = b)).card = count f b * count f (!b) := by
    unfold count; rw [←Finset.card_product]; congr 1; ext ⟨x,y⟩
    cases b <;> cases hx : f x <;> cases hy : f y <;> simp [hx,hy]
  simp only [fiber,Fintype.sum_bool, Bool.not_true,Bool.not_false]; ring

/-- **Optimal error and comparison with resampling disagreement.**
Let $f$ be Boolean on a finite product $A\times B$. Let $e$ be its number of disagreements
with the fiber-majority predictor, and let $D$ count triples $(a,b,b')$ giving different
values before and after independent uniform resampling of $B$. For any predictor on $A$,
its error count is at least $e$, and $|B|e\le D\le 2|B|e$. For nonempty finite sets this
compares probabilities by dividing by $|A||B|^2$. It also covers empty sets as counts.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 19 exercises, Exercise 4, p. 399,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The exercise asks to omit the resampled
coordinates. These finite bounds are proved here. -/
theorem comparison {A B : Type*} [Fintype A] [Fintype B] (f : A → B → Bool) (g : A → Bool) :
    let err := fun (p : A → Bool) => ∑ a, (univ.filter fun b => f a b ≠ p a).card
    let D := ∑ a, (univ.filter fun z : B × B => f a z.1 ≠ f a z.2).card
    err (roundBit f) ≤ err g ∧ Fintype.card B * err (roundBit f) ≤ D ∧
      D ≤ 2*Fintype.card B * err (roundBit f) := by
  dsimp only
  have best (a : A) : count (f a) (!(roundBit f a)) =
      min (count (f a) false) (count (f a) true) := by
    by_cases h : count (f a) false ≤ count (f a) true
    · simp [roundBit,h]
    · simp [roundBit,h,min_eq_right (le_of_not_ge h)]
  simp only [miss,pair_count,best,Finset.mul_sum]
  refine ⟨sum_le_sum (fun a _ => ?_),sum_le_sum (fun a _ => ?_),sum_le_sum (fun a _ => ?_)⟩
  · cases g a <;> simp
  · rw [←counts (f a)]; generalize count (f a) false = x; generalize count (f a) true = y
    rcases le_total x y with h | h
    · rw [min_eq_left h]; nlinarith
    · rw [min_eq_right h]; nlinarith
  · rw [←counts (f a)]; generalize count (f a) false = x; generalize count (f a) true = y
    rcases le_total x y with h | h
    · rw [min_eq_left h]; nlinarith
    · rw [min_eq_right h]; nlinarith

end ResampledFiber
