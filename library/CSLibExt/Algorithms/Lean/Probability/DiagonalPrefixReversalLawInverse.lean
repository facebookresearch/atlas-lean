/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic

/-! # Inverting diagonal readouts of random prefix reversals -/

@[expose] public section
namespace DiagFlip

/-- **A prefix reversal moves just the included tags other than its midpoint.**
The position is zero-based. The contribution to its displacement probability is
the weight of the chosen length if that length moves the tag, and zero otherwise.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book supplies finite random
choices. The diagonal reading is local. Defined here. -/
def charge (length i : Nat) (p : ℚ) := if i < length ∧ 2*i+1≠length then p else 0

/-- **List the weights of nontrivial prefixes from longest to shortest.**
The final entry is for a reversal of length two. Prefix lengths zero and one do not
affect displacement probabilities.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source gives finite random steps.
The position readout is local. Defined here. -/
def moved : List ℚ → Nat → ℚ
  | [],_ => 0 | h::w,i => charge (w.length+2) i h+moved w i

/-- **Strip the longest reversal and subtract its contribution to the remaining observations.**

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text supplies random choices. The
triangular inversion is local. Defined here. -/
def strip : Nat → (Nat → ℚ) → List ℚ
  | 0,_ => [] | k+1,f => f (k+1)::strip k (fun i => f i-charge (k+2) i (f (k+1)))

/-- **Diagonal tag observations recover all nontrivial prefix weights with one consistency check.**
On $k+1$ tags supply the probability of moving each tag (one minus its fixed-point
probability). Starting at the right end gives all $k$ nontrivial weights. After
nonnegativity and the total-mass bound, only the leftmost observation must still
be checked. The remaining mass can be split arbitrarily between no reversal and
a singleton reversal. No off-diagonal tag transition is measured.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source supplies finite random
choices. The diagonal-only inverse is local. Proved here. -/
theorem recover (k : Nat) (f : Nat → ℚ) (w : List ℚ) :
    let fit := fun v : List ℚ => v.length=k ∧ ∀ i ≤ k,moved v i=f i
    (fit w ↔ w=strip k f ∧ moved w 0=f 0) ∧
      ((∃ v,fit v ∧ (∀ a ∈ v,0≤a) ∧ v.sum≤1) ↔
        (∀ a ∈ strip k f,0≤a) ∧ (strip k f).sum≤1 ∧ moved (strip k f) 0=f 0) := by
  intro fit
  have far (v : List ℚ) (i : Nat) (hi : v.length < i) : moved v i=0 := by
    induction v with
    | nil => rfl
    | cons a v ih =>
      simp only [List.length_cons] at hi
      simp [moved,charge,show ¬i < v.length+2 by omega,ih (by omega)]
  have len k f : (strip k f).length=k := by induction k generalizing f with
    | zero => rfl | succ k ih => simp [strip,ih]
  have memo k f i (lo : 0 < i) (le : i ≤ k) : moved (strip k f) i=f i := by
    induction k generalizing f i with
    | zero => omega
    | succ k ih =>
      simp only [strip,moved,len]; by_cases eq : i=k+1
      · subst i; rw [far _ _ (by rw [len]; omega)]; simp [charge]
      · rw [ih _ i lo (by omega)]; ring
  have force (a : List ℚ) f (ok : ∀ i,0 < i → i ≤ a.length → moved a i=f i) :
      a=strip a.length f := by
    induction a generalizing f with
    | nil => rfl
    | cons h t ih =>
      have eq : h=f (t.length+1) := by
        simpa [moved,charge,far] using ok (t.length+1) (by omega) (by simp)
      simp only [List.length_cons,strip]; rw [←eq]; congr 1
      apply ih; intro i lo le; have e := ok i lo (by simp; omega); dsimp only [moved] at e; linarith
  have exact' v : fit v ↔ v=strip k f ∧ moved v 0=f 0 := by
    constructor
    · rintro ⟨vk,obs⟩; exact ⟨vk ▸ force v f (fun i _ l => obs i (by omega)),obs 0 (by omega)⟩
    · rintro ⟨rfl,left⟩; refine ⟨len _ _,?_⟩; intro i le; by_cases e : i=0
      · simpa [e] using left
      · exact memo _ _ _ (by omega) le
  refine ⟨exact' w,?_⟩; constructor
  · rintro ⟨v,vf,p,s⟩; obtain ⟨rfl,m⟩ := (exact' _).1 vf; exact ⟨p,s,m⟩
  · rintro ⟨p,s,m⟩; exact ⟨_,(exact' _).2 ⟨rfl,m⟩,p,s⟩

end DiagFlip
