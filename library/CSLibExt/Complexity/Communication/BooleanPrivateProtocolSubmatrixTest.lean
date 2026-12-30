/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-! # Forbidden Boolean submatrices for perfect transcript privacy -/

@[expose] public section
namespace PrivateCuts
open Finset

/-- **A speaker's bit cannot distinguish equal answers at the other party's fixed input.**
The speaker's possible inputs are the rows, the other party's are the columns.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §12.1, deterministic protocols, pp. 221–222,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book gives deterministic two-party
protocols. The local privacy condition is separate. Defined here. -/
def Respects {X Y : Type*} (f : X → Y → Bool) (A : Finset X) (B : Finset Y) (g : X → Bool) :=
  ∀ x ∈ A,∀ z ∈ A,∀ y ∈ B,f x y=f z y → g x=g z

/-- **A private protocol stops at a constant answer or sends a bit respecting the listener's view.**
Each of its two continuations works on the rectangle left by that bit. Equal-answer
partners at a fixed input must follow identical transcripts: at their own speaking
turn the input fixes the bit, and at the other's turn the privacy condition fixes it.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §12.1, deterministic protocols, pp. 221–222,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book supplies the protocol model.
The private derivations are local. Defined here. -/
inductive Solves {X Y : Type*} (f : X → Y → Bool) : Finset X → Finset Y → Prop
  | leaf {A B} (z : Bool) : (∀ x ∈ A,∀ y ∈ B,f x y=z) → Solves f A B
  | row {A B} (g : X → Bool) : Respects f A B g →
      (∀ b,Solves f (A.filter (fun x => g x=b)) B) → Solves f A B
  | col {A B} (g : Y → Bool) : Respects (fun y x => f x y) B A g →
      (∀ b,Solves f A (B.filter (fun y => g y=b))) → Solves f A B

/-- **A splitting bit takes both of its values on the current input set.**

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §12.1, deterministic protocols, pp. 221–222,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source uses one-bit messages. This
nontriviality test is local. Defined here. -/
def Splits {T : Type*} (D : Finset T) (g : T → Bool) := ∃ i ∈ D,∃ j ∈ D,g i≠g j

private theorem trivialCut {T : Type*} (D : Finset T) (g : T → Bool) (same : ¬Splits D g) :
    ∃ b,D.filter (fun i => g i=b)=D := by
  by_cases empty : D=∅; · exact ⟨false,by simp [empty]⟩
  obtain ⟨a,am⟩ := nonempty_iff_ne_empty.mpr empty
  exact ⟨g a,filter_eq_self.mpr (fun i im => by_contra (fun h => same ⟨i,im,a,am,h⟩))⟩

private theorem shrinks {T : Type*} (D : Finset T) (g : T → Bool) (yes : Splits D g) b :
    (D.filter (fun i => g i=b)).card<D.card := by
  apply card_lt_card; apply ssubset_of_subset_of_ne (filter_subset ..); intro eq
  obtain ⟨i,im,j,jm,neq⟩ := yes; have h := filter_eq_self.mp eq
  exact neq ((h i im).trans (h j jm).symm)

/-- **A Boolean communication table has a private protocol exactly when no subrectangle is stuck.**
In a stuck nonconstant rectangle, every bit respecting equality of the listener's
answer is constant over the speaker's possible inputs, for both possible speakers.
The criterion checks arbitrary row and column subsets, not only the initial table.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §12.1, deterministic protocols, pp. 221–222,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source defines protocols.
The criterion is due to E. Kushilevitz, "Privacy and communication complexity",
SIAM J. Discrete Math. 5(2) (1992), 273–284 (not read; unverified). Proved here. -/
theorem forbidden {X Y : Type*} (f : X → Y → Bool) (A : Finset X) (B : Finset Y) :
    let flat := fun R C => ∃ z,∀ x ∈ R,∀ y ∈ C,f x y=z
    let step := fun R C => flat R C ∨ (∃ g,Respects f R C g ∧ Splits R g) ∨
      ∃ g,Respects (fun y x => f x y) C R g ∧ Splits C g
    Solves f A B ↔ ∀ R ⊆ A,∀ C ⊆ B,step R C := by
  classical
  intro flat step
  have sub {R C} (s : Solves f R C) (U V) (ur : U ⊆ R) (vc : V ⊆ C) : Solves f U V := by
    induction s generalizing U V with
    | leaf z ok => exact .leaf z (fun x a y b => ok x (ur a) y (vc b))
    | row g ok _ ih =>
      exact .row g (fun x a z b y c => ok x (ur a) z (ur b) y (vc c))
        (fun b => ih b _ _ (filter_subset_filter _ ur) vc)
    | col g ok _ ih =>
      exact .col g (fun y a z b x c => ok y (vc a) z (vc b) x (ur c))
        (fun b => ih b _ _ ur (filter_subset_filter _ vc))
  have local' {R C} (s : Solves f R C) : step R C := by
    induction s with
    | leaf z h => exact Or.inl ⟨z,h⟩
    | @row R C g ok _ ih =>
      by_cases yes : Splits R g; · exact Or.inr (Or.inl ⟨g,ok,yes⟩)
      obtain ⟨b,eq⟩ := trivialCut R g yes; simpa [eq] using ih b
    | @col R C g ok _ ih =>
      by_cases yes : Splits C g; · exact Or.inr (Or.inr ⟨g,ok,yes⟩)
      obtain ⟨b,eq⟩ := trivialCut C g yes; simpa [eq] using ih b
  constructor
  · exact fun h R ra C cb => local' (sub h R C ra cb)
  · intro ok
    have build (n) (R : Finset X) (C : Finset Y) (size : R.card+C.card≤n) (ra : R⊆A) (cb : C⊆B) :
        Solves f R C := by
      induction n generalizing R C with
      | zero => have empty : R=∅ := card_eq_zero.mp (by omega); subst R; exact .leaf false (by simp)
      | succ n ih =>
        rcases ok R ra C cb with ⟨z,h⟩|⟨g,h,split⟩|⟨g,h,split⟩
        · exact .leaf z h
        · apply Solves.row g h; intro b
          exact ih _ C (by have l := shrinks R g split b; omega) ((filter_subset ..).trans ra) cb
        · apply Solves.col g h; intro b
          exact ih R _ (by have l := shrinks C g split b; omega) ra ((filter_subset ..).trans cb)
    exact build _ A B le_rfl Subset.rfl Subset.rfl

end PrivateCuts
