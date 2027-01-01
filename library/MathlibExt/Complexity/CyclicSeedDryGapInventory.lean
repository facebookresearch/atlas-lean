/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Data.List.ZeroGaps
public import Mathlib.Data.Finset.Sigma
public import Mathlib.Data.Finset.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! # Named cyclic bit schedules with bounded gaps between successes -/

@[expose] public section
namespace DryGaps
open Finset
open ZeroGaps (render scan)

/-- **The internal menu enumerates bounded failure counts for a fixed number of gaps.**
A later total-sum filter selects the required bounded compositions.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic Turing machines, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book gives Boolean acceptance
values. Defined here. -/
def menu (B : Nat) : Nat → Finset (List Nat)
  | 0 => {[]} | m+1 => ((range (B+1)) ×ˢ menu B m).image (fun p => p.1::p.2)

/-- **A nonempty-success word obeys its cyclic bound when all internal and wrap gaps fit.**
`ZeroGaps.scan 0` reads off the number of failures before each success and, separately, the number
of trailing failures; `ZeroGaps.render` is its inverse.
The wrap gap consists of both terminal runs of failures; clocks are named rather than
identified up to rotation. A word with no successes is outside this definition.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic Turing machines, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source gives binary acceptance.
Defined here. -/
def safe (B : Nat) (s : List Bool) := match scan 0 s with
  | ([],_) => False | (l::u,r) => l+r≤B ∧ ∀ v ∈ u,v≤B

/-- **The inventory counts bounded cyclic schedules with a factor for the placement of clock zero.**
With $m+1$ successes and $n$ failures, a wrap gap of length $w$ has $w+1$ splits between
leading and trailing failures. The $m$ internal gaps use the remaining $n-w$ failures.
Every named schedule appears exactly once. The formula includes a single success, no
failures, and an impossible zero bound with positive failure count.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic Turing machines, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The textbook describes computations
whose transitions are chosen by fair coin flips. Proved here. -/
theorem census (m n B : Nat) :
    ∃ W : Finset (List Bool),
      (∀ s,s ∈ W ↔ s.count true=m+1 ∧ s.count false=n ∧ safe B s) ∧
      W.card=∑ w ∈ range (min B n+1),(w+1)*((menu B m).filter (fun u => u.sum=n-w)).card := by
  classical
  have advance (k n : Nat) (w : List Bool) : scan n (List.replicate k false++w)=scan (n+k) w := by
    induction k generalizing n with
    | zero => simp
    | succ k ih => simp only [List.replicate_succ,List.cons_append,scan,ih]; congr 1; omega
  have invert (u : List Nat) (r : Nat) : scan 0 (render u r)=(u,r) := by
    induction u with
    | nil => simpa [render,scan] using advance r 0 []
    | cons l u ih => simp [render,advance,scan,ih]
  have back (s : List Bool) (n : Nat) :
      render (scan n s).1 (scan n s).2=List.replicate n false++s := by
    induction s generalizing n with
    | nil => simp [scan,render]
    | cons b s ih => cases b with
      | false => rw [scan,ih,List.replicate_succ']; simp [List.append_assoc]
      | true => simp [scan,render,ih]
  have spell (s : List Bool) : render (scan 0 s).1 (scan 0 s).2=s := by simpa using back s 0
  have counts (u : List Nat) (r : Nat) : (render u r).count true=u.length ∧
      (render u r).count false=u.sum+r := by
    induction u with
    | nil => simp [render,List.count_replicate]
    | cons l u ih => simp [render,List.count_append,List.count_replicate,ih,Nat.add_assoc]
  have listing (k u) : u ∈ menu B k ↔ u.length=k ∧ ∀ v ∈ u,v≤B := by
    induction k generalizing u with
    | zero => cases u <;> simp [menu]
    | succ k ih => cases u with
      | nil => simp [menu]
      | cons v u => simp [menu,ih]; grind
  let D := (range (min B n+1)).sigma fun w =>
    (range (w+1)) ×ˢ (menu B m).filter (fun u => u.sum=n-w)
  let make (p : (w : Nat) × (Nat × List Nat)) := render (p.2.1::p.2.2) (p.1-p.2.1)
  have bounds (p) (pm : p ∈ D) : p.1≤min B n ∧ p.2.1≤p.1 ∧ p.2.2.length=m ∧
      (∀ v ∈ p.2.2,v≤B) ∧ p.2.2.sum=n-p.1 := by
    simpa [D,listing,and_assoc] using pm
  refine ⟨D.image make,?_,?_⟩
  · intro s; constructor
    · rintro sm; obtain ⟨⟨w,l,u⟩,pm,rfl⟩ := mem_image.mp sm
      have ⟨h,le,len,ok,sum⟩ : w≤min B n ∧ l≤w ∧ u.length=m ∧ (∀ v ∈ u,v≤B) ∧ u.sum=n-w :=
        bounds _ pm
      change w≤min B n at h; change l≤w at le; change u.length=m at len
      change u.sum=n-w at sum; change ∀ v ∈ u,v≤B at ok
      change (render (l::u) (w-l)).count true=m+1 ∧ (render (l::u) (w-l)).count false=n ∧ _
      obtain ⟨tc,fc⟩ := counts (l::u) (w-l); simp only [List.length_cons,List.sum_cons] at tc fc
      refine ⟨by omega,by omega,?_⟩
      change safe B (render (l::u) (w-l)); simp only [safe,invert]; exact ⟨by omega,ok⟩
    · rintro ⟨tc,fc,ok⟩; obtain ⟨u,r,e⟩ := (show ∃ u r,scan 0 s=(u,r) from ⟨_,_,Prod.eta _ |>.symm⟩)
      have eq := spell s; rw [e] at eq; cases u with
      | nil => simp [safe,e] at ok
      | cons l u => simp only [safe,e] at ok; have c := counts (l::u) r; rw [eq] at c
                    simp only [List.length_cons,List.sum_cons] at c
                    refine mem_image.mpr ⟨⟨l+r,l,u⟩,?_,?_⟩
                    · apply mem_sigma.mpr; refine ⟨mem_range.mpr (by dsimp; omega),?_⟩
                      exact mem_product.mpr ⟨mem_range.mpr (by dsimp; omega),mem_filter.mpr
                        ⟨(listing m u).2 ⟨by omega,ok.2⟩,by change u.sum=n-(l+r); omega⟩⟩
                    · simpa [make] using eq
  · rw [card_image_of_injOn,card_sigma]; swap
    · rintro ⟨w,l,u⟩ pm ⟨v,k,z⟩ qm eq
      have h : l≤w := (bounds _ pm).2.1; have g : k≤v := (bounds _ qm).2.1
      have e := congrArg (scan 0) eq
      simp only [make,invert,Prod.mk.injEq,List.cons.injEq] at e
      obtain ⟨⟨rfl,rfl⟩,q⟩ := e; have same : w=v := by omega
      exact congrArg (fun j => (⟨j,(l,u)⟩ : (w : Nat) × (Nat × List Nat))) same
    · simp only [card_product,card_range]

end DryGaps
