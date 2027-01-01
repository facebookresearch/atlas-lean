/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Nat.Basic
import Mathlib.Tactic

/-! # Safe offsets in retained-sample unimodal search -/

@[expose] public section
namespace PeakProbe

/-- **Probe to the right, leaving a gap of $t$ sites between the probe and the incumbent.**
A strict unimodal sequence has one peak. If the incumbent wins, positions from the
probe onwards are lost; if the probe wins, positions through the old incumbent are
lost. The policy must handle either remaining interval with its surviving sample.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees and input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source gives comparison-query
models. The retained-probe menu is local. Defined here. -/
def right (W : Nat → Nat → Prop) (a b t : Nat) := ∃ r,b=t+1+r ∧ W a t ∧ W t r

/-- **A policy stops at a singleton or probes on either side of the retained sample.**
The state gives the numbers of remaining sites to the left and to the right.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees and input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text supplies decision trees. The
retained-sample policy is local. Defined here. -/
def win : Nat → Nat → Nat → Prop
  | 0,a,b => a=0 ∧ b=0
  | k+1,a,b => (a=0 ∧ b=0) ∨ (∃ t,right (win k) a b t) ∨ ∃ t,right (win k) b a t

/-- **The shorter and longer Fibonacci side allowances start at zero and zero.**

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees and input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book supplies binary replies. The
two allowance coordinates are local. Defined here. -/
def sides : Nat → Nat × Nat
  | 0 => (0,0) | k+1 => let (p,q) := sides k; (q,p+q+1)

/-- **The safe offsets at a tight unimodal boundary form the set $\{p,q\}$.**
With one sample already retained and $k$ new probes available, the feasible
side sizes fit one of two rectangles obtained by transposing the side allowances
$p,q$. With one further probe, take $p$ sites on the left and $p+q+1$ on the right.
All first probes must be to the right, with exactly $p$ or $q$ intervening sites.
These offsets are distinct only for $k\ge1$, and the gap between them contains an
integer only when $q>p+1$.
More generally, if the left side has at most $p$ sites and the right size $B$
satisfies $2p+2<B≤p+q+1$, the internal forbidden gap consists exactly of
$p<t<B-1-p$, between the two feasible bands.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees and input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book is used for binary decision
trees. Historical credit for sequential minimax search: Jack Kiefer, "Sequential Minimax
Search for a Maximum" (1953) (not read; unverified). The discrete boundary menu is local.
Proved here. -/
theorem menu (k : Nat) :
    let (p,q) := sides k
    (∀ a b,win k a b ↔ (a≤p ∧ b≤q) ∨ (a≤q ∧ b≤p)) ∧
      (∀ t,right (win k) p (p+q+1) t ↔ t=p ∨ t=q) ∧
        (∀ t,¬right (win k) (p+q+1) p t) ∧
        ∀ a b,a≤p → 2*p+2<b → b≤p+q+1 → ∀ t,
          (right (win k) a b t ↔ b≤t+q+1 ∧ t≤q ∧ t<b ∧ (t≤p ∨ b≤t+p+1)) := by
  let box := fun p q a b : Nat => (a≤p ∧ b≤q) ∨ (a≤q ∧ b≤p)
  have rect j : (sides j).1≤(sides j).2 ∧ ∀ a b,win j a b ↔ box (sides j).1 (sides j).2 a b := by
    induction j with
    | zero => simp [win,sides,box]
    | succ j ih =>
      generalize e : sides j=z at *; obtain ⟨p,q⟩ := z; obtain ⟨pq,prev⟩ := ih
      change p≤q at pq; change ∀ a b,win j a b ↔ box p q a b at prev
      simp only [sides,e]; refine ⟨by omega,?_⟩; intro a b
      have go A B (av : A≤q) (bv : 0<B) (fits : B≤p+q+1) : ∃ t,right (win j) A B t := by
        let t := min p (B-1); refine ⟨t,B-1-t,by dsimp [t]; omega,(prev ..).2 ?_,(prev ..).2 ?_⟩
        · right; exact ⟨av,min_le_left ..⟩
        · left; dsimp [t]; omega
      constructor
      · rintro (⟨rfl,rfl⟩|⟨t,r,eq,u,v⟩|⟨t,r,eq,u,v⟩)
        · left; omega
        · have m := (prev ..).1 u; have n := (prev ..).1 v; dsimp [box] at m n ⊢; omega
        · have m := (prev ..).1 u; have n := (prev ..).1 v; dsimp [box] at m n ⊢; omega
      · intro h; dsimp [box] at h; change (_ ∧ _) ∨ _ ∨ _
        by_cases ab : a=0 ∧ b=0; · exact Or.inl ab
        by_cases test : a≤q ∧ 0<b
        · exact Or.inr (Or.inl (go _ _ test.1 test.2 (by omega)))
        · exact Or.inr (Or.inr (go _ _ (by omega) (by omega) (by omega)))
  obtain ⟨pq,forms⟩ := rect k; generalize e : sides k=z at *; obtain ⟨p,q⟩ := z
  change p≤q at pq; change ∀ a b,win k a b ↔ box p q a b at forms
  refine ⟨forms,?_,?_,?_⟩
  · intro t; constructor
    · rintro ⟨r,eq,_,v⟩; have b := (forms ..).1 v; dsimp [box] at b; omega
    · rintro (rfl|rfl)
      · exact ⟨q,by omega,(forms ..).2 (Or.inl ⟨le_rfl,pq⟩),(forms ..).2 (Or.inl ⟨le_rfl,le_rfl⟩)⟩
      · exact ⟨p,by omega,(forms ..).2 (Or.inl ⟨le_rfl,le_rfl⟩),
          (forms ..).2 (Or.inr ⟨le_rfl,le_rfl⟩)⟩
  · rintro t ⟨r,eq,u,_⟩; have b := (forms ..).1 u; dsimp [box] at b; omega
  · intro a b left wide cap t; constructor
    · rintro ⟨r,eq,_,win'⟩; have h := (forms ..).1 win'; dsimp [box] at h; omega
    · rintro ⟨low,hi,inside,hole⟩
      refine ⟨b-t-1,by omega,(forms ..).2 (Or.inl ⟨left,hi⟩),(forms ..).2 ?_⟩
      dsimp [box]; omega

end PeakProbe
