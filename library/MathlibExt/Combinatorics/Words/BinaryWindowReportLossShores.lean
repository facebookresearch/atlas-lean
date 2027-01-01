/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic

/-! # Report loss required to alter a binary window count -/

@[expose] public section
namespace BitShore
open Finset

/-- **A binary word is recorded by the number of ones at each cut from zero through its length.**
The difference at successive cuts is the bit at that position. Values beyond $n$ are
unconstrained but may be queried below.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies indexed words. The cumulative representation is local. Defined here. -/
def binary (n : Nat) (p : Nat → ℤ) := p 0=0 ∧ ∀ i<n,p (i+1)=p i ∨ p (i+1)=p i+1

/-- **An oriented shore gives the exact price of changing a binary window count.**
For window counts take $0\le a\le b\le n$ and $0\le l_j\le r_j\le n$ for each report;
otherwise these are formal differences at arbitrary natural indices. Each of finitely many
named reports gives a difference of prefix counts and has a nonnegative price for losing it.
Mark some prefix cuts as a shore containing the target's end but
not its start. Along a reference zero a mark may start but not stop; along a one
it may stop but not start. For any budget, some binary rival increases the target
count at that cost exactly when such a shore separates reports of total price at
most the budget. The corresponding rival changes the target by exactly one and
changes only reports already contradicted by the original rival. For larger gains,
clipping the prefix discrepancy attains the exact requested gain without adding
a single damaged report.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text defines
word positions. The minimum report-loss and exact-gain witness are local. Proved here. -/
theorem damage {J : Type*} [Fintype J] (n : Nat) (p : Nat → ℤ) (hp : binary n p)
    (l r : J → Nat) (a b : Nat)
    (cost : J → ℤ) (price : ∀ j, 0 ≤ cost j) :
    let hit := fun (q : Nat → ℤ) j => q (r j)-q (l j)≠p (r j)-p (l j)
    let fee := fun q => ∑ j : J,if hit q j then cost j else 0
    let gain := fun (q : Nat → ℤ) => (q b-q a)-(p b-p a)
    let valid := fun (s : Nat → Bool) => ∀ i<n,
      (s i=true ∧ s (i+1)=false → p (i+1)=p i+1) ∧ (s i=false ∧ s (i+1)=true → p (i+1)=p i)
    (∀ B,(∃ q,binary n q ∧ 0<gain q ∧ fee q≤B) ↔ ∃ s,valid s ∧ s a=false ∧ s b=true ∧
      (∑ j : J,if s (l j)≠s (r j) then cost j else 0)≤B) ∧
      ∀ q,binary n q → ∀ h : ℤ,0≤h → h≤gain q →
        ∃ v,binary n v ∧ gain v=h ∧ (∀ j,hit v j → hit q j) ∧
          ∀ i≤n,0≤(v i-p i)-(v a-p a) ∧ (v i-p i)-(v a-p a)≤h := by
  classical
  intro hit fee gain valid
  have clip q (hq : binary n q) h (pos : 0≤h) (high : h≤gain q) :
      let z := fun i => max 0 (min h ((q i-p i)-(q a-p a)))
      let v := fun i => p i+z i-z 0
      binary n v ∧ gain v=h ∧ (∀ j,hit v j → hit q j) ∧ z a=0 ∧ z b=h := by
    intro z v; have za : z a=0 := by dsimp only [z]; omega
    have zb : z b=h := by dsimp [z]; dsimp [gain] at high; omega
    refine ⟨⟨by simp [v,hp.1],?_⟩,?_,?_,za,zb⟩
    · intro i hi; have e := hp.2 i hi; have f := hq.2 i hi; dsimp [v,z]; omega
    · dsimp only [gain,v]; rw [za,zb]; ring
    · intro j nv same; apply nv; dsimp [v,z]; omega
  constructor
  · intro B; constructor
    · rintro ⟨q,ok,high,bill⟩; let s := fun i => decide (q a-p a<q i-p i)
      refine ⟨s,?_,by simp [s],?_,?_⟩
      · intro i hi; have e := hp.2 i hi; have f := ok.2 i hi; dsimp [s]; simp; omega
      · dsimp [s]; apply decide_eq_true; dsimp [gain] at high; omega
      · apply le_trans _ bill; apply sum_le_sum; intro j _
        dsimp [s,hit]; split_ifs <;> simp_all; omega
    · rintro ⟨s,ok,left,right,bill⟩
      let z := fun i => if s i then (1:ℤ) else 0; let v := fun i => p i+z i-z 0
      refine ⟨v,⟨by simp [v,hp.1],?_⟩,?_,?_⟩
      · intro i hi; obtain ⟨fall,rise⟩ := ok i hi; have orig := hp.2 i hi
        have addBit (c d : Bool) (u w : ℤ) (adj : w=u ∨ w=u+1)
            (f : c=true ∧ d=false → w=u+1) (g : c=false ∧ d=true → w=u) :
            w+(if d then 1 else 0)=u+(if c then 1 else 0) ∨
              w+(if d then 1 else 0)=u+(if c then 1 else 0)+1 := by
          cases c <;> cases d <;> simp_all
        have h := addBit _ _ _ _ orig fall rise; dsimp only [v,z]; omega
      · dsimp [gain,v,z]; simp [left,right]
      · apply le_trans _ bill; apply sum_le_sum; intro j _
        by_cases eq : s (l j)=s (r j)
        · have ez : z (l j)=z (r j) := congrArg (fun b : Bool => if b then (1:ℤ) else 0) eq
          have keep : ¬hit v j := by dsimp only [hit,v]; omega
          simp [keep,eq]
        · rw [ite_eq_left eq]; split_ifs <;> first | rfl | exact price j
  · intro q hq h lo hi; let z := fun i => max 0 (min h ((q i-p i)-(q a-p a)))
    let v := fun i => p i+z i-z 0; obtain ⟨law,g,narrow,za,_⟩ := clip q hq h lo hi
    refine ⟨v,law,g,narrow,?_⟩; intro i _; dsimp [v,z]; omega

end BitShore
