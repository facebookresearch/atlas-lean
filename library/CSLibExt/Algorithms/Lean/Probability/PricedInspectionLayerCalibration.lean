/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.Basic
import Mathlib.Tactic

/-! # Unequal-price calibration after equal-price inspection -/

@[expose] public section
namespace PriceSwap
open Finset

/-- **Charge the next label's price only when every label already tried has passed.**
The survival table gives the mass still under inspection after a set of labels.
A suffix is not needed for the two final labels being contrasted.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book gives finite random choices.
The priced inspection bill is local. Defined here. -/
def bill {I : Type*} [DecidableEq I] (p : I → ℚ) (F : Finset I → ℚ) (S : Finset I) : List I → ℚ
  | [] => 0 | i::l => p i*F S+bill p F (insert i S) l

/-- **One unequal-price pair measures the jumps between consecutive hidden survival layers.**
Assume previous measurements leave an unknown additive offset at each subset size.
For every tested prefix choose any representative that omits two distinguished labels.
Testing the two labels next in opposite orders measures one adjacent offset difference.
An anchored empty layer and probes at every prefix size up to $k-1$ recover all
survivals of size at most $k$. An unmeasured size permits a step in the residual
layer profile; this last statement concerns offsets, not arbitrary probability laws.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source provides finite random
steps. The unequal-price calibration is local. Proved here. -/
theorem calibrate {I : Type*} [DecidableEq I] (p : I → ℚ) (a b : I) (different : p a ≠ p b)
    (F G : Finset I → ℚ) (h : Nat → ℚ) (resid : ∀ S, F S - G S = h S.card)
    (P : Finset Nat) (bank : Nat → Finset I)
    (fresh : ∀ j ∈ P, (bank j).card = j ∧ a ∉ bank j ∧ b ∉ bank j) :
    let test := fun f j => bill p f (bank j) [a,b]-bill p f (bank j) [b,a]
    (∀ j ∈ P,test F j-test G j=(p a-p b)*(h j-h (j+1))) ∧
      ((∀ j ∈ P,test F j=test G j) ↔ ∀ j ∈ P,h j=h (j+1)) ∧
      (∀ k,h 0=0 → range k ⊆ P → (∀ j ∈ P,test F j=test G j) →
        ∀ S : Finset I,S.card≤k → F S=G S) ∧
      ∀ m,m ∉ P → ∃ u : Nat → ℚ,u 0=0 ∧ (∀ j ∈ P,u j=u (j+1)) ∧ u (m+1)≠0 := by
  intro test
  have jump j (mem : j ∈ P) : test F j-test G j=(p a-p b)*(h j-h (j+1)) := by
    obtain ⟨sz,na,nb⟩ := fresh j mem
    have base := resid (bank j); have ra := resid (insert a (bank j))
    have rb := resid (insert b (bank j)); rw [card_insert_of_notMem na,sz] at ra
    rw [card_insert_of_notMem nb,sz] at rb; rw [sz] at base
    dsimp only [test,bill]; linear_combination (p a-p b)*base+p b*ra-p a*rb
  have eq : (∀ j ∈ P,test F j=test G j) ↔ ∀ j ∈ P,h j=h (j+1) := by
    constructor
    · intro r j mem; have e := jump j mem; rw [r j mem,sub_self,eq_comm,mul_eq_zero] at e
      exact sub_eq_zero.mp (e.resolve_left (sub_ne_zero.mpr different))
    · intro r j mem; have e := jump j mem; rw [r j mem,sub_self,mul_zero] at e
      exact sub_eq_zero.mp e
  refine ⟨jump,eq,?_,?_⟩
  · intro k zero cover good S bound; have all' j (le : j≤k) : h j=0 := by
      induction j with
      | zero => exact zero
      | succ j ih => rw [←eq.mp good j (cover (mem_range.mpr (by omega)))]; exact ih (by omega)
    exact sub_eq_zero.mp ((resid S).trans (all' _ bound))
  · intro m he; refine ⟨fun i => if i≤m then 0 else 1,by simp,?_,by simp⟩
    intro j mem; have ne : j≠m := fun e => he (e ▸ mem); dsimp only; by_cases le : j ≤ m
    · simp [le,show j+1≤m by omega]
    · simp [le,show ¬j+1≤m by omega]

end PriceSwap
