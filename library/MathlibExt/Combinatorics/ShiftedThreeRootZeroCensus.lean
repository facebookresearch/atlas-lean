/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Int.Basic
import Mathlib.Tactic

/-!
# Shifted joint zero tests for three roots

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1, polynomial identity testing and evaluation, pp. 10–14. Vadhan tests polynomial identities by
evaluating at sampled points. The paired integer tests and the three-root reconstruction up to
reflection and translation are proved here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.ShiftedThreeRootZeroCensus
open Finset

/-- **Count the successful starting roots of a shifted joint zero test.** For an
integer polynomial with root set $\{a,b,c\}$, a starting root contributes if adding the
prescribed lag gives another root. Only distinct starting points are counted.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1, polynomial identity testing and evaluation, pp. 10–14. Vadhan tests polynomials by
evaluating them. This positive-lag joint zero census on a three-root set is defined here. -/
def census (a b c h : ℤ) := (({a,b,c} : Finset ℤ).filter (fun x ↦ x+h∈({a,b,c} : Finset ℤ))).card

private theorem tally (a b c h : ℤ) (ab : a < b) (bc : b < c) (pos : 0 < h) :
    census a b c h=(if h=b-a then 1 else 0)+(if h=c-b then 1 else 0)+(if h=c-a then 1 else 0) := by
  dsimp only [census]; rw [card_filter]; simp only [mem_insert,mem_singleton]
  have na : a∉({b,c} : Finset ℤ) := by simp; omega
  have nb : b∉({c} : Finset ℤ) := by simp; omega
  rw [sum_insert na,sum_insert nb,sum_singleton]; split_ifs <;> omega

/-- **A positive-lag zero census identifies three ordered roots up to reflection.**
Let each of two polynomials have precisely the three listed distinct integer roots in
increasing order. All joint counts agree if and only if a single translation maps one
ordered triple to the other, or a reflection followed by translation does so in reverse
order. Counts include the double occurrence of the shorter lag for an arithmetic progression.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1, polynomial identity testing and evaluation, pp. 10–14. Vadhan evaluates polynomials at
candidate points. The identification of the three-root geometry from paired zero tests is proved
here. -/
theorem identify (a b c x y z : ℤ) (ab : a < b) (bc : b < c) (xy : x < y) (yz : y < z) :
    (∀ h : ℤ,0 < h → census a b c h=census x y z h) ↔
      (∃ s : ℤ,x=s+a ∧ y=s+b ∧ z=s+c) ∨ (∃ s : ℤ,x=s-c ∧ y=s-b ∧ z=s-a) := by
  have supp A B C h (u : A < B) (v : B < C) (p : 0 < h) :
      0 < census A B C h ↔ h=B-A ∨ h=C-B ∨ h=C-A := by
    rw [tally _ _ _ _ u v p]; split_ifs <;> omega
  constructor
  · intro eq
    have h1 : 0 < c-a := by omega
    have h2 : 0 < z-x := by omega
    have first := (supp _ _ _ _ ab bc h1).mpr (Or.inr (Or.inr rfl)); rw [eq _ h1] at first
    have last := (supp _ _ _ _ xy yz h2).mpr (Or.inr (Or.inr rfl)); rw [← eq _ h2] at last
    have w : c-a=z-x := by
      have l := (supp _ _ _ _ xy yz h1).mp first; have r := (supp _ _ _ _ ab bc h2).mp last; omega
    have pos : 0 < b-a := by omega
    have left := (supp _ _ _ _ ab bc pos).mpr (Or.inl rfl); rw [eq _ pos] at left
    rcases (supp _ _ _ _ xy yz pos).mp left with h|h|h
    · exact Or.inl ⟨x-a,by omega,by omega,by omega⟩
    · exact Or.inr ⟨x+c,by omega,by omega,by omega⟩
    · omega
  · rintro (⟨s,hx,hy,hz⟩|⟨s,hx,hy,hz⟩) h pos <;>
      rw [tally _ _ _ _ ab bc pos,tally _ _ _ _ xy yz pos] <;> split_ifs <;> omega

end MathlibExt.Combinatorics.ShiftedThreeRootZeroCensus
