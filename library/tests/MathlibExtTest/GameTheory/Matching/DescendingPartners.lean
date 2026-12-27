/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.Matching.DescendingPartners
import Mathlib.Tactic

/-!
**A strict multiround example and a legal return to the opening point.**
On a line, the matched replies can give three edge lengths $7,2,1$. A different board
allows the strict sequence $20,8,7,5$ ending at the original red point if arbitrary moves
are made. Hence vertex deletion is not a rule of this game.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Exercise 10.9, p. 190, gives the distance game; the
line configurations and continuation checks below are independent examples. -/

namespace MathlibExtTest.GameTheory.Matching.DescendingPartners

open MathlibExt.GameTheory.Matching.DescendingPartners

private def red (i : Bool) : ℝ := if i then 5 else 0
private def blue (j : Bool) : ℝ := if j then -2 else 1
private noncomputable def cost (i j : Bool) := dist (red i) (blue j)

private theorem stable : PairStable cost (Equiv.refl Bool) := by
  intro i j; cases i <;> cases j <;> norm_num [cost, red, blue, Real.dist_eq]

example : (∀ i, Forces cost (Equiv.refl Bool) i none) ∧
    (∀ j, Forces (Function.swap cost) (Equiv.refl Bool).symm j none) ∧
    cost true true = 7 ∧ cost false true = 2 ∧ cost false false = 1 := by
  have row (i : Bool) : Function.Injective (cost i) := by
    intro x y; cases i <;> cases x <;> cases y <;> norm_num [cost, red, blue, Real.dist_eq]
  have col (j : Bool) : Function.Injective (fun i => cost i j) := by
    intro x y; cases j <;> cases x <;> cases y <;> norm_num [cost, red, blue, Real.dist_eq]
  have win := partner_wins cost (Equiv.refl Bool) stable row col
  exact ⟨win.1, win.2, by norm_num [cost, red, blue, Real.dist_eq]⟩

example : let r (i : Bool) : ℝ := if i then 12 else 0
    let b (j : Bool) : ℝ := if j then 5 else 20
    let d (i j : Bool) := dist (r i) (b j)
    d true false < d false false ∧ d true true < d true false ∧ d false true < d true true := by
  norm_num [Real.dist_eq]

example : let r (i : Bool) : ℝ := if i then 3 else 0
    let b (j : Bool) : ℝ := if j then 2 else -2
    let d (i j : Bool) := dist (r i) (b j)
    d false false = d false true ∧ (∀ M, PairStable d M ↔ M = Equiv.refl Bool) ∧
      (∀ i, Forces d (Equiv.refl Bool) i none) ∧
      ∀ j, Forces (Function.swap d) (Equiv.refl Bool).symm j none := by
  intro r b d
  have unique (M : Bool ≃ Bool) : PairStable d M ↔ M = Equiv.refl Bool := by
    constructor
    · intro hs
      have fix : M true = true := by
        cases h : M true with
        | true => rfl
        | false =>
          have v : M.symm true = false := by
            cases e : M.symm true with
            | false => rfl
            | true => have eq := M.symm_apply_eq.mp e; simp [h] at eq
          have no := hs true true
          norm_num [h, v, d, r, b, Real.dist_eq] at no
      ext i; cases i
      · cases e : M false with
        | false => rfl
        | true => exact Bool.noConfusion (M.injective (e.trans fix.symm))
      · exact fix
    · rintro rfl i j; cases i <;> cases j <;> norm_num [d, r, b, Real.dist_eq]
  exact ⟨by norm_num [d, r, b, Real.dist_eq], unique, unique_partner_wins d _ unique⟩

end MathlibExtTest.GameTheory.Matching.DescendingPartners
