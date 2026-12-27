/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.BlackBoxCoinFixing
import Mathlib.Tactic

/-! # Shared coins and two successive test invocations

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, §7.7.1, pp. 261–262. The examples below test the fixed-advice
quantifiers and concrete gate model; they are not examples from the source.
-/

open BlackBoxCoinFixing Finset

private def predict (x c : Fin 3) : Bool := decide (x ≠ c)

-- Each input has exactly two good coins and no single coin is good on all inputs.
example : (∀ x, #{c | predict x c = true} = 2) ∧
    (∀ c, ∃ x, predict x c = false) ∧ (∀ x, vote (predict x) = true) := by decide

-- Choosing advice after seeing the input is strictly weaker than the required quantifier order.
private def accepts (x z r : Fin 3) : Bool := decide (x = z) && predict x r

example : (∀ x, ∃ z, 2 ≤ #{r | accepts x z r = true}) ∧
    ¬(∃ z, ∀ x, 2 ≤ #{r | accepts x z r = true}) := by decide

-- The uniform-count argument certifies a common roster without being supplied this witness.
example : ∃ r : Fin 20 → Fin 3, ∀ x, vote (fun i => predict x (r i)) = true :=
  common_roster (m := 10) predict (fun _ => true) (by decide) (by decide)

private def negateTest : Net 1 Empty (Fin 1) Unit :=
  .seq (.wire fun _ => .inr 0) .nand

private def twice : Net 1 Unit (Unit ⊕ Unit ⊕ Unit) Unit :=
  .seq (.wire fun _ => .inr (.inl ()))
    (.seq (.ask ()) (.seq (.wire fun _ => .inr ()) (.ask ())))

-- The address of the second call is the first answer. Three copies cost six NANDs and one vote.
example (z : Unit → Bool) (r : Fin 3 → Unit → Bool) :
    (twice.fixed negateTest z r).cost Empty.elim = 7 ∧
    ∀ x : Unit → Bool, (twice.fixed negateTest z r).run Empty.elim x () = x () := by
  constructor
  · rfl
  · intro x
    cases hx : x () <;> simp [Net.fixed, Net.inline, Net.run, twice, negateTest, hx, vote]

-- Equality to the distinguishing threshold does not trigger the reconstruction hypothesis.
example : gap (fun _ : Unit => fun _ : Fin 1 => true) (fun y => y 0) = 1 / 2 := by
  have h : #{y : Fin 1 → Bool | y 0 = true} = 1 := by decide
  norm_num [gap, h]
