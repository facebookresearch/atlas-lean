/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.ShallowCoinElimination
import Mathlib.Tactic

/-! # Coin restrictions with four different bad inputs

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, §7.8, Problem 7.5(4), p. 272. These finite counts and the explicit
mismatch circuit are tests for the construction here; they are not examples in the exercise.
-/

open ShallowCoinElimination Finset

private def mismatch (j : Fin 2) (b : Bool) : Net (Fin 2 ⊕ Fin 2) Unit :=
  .series (.bank Bool fun t =>
    let input : Net (Fin 2 ⊕ Fin 2) Unit := .wire fun _ => .inr (if t then .inr j else .inl j)
    if t = b then input else input.series .neg) (.andGate Bool)

private def compare : Net (Fin 2 ⊕ Fin 2) Unit :=
  .series (.bank (Fin 2 × Bool) fun j => mismatch j.1 j.2) (.orGate _)

private def tapes : Fin 3 → Fin 2 → Bool := ![![false, false], ![false, true], ![true, false]]

-- The target is true. Each input is accepted on 3 of 4 tapes; each fixed single tape is
-- wrong at a different input. The three-tape circuit, with distinct tapes fixed globally,
-- accepts all four inputs.
example : (∀ x : Fin 2 → Bool, #{t | compare.run (Sum.elim x t) () = true} = 3) ∧
    (∀ t : Fin 2 → Bool, ∃ x : Fin 2 → Bool, compare.run (Sum.elim x t) () = false) ∧
    (∀ x : Fin 2 → Bool, (fixed compare tapes).run x () = true) := by decide

-- Four two-literal terms give nine base gates in three layers. Three copies feed the three
-- pair-ANDs and the output OR, not three separate copies per pair.
example : compare.size = 9 ∧ compare.depth = 3 ∧ (fixed compare tapes).size = 31 ∧
    (fixed compare tapes).depth = 5 := by decide

-- If half the votes are true, the monotone DNF has no satisfied strict-majority term.
example : (majority 4).run ![true, false, true, false] () = false ∧
    (majority 0).run Fin.elim0 () = false := by decide
