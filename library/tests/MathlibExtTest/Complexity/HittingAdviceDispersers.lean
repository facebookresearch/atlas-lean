/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.HittingAdviceDispersers
import Mathlib.Tactic

/-! # A tight two-slot example and the strict density boundary

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, §7.8, Problem 7.8(4), p. 274. These examples test the chosen endpoint
conventions; their generator and advice decoder are not examples in the exercise.
-/

open HittingAdviceDispersers Finset

-- The single seed reveals only coordinate zero of a two-bit truth table.
private def G (f : Fin 2 → Bool) (_ : Fin 1) : Fin 2 := if f 0 then 1 else 0
private def one (y : Fin 2) : Bool := decide (y = 1)

private theorem cap : Reconstructs G 2 0 := by
  apply (capacity_iff ..).2
  intro T hd
  unfold HittingAdviceDispersers.Dense at hd
  rw [zero_mul] at hd
  have h : 0 < #{y | T y = true} := by exact_mod_cast hd
  exact (by decide : ∀ T : Fin 2 → Bool, 0 < #{y | T y = true} → (missed G T).card ≤ 2) T h

example : needed G 0 = 2 ∧ Flat G 3 0 ∧ ¬ Flat G 2 0 := by
  have dense : Dense 0 one := by
    norm_num [HittingAdviceDispersers.Dense, show #{y | one y = true} = 1 by decide]
  have fail : ¬ Reconstructs G 1 0 := fun h => by
    have := (capacity_iff ..).1 h one dense
    rw [show (missed G one).card = 2 by decide] at this
    omega
  have hi := (optimal ..).1 cap
  have lo := mt (optimal G 0 1).2 fail
  exact ⟨by omega, (disperser_iff ..).1 cap, mt (disperser_iff ..).2 fail⟩

-- Both missed functions are recovered by the *same* decoder; its two advice ranks distinguish
-- the unused truth bit, and each cache has two oracle answers.
example : ∀ z : Fin 2, (recover G one z).2 = 2 ∧ (recover G one z).1 0 = false ∧
    (recover G one z).1 1 = decide (z = 1) := by decide

-- At density exactly 1/2, a singleton misses two tables but is not a strict test. All genuinely
-- dense tests here hit every generator row, so an empty advice type is sufficient.
example : ¬ Dense (1 / 2) one ∧ Reconstructs G 0 (1 / 2) := by
  constructor
  · norm_num [HittingAdviceDispersers.Dense, show #{y | one y = true} = 1 by decide]
  · apply (capacity_iff ..).2
    intro T hT
    unfold HittingAdviceDispersers.Dense at hT
    norm_num at hT
    have hh : 1 < #{y | T y = true} := by exact_mod_cast hT
    exact (by decide : ∀ T : Fin 2 → Bool, 1 < #{y | T y = true} → (missed G T).card ≤ 0) T hh

-- Fair-coin guesses would reconstruct every table if 'strictly above 1/2' were weakened to
-- 'at least 1/2', with no advice dependence whatsoever.
example : ∀ (f : Fin 2 → Bool) (x : Fin 2), 2 * #{r : Bool | r = f x} = Fintype.card Bool :=
  by decide
