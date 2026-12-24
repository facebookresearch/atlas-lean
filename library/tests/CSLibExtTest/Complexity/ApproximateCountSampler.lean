/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.ApproximateCountSampler
import Mathlib.Tactic

/-! # Exact and biased draws on an unbalanced DNF trie

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, §7.8, Problem 7.4(2), pp. 270–271, concerns approximate counting.
The DNF, prefix estimates, and probability calculations below test the sampling result here.
-/

open ApproximateCountSampler

private def V := accepts [[(0, true)], [(1, true)], [(0, true)], [(2, false), (2, true)]]
private def est (k : ℕ) (p : List Bool) := if k = 2 ∧ p = [false] then 1 else count V k p
private def factor (k : ℕ) : ℚ := if k = 2 then 2 else 1

-- Six assignments, despite four (overlapping, repeated or inconsistent) terms.
example : count V 3 [] = 6 ∧ count V 2 [false] = 2 ∧ count V 2 [true] = 4 ∧
    count V 1 [false, false] = 0 := by decide

example : Accurate 3 V est factor := by
  intro k _ p _
  by_cases h : k = 2 ∧ p = [false]
  · obtain ⟨rfl, rfl⟩ := h
    decide +kernel
  · by_cases hk : k = 2
    · have hp : p ≠ [false] := fun e ↦ h ⟨hk,e⟩
      simp [est,factor,hk,hp]; linarith [Nat.cast_nonneg (α := ℚ) (count V 2 p)]
    · simp [est,factor,hk]

-- Exhaustively compare every leaf: underestimating one child changes which branch is chosen,
-- but it cannot make a false assignment reachable. Exact counts give 1/6 on every model.
example : ∀ z : Fin 3 → Bool, let w := List.ofFn z
    (sample V est 3 []).prob (fun a => a == some w) =
        (if V w then if z 0 then 1 / 5 else 1 / 10 else 0) ∧
      (sample V (count V) 3 []).prob (fun a => a == some w) = (if V w then 1 / 6 else 0) := by
  decide +kernel

-- The two possible extreme ranks reach different satisfying words. The empty DNF rejects
-- before asking for a random rank, at an internal node whose children both have count zero.
example : (sample V est 3 []).run (fun _ _ h => ⟨0, h⟩) 0 = some [false, true, false] ∧
    (sample V est 3 []).run (fun _ n h => ⟨n - 1, by omega⟩) 0 = some [true, true, true] ∧
    (sample (accepts []) (count (accepts [])) 3 []).run (fun _ _ h => ⟨0, h⟩) 0 = none := by
  decide +kernel
