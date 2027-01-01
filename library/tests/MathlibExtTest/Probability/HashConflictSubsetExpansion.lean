/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.HashConflictSubsetExpansion
import Mathlib.Tactic

/-! # Exact graph-constrained hash counts

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.2–3.5.3, Definition 3.21, p. 64 and static dictionary example, p. 67. Vadhan applies a union bound for a collision-free static dictionary. The exact formula for a prescribed conflict graph and its component count are derived here. -/

open MathlibExt.Probability.HashConflictSubsetExpansion Finset
namespace HashConflictSubsetExpansionTest
-- A path on three keys with two buckets has two proper assignments. Closing it to a
-- triangle removes both. The collision events are not jointly independent.
example : #{h : Fin 3 → Bool | h 0 ≠ h 1 ∧ h 1 ≠ h 2} = 2 ∧
    #{h : Fin 3 → Bool | h 0 ≠ h 1 ∧ h 1 ≠ h 2 ∧ h 2 ≠ h 0} = 0 := by decide +kernel

-- A single loop is an impossible constraint, so the alternating sum from `avoid` vanishes.
example : (∑ T ∈ ({()} : Finset Unit).powerset, (-1 : ℤ) ^ T.card *
    (Fintype.card Bool) ^ Nat.card (Components (fun _ => false) (fun _ => false) T)) = 0 := by
  rw [← avoid]
  simp
end HashConflictSubsetExpansionTest
