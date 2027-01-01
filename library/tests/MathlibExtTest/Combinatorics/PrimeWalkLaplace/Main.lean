/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.PrimeWalkLaplace.Main

/-!
# The named conjecture and its boundary cases
-/

open MathlibExt.Combinatorics.PrimeTwoAccessibilityWanted

example : conjecture := conjecture_holds

example (c : ℕ → Fin 2) : ∃ x : Fin 0 → ℕ, IsMonochromatic c x ∧
    IsSDiffSequence {n | Nat.Prime n} x := conjecture_holds c 0 (by decide)

example (c : ℕ → Fin 2) : ∃ a p : ℕ, Nat.Prime p ∧ c a = c (a + p) := by
  obtain ⟨x, hc, hs⟩ := conjecture_holds c 2 (by decide)
  obtain ⟨p, hp, he⟩ := hs 0 (by decide)
  refine ⟨x 0, p, hp, ?_⟩
  exact (hc 0 1).trans (congrArg c he)
