/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.BoundedTernary.SplitPrimes
import Mathlib.Tactic.FinCases

open MathlibExt.NumberTheory.BoundedTernary

-- Since 2 is not a square modulo 3, the coefficient at 3 must vanish.
example : ∃ ψ : SignCharacter, ψ.χ.IsPrimitive ∧ ψ.q ≤ 8 ∧ ψ.coeff 3 = 0 := by
  have h : ¬SplitIndex 2 3 := by
    intro h
    have hp : Odd (Nat.factorization 3 3) := by
      rw [Nat.Prime.factorization_self Nat.prime_three]
      exact ⟨0, rfl⟩
    obtain ⟨r, hr⟩ := h 3 Nat.prime_three (by decide) hp
    fin_cases r <;> revert hr <;> decide
  rcases exists_split_character (by decide : 0 < 2) with ha | ⟨ψ, hp, hq, he⟩
  · exact (h (ha 3)).elim
  · exact ⟨ψ, hp, hq, by by_contra hh; exact h (he 3 (by decide) hh)⟩
