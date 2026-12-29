/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ElevenAdicFibersOfConradRecurrence

open MetaMathlibExt Finset

example (a : ℕ → ℤ) (h₀ : a 0 = 1) (h₁ : a 1 = 1)
    (h : ∀ n, a (n + 2) = 2 * a (n + 1) - 3 * a n) :
    ((range (5 * 11 ^ 4)).filter (fun n ↦ (11 : ℤ) ^ 4 ∣ a n + 241)).card = 253 := by
  obtain ⟨_, _, _, _, _, _, H⟩ :=
    all_eleven_adic_congruence_fibers_of_the_conrad_recurrence_at_minus_241 a h₀ h₁ h
  exact (H 1).1

example (a : ℕ → ℤ) (h₀ : a 0 = 1) (h₁ : a 1 = 1)
    (h : ∀ n, a (n + 2) = 2 * a (n + 1) - 3 * a n) (n : ℕ)
    (hn : (11 : ℤ) ^ 3 ∣ a n + 241) : n % 5 ≤ 1 := by
  obtain ⟨_, _, _, _, _, _, H⟩ :=
    all_eleven_adic_congruence_fibers_of_the_conrad_recurrence_at_minus_241 a h₀ h₁ h
  rcases ((H 0).2 n).mp hn with ⟨e, _⟩ | ⟨e, _⟩ <;> omega
