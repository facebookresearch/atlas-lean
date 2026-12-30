/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Digits.NearRepdigitPerfectPowers

open MetaMathlibExt

-- Cubes need both exceptions. Fixing the repeated digit to zero is permitted.
example : Set.Finite {y : ℕ | (∃ x : ℕ, y = x ^ 3) ∧ 0 ∈ Nat.digits 10 y ∧
    (List.filter (fun a ↦ a != 0) (Nat.digits 10 y)).length = 1 ∧
    (∀ n : ℕ, y ≠ 10 ^ (3 * n)) ∧ ∀ n : ℕ, y ≠ 8 * 10 ^ (3 * n)} := by
  apply (finite_near_repdigit_perfect_powers 3 le_rfl).subset
  rintro y ⟨hx, hm, hf, h₁, h₂⟩
  refine ⟨hx, ⟨0, by decide, hm, hf⟩, ?_⟩
  rintro (⟨n, hn⟩ | ⟨_, n, hn⟩)
  · exact h₁ n hn
  · exact h₂ n hn

-- Fourth powers have just the power-of-ten exception.
example : Set.Finite {y : ℕ | (∃ x : ℕ, y = x ^ 4) ∧
    (∃ c : ℕ, c < 10 ∧ c ∈ Nat.digits 10 y ∧
      (List.filter (fun a ↦ a != c) (Nat.digits 10 y)).length = 1) ∧
    ¬ ∃ n : ℕ, y = 10 ^ (4 * n)} := by
  simpa using finite_near_repdigit_perfect_powers 4 (by decide)
