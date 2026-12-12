/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Order.Fin.ClampedUntil

/-! # Boundary cases for clamped until -/

-- An immediate witness needs no guard, even on the singleton interval.
example : ∃ t : ℕ, Fin.clamp (0 + t) 0 = 0 ∧ ∀ u < t, False := by
  exact ⟨0, rfl, by omega⟩

-- Spending arbitrarily long on the final position cannot rescue a failed earlier guard.
example : ¬ ∃ t : ℕ, Fin.clamp (0 + t) 2 = 2 ∧ ∀ u < t, Fin.clamp (0 + u) 2 ≠ 1 := by
  intro h
  obtain ⟨j, _, hj, hk⟩ := (Fin.exists_clamp_until_iff (0 : Fin 3) (· ≠ 1) (· = 2)).mp h
  subst j
  exact hk 1 (by decide) (by decide) rfl
