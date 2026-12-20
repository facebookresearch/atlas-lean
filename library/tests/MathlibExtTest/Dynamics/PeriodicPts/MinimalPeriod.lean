/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.Dynamics.PeriodicPts.MinimalPeriod

open Function

private def cycle3 (x : Fin 3) : Fin 3 := x + 1

-- The third iterate returns to zero, and neither of the first two does.
example : minimalPeriod cycle3 0 = 3 := by
  refine (minimalPeriod_eq_iff (by decide : 0 < 3)).mpr ⟨rfl, ?_⟩
  intro n hn hlt
  have hn' : n = 1 ∨ n = 2 := by omega
  rcases hn' with rfl | rfl <;> decide

-- The smallest positive period permits a fixed point.
example : minimalPeriod (fun _ : Bool => true) true = 1 := by
  refine (minimalPeriod_eq_iff (by decide : 0 < 1)).mpr ⟨rfl, ?_⟩
  intro n hn hlt
  omega

-- The fourth iterate returns, and the second already does.
example : IsPeriodicPt Bool.not 4 true ∧ minimalPeriod Bool.not true = 2 ∧
    minimalPeriod Bool.not true ≠ 4 := by
  refine ⟨rfl, ?_, ?_⟩
  · refine (minimalPeriod_eq_iff (by decide : 0 < 2)).mpr ⟨rfl, ?_⟩
    intro n hn hlt
    have hn' : n = 1 := by omega
    subst n
    decide
  · intro h
    exact ((minimalPeriod_eq_iff (by decide : 0 < 4)).mp h).2 2 (by decide) (by decide) rfl

-- At zero the right side holds for a fixed point of period one.
example : ¬ (minimalPeriod (id : Bool → Bool) true = 0 ↔
    IsPeriodicPt id 0 true ∧ ∀ n : ℕ, 0 < n → n < 0 → ¬ IsPeriodicPt id n true) := by
  intro h
  have hz := h.mpr ⟨rfl, fun n _ hn => (Nat.not_lt_zero n hn).elim⟩
  simp at hz
