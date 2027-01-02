/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Greedy.CanonicalCoinSystems
import Mathlib.Tactic

/-! # Tests for the window of the smallest counterexample to greedy change-making

The coins $1, 3, 4$: greedy pays $6$ with three coins, $4 + 1 + 1$, while $3 + 3$ uses two, and the
window $5 < x < 7$ shows that greedy is optimal on every amount below $6$.

Every hypothesis of the theorems is proved for these examples. -/

namespace CSLibExtTest.Algorithms.Lean.CanonicalCoinSystems

open Cslib.Algorithms.Lean.CanonicalCoinSystems Finset

-- the coins `1, 3, 4`
private def c : ℕ → ℕ := fun i => if i = 0 then 1 else if i = 1 then 3 else 4

private lemma c_mono : StrictMonoOn c (Set.Iio 3) := by
  intro i hi j hj hij
  simp only [Set.mem_Iio] at hi hj
  interval_cases i <;> interval_cases j <;> simp_all [c]

/-- Greedy pays $6$ with three coins, while $3 + 3$ uses two. -/
example : greedy c 3 6 = 3 ∧ IsCounterexample c 3 6 := by
  refine ⟨by decide, fun i => if i = 1 then 2 else 0, by decide, by decide⟩

/-- Greedy is optimal on every amount below $6$. -/
example : ∀ y < 6, ¬ IsCounterexample c 3 y := by
  classical
  intro y hy hcy
  have hex : ∃ x, IsCounterexample c 3 x := ⟨y, hcy⟩
  have hb := lt_and_lt_of_isCounterexample (le_refl 3) rfl c_mono (Nat.find_spec hex)
    fun z hz => Nat.find_min hex hz
  have hle : Nat.find hex ≤ y := Nat.find_min' hex hcy
  have h2 : c 2 + 1 = 5 := rfl
  have h1 : c (3 - 2) + c (3 - 1) = 7 := rfl
  rw [h2] at hb
  have := hb.2
  rw [h1] at this
  omega

end CSLibExtTest.Algorithms.Lean.CanonicalCoinSystems
