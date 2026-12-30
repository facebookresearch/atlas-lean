/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PartitionCongruences.NewtonRecurrence

/-!
# A recurrence with two opposite roots
-/

open MathlibExt.PartitionCongruences UpperHalfPlane

local instance prime2 : Fact (Nat.Prime 2) := ⟨by decide⟩

example (F : ℕ → ℍ → ℂ) (v : Fin 2 → ℍ → ℂ)
    (h : ∀ n, n < 2 → Weighted 2 F (∑ i, v i * ((-1 : ℍ → ℂ) ^ i.val) ^ n)) :
    Weighted 2 F (∑ i, v i * ((-1 : ℍ → ℂ) ^ i.val) ^ 6) := by
  apply power_recurrence (u := fun i : Fin 2 ↦ (-1 : ℍ → ℂ) ^ i.val) _ h
  intro j hj hk
  interval_cases j
  · exact ⟨0, zero_mem _, by simp [Fin.sum_univ_two]⟩
  · refine ⟨1, one_mem _, ?_⟩
    funext z
    norm_num [Fin.sum_univ_two]
