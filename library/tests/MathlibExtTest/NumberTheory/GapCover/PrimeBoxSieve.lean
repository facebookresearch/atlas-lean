/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GapCover.PrimeBoxSieve
import Mathlib.Tactic

open Finset MathlibExt.NumberTheory.GapCover

example : exactEnergy 0 {2, 3} = 0 := by simp [exactEnergy]

-- Take both prime sets equal, including the possibility that they are empty.
example : ∃ b : ℕ, ∀ (z N : ℕ) (P : Finset ℕ), 6 ≤ z → z ^ 4 ≤ N →
    P ⊆ range N → (∀ p ∈ P, Nat.Prime p ∧ z < p) →
    ∑ f ∈ Ioc b z, exactEnergy f P / Real.sqrt f ≤
      N * (P.card : ℝ) / Real.log (z + 1 : ℝ) := by
  obtain ⟨b, hb⟩ := ratio_energy_tail 1 zero_lt_one
  refine ⟨b, fun z N P hz hN hP hp => ?_⟩
  have h := hb z N N (Ioc b z) P P hz hN hN (fun _ hf => mem_Ioc.mp hf) hP hP hp hp
  have hl : 0 < Real.log (z + 1 : ℝ) :=
    Real.log_pos (lt_add_of_pos_left _ (Nat.cast_pos.mpr (by omega)))
  simp only [one_mul, Real.mul_self_sqrt (exactEnergy_nonneg _ _),
    Real.mul_self_sqrt (show 0 ≤ N * (P.card : ℝ) / Real.log (z + 1 : ℝ) by positivity)] at h
  exact h
