/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.NumberTheory.AmicablePairs
import MathlibExt.NumberTheory.ThabitIbnQurra

open MathlibExt.NumberTheory
open scoped ENNReal

private lemma example_pair : {220, 284} ∈ amicablePairs := by
  have h := MetaMathlibExt.thabit_ibn_qurra 2 11 5 71 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨220, 284, rfl, by decide, by decide, by decide, h.2⟩

example : {284, 220} ∈ amicablePairs := by rw [Finset.pair_comm]; exact example_pair

example : 284 ∈ amicableNumbers :=
  mem_amicableNumbers_iff.mpr ⟨220, Finset.pair_comm 220 284 ▸ example_pair⟩

example : amicablePairWeight {220, 284} = (220 : ℝ≥0∞)⁻¹ + (284 : ℝ≥0∞)⁻¹ := by
  simpa using amicablePairWeight_pair example_pair

example : ArithmeticFunction.sigma 1 284 - 284 = 220 := by
  have h : {284, 220} ∈ amicablePairs := Finset.pair_comm 220 284 ▸ example_pair
  exact ((amicable_partner_iff (mem_amicableNumbers_iff.mpr ⟨220, h⟩)).mp h).symm

example : 1 ∉ amicableNumbers := amicable_exclusions.2.1

example : 6 ∉ amicableNumbers := amicable_exclusions.2.2 6 (by decide)

example : (∑' U : (∅ : Set (Finset ℕ)), amicablePairWeight U) = 0 := by simp
