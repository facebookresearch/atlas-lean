/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.DistinctFrobeniusPowerTracesAtSevenForTheRealQuadraticMaassExample

import Mathlib

open Real

example :
    let u := 1 + √2
    let z := Complex.exp ((π / log u * log |(3 + √2) / (3 - √2)| : ℝ) * Complex.I)
    (Set.range (fun m : ℕ ↦ z ^ m + (z⁻¹) ^ m)).Infinite ∧
      z ^ 7 + (z⁻¹) ^ 7 ≠ z ^ 14 + (z⁻¹) ^ 14 := by
  intro u z
  obtain ⟨_, _, _, _, inj, inf⟩ :=
    MetaMathlibExt.distinct_frobenius_power_traces_at_seven_for_the_real_quadratic_maass_example
  exact ⟨inf, fun eq ↦ (by decide : (7 : ℕ) ≠ 14) (inj eq)⟩
