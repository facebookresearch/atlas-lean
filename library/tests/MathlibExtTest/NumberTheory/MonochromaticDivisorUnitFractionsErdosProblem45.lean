/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.MonochromaticDivisorUnitFractionsErdosProblem45
import MathlibExt.NumberTheory.CrootUnitFractions.DivisorHost
import MathlibExt.NumberTheory.CrootUnitFractions.FiberConcentration
import MathlibExt.NumberTheory.CrootUnitFractions.Regularization
import MathlibExt.NumberTheory.CrootUnitFractions.IntervalCore
import MathlibExt.NumberTheory.CrootUnitFractions.OutsidePair

/-!
# Tests for monochromatic unit fractions among divisors

A nonconstant coloring of the proper divisors of `12` admits `{2,3,6}`. The other examples
test pruning at a strict upper endpoint, passing to quotients, and a negative interval.
-/

open MathlibExt.NumberTheory.CrootUnitFractions

open MathlibExt.NumberTheory.MonochromaticDivisorUnitFractionsErdosProblem45Wanted in
example : ∃ n : ℕ, ∀ c : ℕ → Fin 3,
    ∃ D ⊆ n.divisors.filter (fun d ↦ 1 < d ∧ d < n),
      (∃ i : Fin 3, ∀ d ∈ D, c d = i) ∧ ∑ d ∈ D, (1 : ℚ) / d = 1 :=
  divisorColouringUnitFractionSum_holds 3 (by decide)

example : ∃ D ⊆ (12 : ℕ).divisors.filter (fun d ↦ 1 < d ∧ d < 12),
    (∃ i : Fin 2, ∀ d ∈ D, (if 4 ∣ d then (1 : Fin 2) else 0) = i) ∧
      ∑ d ∈ D, (1 : ℚ) / d = 1 := by
  have hhost := subset_proper_divisors_twice_lcm (S := {2, 3, 6}) (by decide)
  have hL : 2 * ({2, 3, 6} : Finset ℕ).lcm id = 12 := by decide +kernel
  rw [hL] at hhost
  exact ⟨{2, 3, 6}, hhost, ⟨0, by decide⟩, by norm_num⟩

example : ∃ E ⊆ ({2, 3, 6} : Finset ℕ), (3 / 4 - 1 / 2 : ℝ) ≤ ∑ n ∈ E, (n : ℝ)⁻¹ ∧
    (∑ n ∈ E, (n : ℝ)⁻¹) < 3 / 4 ∧
    ∀ p ∈ ({2} : Finset ℕ), (∃ n ∈ E, p ∣ n) → (1 / 8 : ℝ) ≤ ∑ n ∈ E with p ∣ n, (n : ℝ)⁻¹ := by
  apply exists_regular_subfamily_in_interval (b := fun _ ↦ (1 / 8 : ℝ))
  · norm_num
  · intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl | rfl <;> norm_num
  · norm_num
  · norm_num
  · norm_num

example : (1 : ℝ) + Real.log (8 / 15) ≤
    Real.exp 1 * ∑ p ∈ ({2, 3, 5} : Finset ℕ), (p : ℝ)⁻¹ := by
  conv_lhs => rw [← Nat.cast_one (R := ℝ)]
  apply card_add_log_fiber_mass_le (H := {6, 10}) (m := 2) (k := 1)
  · norm_num
  · norm_num
  · decide +kernel
  · decide
  · decide +kernel
  · decide +kernel

example : ∃ w ∈ ({-31, -30, -29} : Finset ℤ), (3 : ℤ) ∣ w ∧
    ∀ n ∈ ({6, 15} : Finset ℕ), (n : ℤ) ∣ w := by
  apply common_multiple_in_short_window (m := 3) <;> decide

example : primeSupportAt {2, 3, 5} 0 ∩ primeSupportAt {2, 3, 5} (-6) = {2, 3} := by
  decide +kernel

example : ∃ B ≥ 1000, ∃ F : Finset ℕ, (∀ n ∈ F, Squarefree n) ∧ 18 < ∑ n ∈ F, (n : ℝ)⁻¹ := by
  obtain ⟨B, hB, F, hF, hmass⟩ := exists_admissible_family_of_mass_gt 18 1000
  exact ⟨B, hB, F, fun n hn ↦ (hF n hn).1, hmass⟩

example : ∃ B ≥ 1000, ∃ D : Finset ℕ, (∀ n ∈ D, Squarefree n) ∧ IsIntervalCore B D := by
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp eventually_exists_interval_core
  obtain ⟨B, hB, F, hF, hmass⟩ := exists_admissible_family_of_mass_gt 6 (max 1000 T)
  obtain ⟨D, hD, hc⟩ := hT B ((le_max_right _ _).trans hB) F hF hmass
  exact ⟨B, (le_max_left _ _).trans hB, D, fun n hn ↦ (hF n (hD hn)).1, hc⟩
