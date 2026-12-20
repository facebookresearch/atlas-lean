/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.PopulationGenetics.AutotetraploidEquilibrium

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Tests for approach to random-mating equilibrium in an autotetraploid population

Concrete non-degenerate instance with initial gametes `x 0 = 1/2`, `y 0 = 1/4`,
`z 0 = 0`, so `p = 3/4`, `t 0 = 1/16` and allele ratio `u = 3`. The sequences
follow the closed forms `p^2 - (1/3)^n t 0`, `p(1-p) + (1/3)^n t 0`,
`(1-p)^2 - (1/3)^n t 0`; they satisfy nonnegativity, normalization and pooling,
and the main theorem gives the zygote frequencies at `n = 0`, the first-generation
updates, the decay `t 1 = t 0 / 3`, the `p`-closed forms at generation one, the
allele sums `3/4` and `1/4`, the limits `9/16, 3/16, 1/16`, and the `u = 3`
reparameterization. The disequilibrium is nonzero, so none of the conclusions hold
trivially.
-/

@[expose] public section

open Filter
open scoped BigOperators

namespace DomainsTest.Biology.AutotetraploidEquilibrium

open WantedExt.Biology.AutotetraploidEquilibriumWanted

/-- Test gamete frequency `x`: `9/16 - (1/3)^n / 16`, so `x 0 = 1/2`. -/
noncomputable def xTest : ℕ → ℝ := fun n => 9/16 - (1/3 : ℝ)^n * (1/16)

/-- Test gamete frequency `y`: `3/16 + (1/3)^n / 16`, so `y 0 = 1/4`. -/
noncomputable def yTest : ℕ → ℝ := fun n => 3/16 + (1/3 : ℝ)^n * (1/16)

/-- Test gamete frequency `z`: `1/16 - (1/3)^n / 16`, so `z 0 = 0`. -/
noncomputable def zTest : ℕ → ℝ := fun n => 1/16 - (1/3 : ℝ)^n * (1/16)

/-- Test disequilibrium `(yTest n)^2 - xTest n * zTest n`. -/
noncomputable def tTest : ℕ → ℝ := fun n => (yTest n)^2 - xTest n * zTest n

theorem xTest_zero : xTest 0 = 1/2 := by
  norm_num [xTest]

theorem yTest_zero : yTest 0 = 1/4 := by
  norm_num [yTest]

theorem zTest_zero : zTest 0 = 0 := by
  norm_num [zTest]

theorem tTest_zero : tTest 0 = 1/16 := by
  simp only [tTest, xTest_zero, yTest_zero, zTest_zero]
  norm_num

theorem h_nonneg_test : ∀ n : ℕ, 0 ≤ xTest n ∧ 0 ≤ yTest n ∧ 0 ≤ zTest n := by
  intro n
  have hnn : 0 ≤ (1/3 : ℝ)^n := pow_nonneg (by norm_num) n
  have hle : (1/3 : ℝ)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hx : 0 ≤ xTest n := by
    simp only [xTest]
    have hmul : (1/3 : ℝ)^n * (1/16) ≤ 9/16 := by
      calc (1/3 : ℝ)^n * (1/16) ≤ 1 * (1/16) := by
            apply mul_le_mul_of_nonneg_right hle (by norm_num)
        _ = 9/16 - 8/16 := by norm_num
        _ ≤ 9/16 := by norm_num
    linarith
  have hy : 0 ≤ yTest n := by
    simp only [yTest]
    have hpos : 0 ≤ (1/3 : ℝ)^n * (1/16) := mul_nonneg hnn (by norm_num)
    linarith
  have hz : 0 ≤ zTest n := by
    simp only [zTest]
    have hmul : (1/3 : ℝ)^n * (1/16) ≤ 1/16 := by
      calc (1/3 : ℝ)^n * (1/16) ≤ 1 * (1/16) := by
            apply mul_le_mul_of_nonneg_right hle (by norm_num)
        _ = 1/16 := by norm_num
    linarith
  exact ⟨hx, hy, hz⟩

theorem h_normalized_test : ∀ n : ℕ, xTest n + 2 * yTest n + zTest n = 1 := by
  intro n
  simp only [xTest, yTest, zTest]
  ring

theorem ht_closed_test : ∀ n : ℕ, tTest n = (1/3 : ℝ)^n * (1/16) := by
  intro n
  simp only [tTest, xTest, yTest, zTest]
  ring

theorem hx_upd_test : xTest 1 = 13/24 ∧ yTest 1 = 5/24 ∧ zTest 1 = 1/24 := by
  have h1 : (1/3 : ℝ)^(1 : ℕ) = 1/3 := by norm_num
  simp only [xTest, yTest, zTest, h1]
  norm_num

theorem h_pool_test : ∀ (n : ℕ) (j : Fin 3),
    ![xTest (n + 1), 2 * yTest (n + 1), zTest (n + 1)] j =
      ∑ k : Fin 5, zygoteFrequencies (xTest n) (yTest n) (zTest n) k * segregation k j := by
  intro n j
  have hx_upd : xTest (n+1) = xTest n + (2/3 : ℝ) * tTest n := by
    rw [ht_closed_test n]
    simp only [xTest]
    rw [pow_succ]
    ring
  have hy_upd : yTest (n+1) = yTest n - (2/3 : ℝ) * tTest n := by
    rw [ht_closed_test n]
    simp only [yTest]
    rw [pow_succ]
    ring
  have hz_upd : zTest (n+1) = zTest n + (2/3 : ℝ) * tTest n := by
    rw [ht_closed_test n]
    simp only [zTest]
    rw [pow_succ]
    ring
  have hx_ex : xTest (n+1) = xTest n + (2/3 : ℝ) * ((yTest n)^2 - xTest n * zTest n) := by
    simpa [tTest] using hx_upd
  have hy_ex : yTest (n+1) = yTest n - (2/3 : ℝ) * ((yTest n)^2 - xTest n * zTest n) := by
    simpa [tTest] using hy_upd
  have hz_ex : zTest (n+1) = zTest n + (2/3 : ℝ) * ((yTest n)^2 - xTest n * zTest n) := by
    simpa [tTest] using hz_upd
  have hZ : zygoteFrequencies (xTest n) (yTest n) (zTest n) =
      ![(xTest n) ^ 2, 4 * xTest n * yTest n,
        4 * (yTest n) ^ 2 + 2 * xTest n * zTest n,
        4 * yTest n * zTest n, (zTest n) ^ 2] := by
    funext k
    fin_cases k <;> simp [zygoteFrequencies, Fin.sum_univ_three] <;> ring
  fin_cases j
  · simp [Fin.sum_univ_five, hZ, segregation]
    linear_combination hx_ex - xTest n * h_normalized_test n
  · simp [Fin.sum_univ_five, hZ, segregation]
    linear_combination 2 * hy_ex - 2 * yTest n * h_normalized_test n
  · simp [Fin.sum_univ_five, hZ, segregation]
    linear_combination hz_ex - zTest n * h_normalized_test n

/-- Zygote frequencies at generation zero are `1/4, 1/2, 1/4, 0, 0`. -/
theorem test_zygote_zero :
    zygoteFrequencies (xTest 0) (yTest 0) (zTest 0) = ![1/4, 1/2, 1/4, 0, 0] := by
  have hmain := autotetraploid_equilibrium xTest yTest zTest h_nonneg_test
    h_normalized_test h_pool_test
  obtain ⟨hall, _, _, _, _⟩ := hmain
  have h0 := (hall 0).1
  simp only [xTest_zero, yTest_zero, zTest_zero] at h0 ⊢
  norm_num at h0
  exact h0

/-- First-generation gametes from the update formulas. -/
theorem test_updates : xTest 1 = 13/24 ∧ yTest 1 = 5/24 ∧ zTest 1 = 1/24 := by
  have hmain := autotetraploid_equilibrium xTest yTest zTest h_nonneg_test
    h_normalized_test h_pool_test
  obtain ⟨hall, _, _, _, _⟩ := hmain
  have hx := (hall 0).2.1
  have hy := (hall 0).2.2.1
  have hz := (hall 0).2.2.2.1
  simp only [xTest_zero, yTest_zero, zTest_zero] at hx hy hz
  norm_num at hx hy hz
  exact ⟨hx, hy, hz⟩

/-- Disequilibrium decays by `1/3`: `t 1 = 1/48`. -/
theorem test_decay : tTest 1 = 1/48 := by
  have hmain := autotetraploid_equilibrium xTest yTest zTest h_nonneg_test
    h_normalized_test h_pool_test
  obtain ⟨hall, _, _, _, _⟩ := hmain
  have h := (hall 0).2.2.2.2.1
  have ht0 : (yTest 0)^2 - xTest 0 * zTest 0 = 1/16 := by
    simpa only [tTest] using tTest_zero
  simp only [tTest, ht0] at h ⊢
  norm_num at h
  exact h

/-- Closed forms in `p = 3/4` at generation one. -/
theorem test_p_closed :
    xTest 1 = (3/4 : ℝ)^2 - (1/3 : ℝ)^(1 : ℕ) * (1/16) ∧
    yTest 1 = (3/4 : ℝ) * (1 - 3/4) + (1/3 : ℝ)^(1 : ℕ) * (1/16) ∧
    zTest 1 = (1 - 3/4 : ℝ)^2 - (1/3 : ℝ)^(1 : ℕ) * (1/16) := by
  have hmain := autotetraploid_equilibrium xTest yTest zTest h_nonneg_test
    h_normalized_test h_pool_test
  obtain ⟨hall, _, _, _, _⟩ := hmain
  have hx := (hall 1).2.2.2.2.2.2.2.2.2.1
  have hy := (hall 1).2.2.2.2.2.2.2.2.2.2.1
  have hz := (hall 1).2.2.2.2.2.2.2.2.2.2.2
  have hp : xTest 0 + yTest 0 = 3/4 := by
    rw [xTest_zero, yTest_zero]
    norm_num
  have ht0 : (yTest 0)^2 - xTest 0 * zTest 0 = 1/16 := by
    simpa only [tTest] using tTest_zero
  simp only [hp, ht0] at hx hy hz
  exact ⟨hx, hy, hz⟩

/-- Allele frequencies are constant at `3/4` and `1/4`. -/
theorem test_allele_sums : ∀ n : ℕ, xTest n + yTest n = 3/4 ∧ yTest n + zTest n = 1/4 := by
  intro n
  have hmain := autotetraploid_equilibrium xTest yTest zTest h_nonneg_test
    h_normalized_test h_pool_test
  obtain ⟨hall, _, _, _, _⟩ := hmain
  have hxy := (hall n).2.2.2.2.2.2.1
  have hyz := (hall n).2.2.2.2.2.2.2.1
  simp only [xTest_zero, yTest_zero, zTest_zero] at hxy hyz
  norm_num at hxy hyz
  exact ⟨hxy, hyz⟩

/-- Gamete frequencies converge to `9/16, 3/16, 1/16`. -/
theorem test_limits :
    Filter.Tendsto xTest atTop (nhds (9/16 : ℝ)) ∧
    Filter.Tendsto yTest atTop (nhds (3/16 : ℝ)) ∧
    Filter.Tendsto zTest atTop (nhds (1/16 : ℝ)) := by
  have hmain := autotetraploid_equilibrium xTest yTest zTest h_nonneg_test
    h_normalized_test h_pool_test
  obtain ⟨_, hx_lim, hy_lim, hz_lim, _⟩ := hmain
  simp only [xTest_zero, yTest_zero] at hx_lim hy_lim hz_lim
  norm_num at hx_lim hy_lim hz_lim
  exact ⟨hx_lim, hy_lim, hz_lim⟩

/-- Finite-ratio formulas with `u = 3`: sums are `3/4` and `1/4`. -/
theorem test_u_sums : ∀ n : ℕ,
    xTest n + yTest n = (3 : ℝ) / (3 + 1) ∧ yTest n + zTest n = 1 / (3 + 1) := by
  intro n
  have hmain := autotetraploid_equilibrium xTest yTest zTest h_nonneg_test
    h_normalized_test h_pool_test
  obtain ⟨_, _, _, _, hu_all⟩ := hmain
  have hu_pos : 0 < yTest 0 + zTest 0 := by
    rw [yTest_zero, zTest_zero]
    norm_num
  have hu_def : (3 : ℝ) = (xTest 0 + yTest 0) / (yTest 0 + zTest 0) := by
    rw [xTest_zero, yTest_zero, zTest_zero]
    norm_num
  have h := hu_all 3 hu_pos hu_def n
  exact ⟨h.1, h.2.1⟩

/-- Finite-ratio closed forms with `u = 3` at generation one. -/
theorem test_u_closed :
    xTest 1 = (3 : ℝ)^2 / (3 + 1)^2 - (1/3 : ℝ)^(1 : ℕ) * ((yTest 0)^2 - xTest 0 * zTest 0) ∧
    yTest 1 = (3 : ℝ) / (3 + 1)^2 + (1/3 : ℝ)^(1 : ℕ) * ((yTest 0)^2 - xTest 0 * zTest 0) ∧
    zTest 1 = 1 / (3 + 1)^2 - (1/3 : ℝ)^(1 : ℕ) * ((yTest 0)^2 - xTest 0 * zTest 0) := by
  have hmain := autotetraploid_equilibrium xTest yTest zTest h_nonneg_test
    h_normalized_test h_pool_test
  obtain ⟨_, _, _, _, hu_all⟩ := hmain
  have hu_pos : 0 < yTest 0 + zTest 0 := by
    rw [yTest_zero, zTest_zero]
    norm_num
  have hu_def : (3 : ℝ) = (xTest 0 + yTest 0) / (yTest 0 + zTest 0) := by
    rw [xTest_zero, yTest_zero, zTest_zero]
    norm_num
  have h := hu_all 3 hu_pos hu_def 1
  exact ⟨h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

end DomainsTest.Biology.AutotetraploidEquilibrium
