/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Biophysics.RandomEnergyModelGlassTransition
import Mathlib.Tactic.NormNum

/-!
# Tests for the glass transition of the random energy model

With `N = 2`, `γ = e`, `E₀ = 0`, `ΔE = 1` and `kB = 1`, the glass temperature is `1 / 2` and
the lower edge of the window is `-2`. The free energy is `-2` at `T = 1 / 4` and `-5 / 2` at
`T = 1`, and the heat capacity tends to `0` below the glass temperature and to `4` above it.
-/

namespace DomainsTest.Biology.Biophysics.RandomEnergyModelGlassTransition

open Domains.Biology.Biophysics.RandomEnergyModel
open Domains.Biology.Biophysics.RandomEnergyModelGlassTransition
open Filter Topology

private theorem one_lt_e : 1 < Real.exp 1 := Real.one_lt_exp_iff.2 one_pos

private theorem sqrt_eq_two : Real.sqrt (2 * ((2 : ℕ) : ℝ) * Real.log (Real.exp 1)) = 2 := by
  rw [Real.log_exp, show 2 * ((2 : ℕ) : ℝ) * 1 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private theorem glassTemperature_eq : glassTemperature 2 (Real.exp 1) 1 1 = 1 / 2 := by
  rw [glassTemperature, sqrt_eq_two]
  norm_num

private theorem lowerSupportEdge_eq : lowerSupportEdge 2 (Real.exp 1) 0 1 = -2 := by
  rw [lowerSupportEdge, sqrt_eq_two]
  norm_num

example : freeEnergy 2 (Real.exp 1) 0 1 1 (1 / 4) = -2 := by
  have h := glass_transition (N := 2) (E₀ := 0) one_le_two one_lt_e one_pos one_pos
  have hlow := h.2.2.1 (1 / 4) (by norm_num) (by rw [glassTemperature_eq]; norm_num)
  rw [hlow.2.2.1, lowerSupportEdge_eq]

example : freeEnergy 2 (Real.exp 1) 0 1 1 1 = -5 / 2 := by
  have h := glass_transition (N := 2) (E₀ := 0) one_le_two one_lt_e one_pos one_pos
  have hhigh := h.2.1 1 (by rw [glassTemperature_eq]; norm_num)
  rw [hhigh.2.2.2.1, Real.log_exp]
  norm_num

example : Tendsto (heatCapacity 2 (Real.exp 1) 0 1 1) (𝓝[<] (1 / 2)) (𝓝 0) := by
  have h := glass_transition (N := 2) (E₀ := 0) one_le_two one_lt_e one_pos one_pos
  have hleft := h.2.2.2.2.2.2.1
  rwa [glassTemperature_eq] at hleft

example : Tendsto (heatCapacity 2 (Real.exp 1) 0 1 1) (𝓝[>] (1 / 2)) (𝓝 4) := by
  have h := glass_transition (N := 2) (E₀ := 0) one_le_two one_lt_e one_pos one_pos
  have hright := h.2.2.2.2.2.2.2.1
  rw [glassTemperature_eq, Real.log_exp] at hright
  norm_num at hright
  exact hright

end DomainsTest.Biology.Biophysics.RandomEnergyModelGlassTransition
