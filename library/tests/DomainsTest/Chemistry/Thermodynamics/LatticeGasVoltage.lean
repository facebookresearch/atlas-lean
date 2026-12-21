/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Chemistry.Thermodynamics.LatticeGasVoltage

/-!
# Checks for the lattice-gas electrode voltage

The half-filling value holds for every interaction and all real parameters. The ideal-gas checks
assume `e > 0`, `k_B > 0` and `T > 0`, the physical signs.
-/

@[expose] public section

namespace Domains.Chemistry.Thermodynamics.LatticeGasVoltage

open Set Real
open Domains.Chemistry.Thermodynamics.RegularSolutionIntercalation

-- At half filling the voltage is `V₀` whatever the interaction, since `μ(1/2) = 0`.
private theorem half_filling_any_interaction (V₀ e Ω k_B T : ℝ) :
    openCircuitVoltage V₀ e Ω k_B T (1 / 2) = V₀ := by
  simp only [openCircuitVoltage, chemPot_half, zero_div, sub_zero]

-- With no charge the totalized formula divides by zero and returns `V₀`; not a physical case.
private theorem zero_charge (V₀ Ω k_B T x : ℝ) : openCircuitVoltage V₀ 0 Ω k_B T x = V₀ := by
  simp [openCircuitVoltage]

-- At one-third filling the ideal voltage sits `(k_B T/e) log 2` above `V₀`, and at two-thirds
-- filling the same amount below, by the antisymmetry about half filling.
private theorem one_third_two_thirds {V₀ e k_B T : ℝ} (he : 0 < e) (hk : 0 < k_B) (hT : 0 < T) :
    openCircuitVoltage V₀ e 0 k_B T (1 / 3) = V₀ + k_B * T / e * log 2 ∧
      openCircuitVoltage V₀ e 0 k_B T (2 / 3) = V₀ - k_B * T / e * log 2 := by
  obtain ⟨hform, -, -, -, -, -, -, -, hanti⟩ :=
    idealLatticeGas_openCircuitVoltage (V₀ := V₀) he hk hT
  have hthird : (1 / 3 : ℝ) ∈ Ioo 0 1 := by constructor <;> norm_num
  have h1 : openCircuitVoltage V₀ e 0 k_B T (1 / 3) = V₀ + k_B * T / e * log 2 := by
    rw [hform _ hthird, show (1 / 3 : ℝ) / (1 - 1 / 3) = 2⁻¹ by norm_num, log_inv]
    ring
  refine ⟨h1, ?_⟩
  have h2 := hanti _ hthird
  rw [show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num, h1] at h2
  linarith

-- The Fermi function gives half filling at `W = V₀`, and the voltage there is `V₀` again.
private theorem fermi_at_half {V₀ e k_B T : ℝ} (he : 0 < e) (hk : 0 < k_B) (hT : 0 < T) :
    1 / (1 + exp (e * (V₀ - V₀) / (k_B * T))) = 1 / 2 ∧
      openCircuitVoltage V₀ e 0 k_B T (1 / (1 + exp (e * (V₀ - V₀) / (k_B * T)))) = V₀ := by
  obtain ⟨-, -, -, -, -, -, hinv, -, -⟩ := idealLatticeGas_openCircuitVoltage (V₀ := V₀) he hk hT
  refine ⟨by norm_num, hinv.2 (mem_univ V₀)⟩

-- The voltage takes the value `V₀ + 1` at exactly one filling in `(0,1)`.
private theorem unique_filling_for_voltage {V₀ e k_B T : ℝ} (he : 0 < e) (hk : 0 < k_B)
    (hT : 0 < T) : ∃! x, x ∈ Ioo (0 : ℝ) 1 ∧ openCircuitVoltage V₀ e 0 k_B T x = V₀ + 1 := by
  obtain ⟨-, -, -, hbij, -⟩ := idealLatticeGas_openCircuitVoltage (V₀ := V₀) he hk hT
  obtain ⟨x, hx, hVx⟩ := hbij.surjOn (mem_univ (V₀ + 1))
  exact ⟨x, ⟨hx, hVx⟩, fun y hy ↦ hbij.injOn hy.1 hx (hy.2.trans hVx.symm)⟩

end Domains.Chemistry.Thermodynamics.LatticeGasVoltage
