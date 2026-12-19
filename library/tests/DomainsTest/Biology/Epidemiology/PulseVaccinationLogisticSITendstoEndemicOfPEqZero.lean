/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.PulseVaccinationLogisticSITendstoEndemicOfPEqZero
import Mathlib.Topology.Constructions.SumProd

/-!
# Tests for convergence to the endemic equilibrium without vaccination

Instantiates `tendsto_endemic_of_p_eq_zero` at the non-degenerate parameters
`A = 2`, `β₀ = 1`, `σ = g = 1 / 2` (so `S_c = 1` and `I* = 1`) with period `T = 1`,
and derives joint convergence of `(S, I)` to `(1, 1)`.

## References

* J. P. S. Maurício de Carvalho and A. A. Rodrigues, "Pulse vaccination in a SIR model: global
  dynamics, bifurcations and seasonality", arXiv:2312.02306v2 (2024), Section 3.3, Eq. (7), and
  Section 3.4, Theorem A (5).
-/

@[expose] public section

open Filter Topology
open Domains.Biology.Epidemiology.PulseVaccinationLogisticSI
open Domains.Biology.Epidemiology.PulseVaccinationLogisticSITendstoEndemicOfPEqZero

namespace DomainsTest.Biology.Epidemiology.PulseVaccinationLogisticSITendstoEndemicOfPEqZero

/-- Non-degenerate test parameters: `A = 2`, `β₀ = 1`, `σ = g = 1 / 2`. -/
private noncomputable def P0 : Params :=
  { A := 2, β₀ := 1, σ := 1 / 2, g := 1 / 2 }

private theorem hA0 : P0.A = 2 := rfl

private theorem hβ0 : P0.β₀ = 1 := rfl

private theorem hσ0 : P0.σ = 1 / 2 := rfl

private theorem hg0 : P0.g = 1 / 2 := rfl

private theorem hc0 : P0.criticalLevel = 1 := by
  show (P0.σ + P0.g) / P0.β₀ = 1
  rw [hσ0, hg0, hβ0]
  norm_num

private theorem hI1 : (P0.A - P0.criticalLevel) / P0.β₀ = 1 := by
  rw [hA0, hc0, hβ0]
  norm_num

/-- The theorem applied to the concrete non-degenerate instance. -/
example {S I : ℝ → ℝ} (h : P0.IsSolution 1 0 S I)
    (hS : ∀ t, 0 ≤ t → 0 ≤ S t) (hI : ∀ t, 0 ≤ t → 0 ≤ I t)
    (hS0 : 0 < S 0) (hI0 : 0 < I 0) :
    Tendsto S atTop (𝓝 1) ∧ Tendsto I atTop (𝓝 1) := by
  have hth := tendsto_endemic_of_p_eq_zero P0 (by rw [hA0]; norm_num)
    (by rw [hβ0]; norm_num) (by rw [hσ0, hg0]; norm_num)
    (by rw [hc0, hA0]; norm_num) (by norm_num : (0 : ℝ) < 1) h hS hI hS0 hI0
  rw [hI1, hc0] at hth
  exact hth

/-- Joint convergence of `(S, I)` to the endemic equilibrium `(1, 1)`. -/
example {S I : ℝ → ℝ} (h : P0.IsSolution 1 0 S I)
    (hS : ∀ t, 0 ≤ t → 0 ≤ S t) (hI : ∀ t, 0 ≤ t → 0 ≤ I t)
    (hS0 : 0 < S 0) (hI0 : 0 < I 0) :
    Tendsto (fun t => (S t, I t)) atTop (𝓝 (1, 1)) := by
  have hth := tendsto_endemic_of_p_eq_zero P0 (by rw [hA0]; norm_num)
    (by rw [hβ0]; norm_num) (by rw [hσ0, hg0]; norm_num)
    (by rw [hc0, hA0]; norm_num) (by norm_num : (0 : ℝ) < 1) h hS hI hS0 hI0
  rw [hI1, hc0] at hth
  exact hth.1.prodMk_nhds hth.2

end DomainsTest.Biology.Epidemiology.PulseVaccinationLogisticSITendstoEndemicOfPEqZero
