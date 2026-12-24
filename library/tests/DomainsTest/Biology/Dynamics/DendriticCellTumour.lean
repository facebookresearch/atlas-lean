/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.DendriticCellTumour

/-! # Independent threshold tests for the tumour-free equilibrium -/

namespace DomainsTest.Biology.Dynamics.DendriticCellTumour

open Domains.Biology.Ecology.ConsumerResourceInvasion
open WantedExt.Biology.Dynamics.DendriticCellTumour

-- Fix γ = 2 and all parameters other than α, γ and μ at one; then R₀ = μ / 2.
private noncomputable def field (α μ : ℝ) : (Fin 6 → ℝ) → Fin 6 → ℝ := fun x =>
  ![α * x 0 * (1 - x 0) - 2 * x 0 - x 1 * x 0, x 1 * x 0 + x 1 * x 2 - x 1,
    μ - x 1 * x 2 - 2 * x 2, x 2 - x 3, x 3 - x 4, x 4 - x 5]

private noncomputable def equilibrium (μ : ℝ) : Fin 6 → ℝ :=
  ![0, 0, μ / 2, μ / 2, μ / 2, μ / 2]

private lemma thresholds {α μ : ℝ} (hα : 0 < α) (hμ : 0 < μ) :
    (α < 2 ∧ μ / 2 < 1 → IsLocallyAsymptoticallyStableOn (field α μ) Set.univ (equilibrium μ)) ∧
    (2 < α ∨ 1 < μ / 2 → ¬ IsLyapunovStableOn (field α μ) Set.univ (equilibrium μ)) := by
  have h := tumourFree_threshold α 1 2 1 1 1 μ 1 1 1 1 1 hα zero_lt_one (by norm_num)
    zero_lt_one zero_lt_one zero_lt_one hμ zero_lt_one zero_lt_one zero_lt_one zero_lt_one
    zero_lt_one
  unfold field equilibrium
  simpa only [one_mul, mul_one, one_add_one_eq_two] using h.2.2.2.2.2

-- Both rates are negative.
example : IsLocallyAsymptoticallyStableOn (field 1 1) Set.univ (equilibrium 1) :=
  (thresholds (by norm_num) (by norm_num)).1 (by norm_num)

-- A subcritical T-cell rate does not offset a positive tumour rate.
example : ¬ IsLyapunovStableOn (field 3 1) Set.univ (equilibrium 1) :=
  (thresholds (by norm_num) (by norm_num)).2 (Or.inl (by norm_num))

-- A negative tumour rate does not offset a supercritical T-cell rate.
example : ¬ IsLyapunovStableOn (field 1 4) Set.univ (equilibrium 4) :=
  (thresholds (by norm_num) (by norm_num)).2 (Or.inr (by norm_num))

-- At both thresholds the spectral conclusion still holds, with two zero rates.
example : (fderiv ℝ (field 2 2) (equilibrium 2)).toLinearMap.toMatrix'.diag =
    ![0, 0, -2, -1, -1, -1] := by
  have h := tumourFree_threshold 2 1 2 1 1 1 2 1 1 1 1 1 (by norm_num) zero_lt_one (by norm_num)
    zero_lt_one zero_lt_one zero_lt_one (by norm_num) zero_lt_one zero_lt_one zero_lt_one
    zero_lt_one zero_lt_one
  unfold field equilibrium
  convert h.2.2.1 using 1 <;> norm_num

end DomainsTest.Biology.Dynamics.DendriticCellTumour
