/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Chemistry.Adsorption.LangmuirIsotherm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

namespace Domains.Chemistry.Adsorption.LangmuirIsotherm

/-- For positive rate constants `ka, kd` and pressure `P ≥ 0`, the unique coverage `θ ∈ [0, 1]`
balancing adsorption `ka * P * (1 - θ)` with desorption `kd * θ` is the Langmuir coverage at
`b = ka / kd`, equivalently the solution of `P * (1 - θ) / θ = 1 / b` when `P > 0` (where Lean's
zero value for division by zero makes `θ = 0` a nonsolution), and zero when `P = 0`.

Source: [R. Nix, *Surface Science* (§3.3, Assumptions 1 and 2 and the coverage and pressure
relations)][nixSurfaceScienceKinetics]. -/
public theorem langmuirCoverage_rate_balance {ka kd P : ℝ} (ha : 0 < ka) (hd : 0 < kd)
    (hP : 0 ≤ P) :
    (∃! θ : ℝ, θ ∈ Set.Icc 0 1 ∧ ka * P * (1 - θ) = kd * θ) ∧
    ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      (ka * P * (1 - θ) = kd * θ ↔ θ = langmuirCoverage (ka / kd) P) ∧
      (0 < P → (ka * P * (1 - θ) = kd * θ ↔ P * (1 - θ) / θ = 1 / (ka / kd))) ∧
      (P = 0 → (ka * P * (1 - θ) = kd * θ ↔ θ = 0)) := by
  have hb := div_pos ha hd
  have balance (θ : ℝ) : ka * P * (1 - θ) = kd * θ ↔ θ = langmuirCoverage (ka / kd) P := by
    have hden := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hb.le hP)
    rw [langmuirCoverage, eq_div_iff hden.ne']
    field_simp
    constructor <;> intro h <;> linear_combination -h
  constructor
  · have hθ := langmuirCoverage_mem_Ico hb hP
    exact ⟨_, ⟨⟨hθ.1, hθ.2.le⟩, (balance _).mpr rfl⟩, fun θ h ↦ (balance θ).mp h.2⟩
  intro θ hθ
  refine ⟨balance θ, ?_, ?_⟩
  · intro hp
    rcases hθ.1.eq_or_lt with h | h
    · subst θ
      simp [ha.ne', hp.ne', (div_pos hd ha).ne]
    rw [one_div_div, div_eq_div_iff h.ne' ha.ne', mul_comm _ ka, ← mul_assoc]
  · intro hp
    rw [balance, hp, langmuirCoverage_zero]

end Domains.Chemistry.Adsorption.LangmuirIsotherm
