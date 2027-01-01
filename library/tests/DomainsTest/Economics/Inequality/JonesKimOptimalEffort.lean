/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Economics.Inequality.JonesKimOptimalEffort
import Mathlib.Tactic.NormNum

/-! # A balanced growth path with both affine time slopes nonzero -/

namespace DomainsTest.Economics.Inequality.JonesKimOptimalEffort

open Domains.Economics.Inequality.JonesKim Real Set

private noncomputable def model : Entrepreneurs where
  ρ := 1
  β := 1
  τ := 1 / 4
  φ := 6
  σ := 1
  δ := 1
  δbar := 1
  x₀ := 1
  ψ := fun t => exp (1 + 4 * t)
  Vw := fun t => -1 + t
  ρ_pos := one_pos
  β_pos := one_pos
  τ_nonneg := by norm_num
  τ_lt_one := by norm_num
  φ_pos := by norm_num
  σ_pos := one_pos
  δ_nonneg := zero_le_one
  δbar_pos := one_pos
  x₀_pos := one_pos
  ψ_pos := fun _ => exp_pos _

example : model.optimalEffort = 1 / 4 := by
  norm_num [model, Entrepreneurs.optimalEffort, Entrepreneurs.Ω, Entrepreneurs.κ]

example : model.logDrift model.optimalEffort = 1 := by
  rw [model.logDrift_optimalEffort]
  norm_num [model, Entrepreneurs.κ]

private noncomputable def value (x t : ℝ) : ℝ :=
  (1 + log (1 / 2) + 1 / 3) / 3 + 2 * t + log x / 3

private theorem solution : model.IsHJBSolution value ∧
    ∀ x, 0 < x → ∀ t e, e ∈ Ico 0 model.Ω →
      (model.hjbObjective value x t e = model.ρ * value x t ↔ e = 1 / 4) := by
  have h := (model.isHJBSolution_and_unique_optimalEffort
    (u := 1) (v := 4) (r := -1) (s := 1)
    (by norm_num [model, Entrepreneurs.optimalEffort, Entrepreneurs.Ω, Entrepreneurs.κ])
    (fun t => log_exp _) (fun t => by simp [model])).2
  norm_num [model, Entrepreneurs.optimalEffort, Entrepreneurs.Ω, Entrepreneurs.κ,
    Entrepreneurs.logDrift, value] at h ⊢
  exact h

example : model.hjbObjective value 1 0 (1 / 4) = model.ρ * value 1 0 :=
  (solution.2 1 one_pos 0 (1 / 4) (by norm_num [model, Entrepreneurs.Ω])).mpr rfl

example : model.hjbObjective value 2 (-1) 0 < model.ρ * value 2 (-1) := by
  have hzero : (0 : ℝ) ∈ Ico 0 model.Ω := by norm_num [model, Entrepreneurs.Ω]
  have hmax := ((model.isHJBSolution_iff_hjbObjective value).mp solution.1 2 two_pos (-1)).2.2.2
  exact lt_of_le_of_ne (hmax.2 ⟨0, hzero, rfl⟩)
    (fun h => (by norm_num : (0 : ℝ) ≠ 1 / 4) ((solution.2 2 two_pos (-1) 0 hzero).mp h))

end DomainsTest.Economics.Inequality.JonesKimOptimalEffort
