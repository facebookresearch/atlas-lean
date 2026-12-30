/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Economics.Inequality.JonesKimBalancedGrowth

/-!
# Tests for growth and creative destruction on the balanced growth path

* With `λ = 1/2`, `z̄ = 0`, `s̄ = 1/2` and `N̄ = 5`, two researchers raise the rung at rate one:
  creative destruction has rate one, and output grows at the rate `log 2` when `γ = 2`.
* Blocking half of the new ideas halves both rates.
* The hypothesis tying `δ` to the rung's growth can be met.
-/

open Real Domains.Economics.Inequality.JonesKim

namespace DomainsTest.Economics.Inequality.JonesKimBalancedGrowth

-- Two researchers out of a workforce of four, finding ideas at rate `1/2` each, none blocked.
example (M : Entrepreneurs) (hδ : ∀ t, deriv (fun s : ℝ => s) t = M.δ) :
    M.δ = 1 ∧ ∀ t : ℝ, deriv (fun s : ℝ => (2 : ℝ) ^ s * (1 : ℝ) ^ (1 / 3 : ℝ) * 2) t /
      ((2 : ℝ) ^ t * (1 : ℝ) ^ (1 / 3 : ℝ) * 2) = Real.log 2 := by
  obtain ⟨h₁, h₂⟩ := Entrepreneurs.delta_eq_and_output_growth_eq M (Nbar := 5) (lam := 1 / 2)
    (zbar := 0) (sbar := 1 / 2) (γ := 2) (α := 1 / 3) (n := fun s => s) (R := fun _ => 2)
    (L := fun _ => 2) (X := fun _ => 1) (by norm_num) (by norm_num) (by norm_num) one_lt_two
    (fun _ => by norm_num) (fun t => (hasDerivAt_id' t).congr_deriv (by norm_num)) hδ
    (fun _ => by norm_num) (fun _ => rfl) one_pos
  exact ⟨h₁.trans (by norm_num), fun t => (h₂ t).trans (by norm_num)⟩

-- Blocking half of the new ideas halves the rate of creative destruction and the growth rate.
example (M : Entrepreneurs) (hδ : ∀ t, deriv (fun s : ℝ => s / 2) t = M.δ) :
    M.δ = 1 / 2 ∧ ∀ t : ℝ, deriv (fun s : ℝ => (2 : ℝ) ^ (s / 2) * (1 : ℝ) ^ (1 / 3 : ℝ) * 2) t /
      ((2 : ℝ) ^ (t / 2) * (1 : ℝ) ^ (1 / 3 : ℝ) * 2) = Real.log 2 / 2 := by
  obtain ⟨h₁, h₂⟩ := Entrepreneurs.delta_eq_and_output_growth_eq M (Nbar := 5) (lam := 1 / 2)
    (zbar := 1 / 2) (sbar := 1 / 2) (γ := 2) (α := 1 / 3) (n := fun s => s / 2)
    (R := fun _ => 2) (L := fun _ => 2) (X := fun _ => 1) (by norm_num) (by norm_num) (by norm_num)
    one_lt_two (fun _ => by norm_num)
    (fun t => ((hasDerivAt_id' t).div_const 2).congr_deriv (by norm_num)) hδ
    (fun _ => by norm_num) (fun _ => rfl) one_pos
  exact ⟨h₁.trans (by norm_num), fun t => (h₂ t).trans (by ring)⟩

-- The hypothesis tying `δ` to `ṅ` can be met: an economy whose creative destruction has rate one.
example : ∃ M : Entrepreneurs, ∀ t, deriv (fun s : ℝ => s) t = M.δ :=
  ⟨{ ρ := 1, β := 1, τ := 0, φ := 1, σ := 1, δ := 1, δbar := 1, x₀ := 1, ψ := fun _ => 1,
     Vw := fun _ => 0, ρ_pos := one_pos, β_pos := one_pos, τ_nonneg := le_rfl,
     τ_lt_one := one_pos, φ_pos := one_pos, σ_pos := one_pos, δ_nonneg := zero_le_one,
     δbar_pos := one_pos, x₀_pos := one_pos, ψ_pos := fun _ => one_pos },
   fun t => by simp⟩

end DomainsTest.Economics.Inequality.JonesKimBalancedGrowth
