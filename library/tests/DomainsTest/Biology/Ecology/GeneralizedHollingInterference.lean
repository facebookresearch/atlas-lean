/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.GeneralizedHollingInterference
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Tests for the predator–prey model with generalized Holling response and mutual interference.
At `a₁ = b₁ = a₂ = w₀ = w₁ = d = 1`, `m₁ = 1/2` and `m₂ = 1` the standing assumptions hold,
`x₁(0) = 1/4` satisfies the extinction condition and Theorem 4.1 applies from it, and Theorem 5.1
applies from `x₁(0) = 1/2` with predator bound `K₂ = 1`. At refuge level `0`, `x₁ ≡ 1` and
`x₂ = e^{-t}` form a positive solution, along which `limsup_prey_le` and `weighted_sum_le` apply.
At `a₁ = 2`, `w₁ = 2`, `m₁ = m₂ = 1` and the other constants `1`, the state `(1, 2)` is a zero of
the model without refuge, and the equilibrium classification returns its predator density `2`. -/

public section

namespace DomainsTest.Biology.Ecology.GeneralizedHollingInterference

open Domains.Biology.Ecology.GeneralizedHollingInterference Filter Set

/-- **A sublinear-feeding parameter set.** `a₁ = b₁ = a₂ = w₀ = w₁ = d = 1`, `m₁ = 1/2`,
`m₂ = 1`. -/
noncomputable def half : Params :=
  { a₁ := 1, b₁ := 1, a₂ := 1, w₀ := 1, w₁ := 1, d := 1, m₁ := 1 / 2, m₂ := 1 }

/-- The parameters `half` satisfy the standing assumptions. -/
theorem half_admissible : half.Admissible := by
  constructor <;> norm_num [half]

/-- For `half`, `x₁(0) = 1/4` satisfies `x₁(0) ^ (1 - m₁) (x₁(0) + d) ^ m₁ ≤ w₀ / a₁`. -/
theorem half_condition :
    (1 / 4 : ℝ) ^ (1 - half.m₁) * (1 / 4 + half.d) ^ half.m₁ ≤ half.w₀ / half.a₁ := by
  have h : (1 / 4 : ℝ) ^ (1 - (1 / 2 : ℝ)) * (1 / 4 + 1) ^ (1 / 2 : ℝ) =
      (5 / 16 : ℝ) ^ (1 / 2 : ℝ) := by
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← Real.mul_rpow (by norm_num) (by norm_num)]
    norm_num
  simp only [half]
  rw [h, div_one]
  exact Real.rpow_le_one (by norm_num) (by norm_num) (by norm_num)

/-- Theorem 4.1 for `half` from `x₁(0) = 1/4`: some `T** > 0` and `X₂` bound by `T**` the lifespan
`T` of every positive solution of the model without refuge with `x₁(0) = 1/4` and `x₂(0) ≥ X₂`. -/
example : ∃ Tstar > 0, ∃ X₂ : ℝ, ∀ ⦃T : ℝ⦄ ⦃x₁ x₂ : ℝ → ℝ⦄,
    half.IsPositiveSolution 1 T x₁ x₂ → x₁ 0 = 1 / 4 → X₂ ≤ x₂ 0 → T ≤ Tstar := by
  obtain ⟨Tstar, hT, X₂, _, -, h⟩ := half.finite_time_prey_extinction half_admissible
    (by norm_num [half]) (by norm_num) half_condition
  exact ⟨Tstar, hT, X₂, fun _ _ _ hs h1 h2 => (h hs h1 h2).1⟩

/-- Theorem 5.1 for `half` from `x₁(0) = 1/2 < a₁ / b₁ = 1` with predator bound `K₂ = 1`: some
`r* > 0` keeps `x₁ ≥ 1/2` along every positive solution with refuge level `0 ≤ r < r*` and
`x₂ ≤ 1`. -/
example : ∃ rstar > 0, ∀ r ∈ Ico 0 rstar, ∀ ⦃T : ℝ⦄ ⦃x₁ x₂ : ℝ → ℝ⦄,
    half.IsPositiveSolution r T x₁ x₂ → x₁ 0 = 1 / 2 → (∀ t ∈ Ico 0 T, x₂ t ≤ 1) →
      ∀ t ∈ Ico 0 T, 1 / 2 ≤ x₁ t :=
  half.refuge_prevents_finite_time_extinction half_admissible (by norm_num)
    (by norm_num [half]) one_pos

/-- At refuge level `r = 0`, `x₁ ≡ 1` and `x₂ = e^{-t}` form a positive solution of the model with
parameters `half` on every `[0, T)`. -/
theorem half_refuge_solution (T : ℝ) :
    half.IsPositiveSolution 0 T (fun _ => 1) (fun t => Real.exp (-t)) := by
  rw [Params.isPositiveSolution_iff]
  intro t _
  have hresp : half.response 0 1 = 0 := by
    rw [Params.response_def]
    norm_num [half]
  refine ⟨one_pos, Real.exp_pos _, ?_, ?_⟩
  · have h : half.preyRate 0 1 (Real.exp (-t)) = 0 := by
      rw [Params.preyRate_def, hresp]
      norm_num [half]
    rw [h]
    exact hasDerivAt_const t 1
  · have h : half.predatorRate 0 1 (Real.exp (-t)) = Real.exp (-t) * -1 := by
      rw [Params.predatorRate_def, hresp]
      norm_num [half]
    rw [h]
    exact (hasDerivAt_neg t).exp

/-- `limsup_prey_le` for `half` at refuge level `0`, along the solution `x₁ ≡ 1`, `x₂ = e^{-t}`:
`limsup_{t → ∞} 1 ≤ a₁ / b₁`. -/
example : limsup (fun _ : ℝ => (1 : ℝ)) atTop ≤ half.a₁ / half.b₁ :=
  (half.limsup_prey_le half_admissible le_rfl fun T => half_refuge_solution T).2

/-- `weighted_sum_le` for `half` at refuge level `0`, along the solution `x₁ ≡ 1`, `x₂ = e^{-t}`,
at `t = 1`: `w₁ + w₀ e^{-1} ≤ max (w₁ + w₀ e^{0}) (w₁ (a₁ + a₂)² / (4 a₂ b₁) + 1)`. -/
example : half.w₁ * 1 + half.w₀ * Real.exp (-1) ≤
    max (half.w₁ * 1 + half.w₀ * Real.exp (-0))
      (half.w₁ * (half.a₁ + half.a₂) ^ 2 / (4 * half.a₂ * half.b₁) + 1) :=
  half.weighted_sum_le half_admissible (half_refuge_solution 2) 1 ⟨zero_le_one, one_lt_two⟩

/-- **A parameter set with a coexistence state.** `a₁ = 2`, `w₁ = 2`, `m₁ = m₂ = 1` and
`b₁ = a₂ = w₀ = d = 1`. -/
noncomputable def coexist : Params :=
  { a₁ := 2, b₁ := 1, a₂ := 1, w₀ := 1, w₁ := 2, d := 1, m₁ := 1, m₂ := 1 }

/-- The parameters `coexist` satisfy the standing assumptions. -/
theorem coexist_admissible : coexist.Admissible := by
  constructor <;> norm_num [coexist]

/-- For `coexist`, both rates of the model without refuge vanish at `(1, 2)`. -/
theorem coexist_zero : coexist.preyRate 1 1 2 = 0 ∧ coexist.predatorRate 1 1 2 = 0 := by
  simp only [Params.preyRate_def, Params.predatorRate_def, Params.response_def, coexist,
    Real.rpow_one]
  norm_num

/-- For `coexist`, the equilibrium classification applied to `(1, 2)` gives
`2 = w₁ / (w₀ a₂) · (a₁ · 1 - b₁ · 1²)`. -/
example : (2 : ℝ) = coexist.w₁ / (coexist.w₀ * coexist.a₂) *
    (coexist.a₁ * 1 - coexist.b₁ * 1 ^ 2) := by
  rcases (coexist.nonneg_equilibria coexist_admissible).2.2 zero_le_one zero_le_two
    coexist_zero.1 coexist_zero.2 with h | h | h
  · norm_num at h
  · norm_num [coexist] at h
  · exact h.2.2

end DomainsTest.Biology.Ecology.GeneralizedHollingInterference
