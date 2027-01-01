/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.AbatementInnovation
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Tests for `Domains.Economics.AbatementInnovation` -/

namespace DomainsTest.Economics.AbatementInnovation

open Domains.Economics.AbatementInnovation

/-- Parameters with `B = 1`, `α = β = γ = ψ = ε = δ = 1/2`. -/
noncomputable def params : Parameters where
  B := 1
  α := 1 / 2
  β := 1 / 2
  γ := 1 / 2
  ψ := 1 / 2
  ε := 1 / 2
  δ := 1 / 2
  B_pos := one_pos
  α_pos := by norm_num
  α_lt_one := by norm_num
  β_pos := by norm_num
  β_lt_one := by norm_num
  γ_pos := by norm_num
  γ_lt_one := by norm_num
  α_add_βγ_le_one := by norm_num
  ψ_pos := by norm_num
  ψ_lt_one := by norm_num
  ε_pos := by norm_num
  ε_lt_one := by norm_num
  δ_pos := by norm_num
  δ_lt_one := by norm_num

/-- Equal use of four units of equipment over two varieties gives the aggregate abatement. -/
example : IsVarietyAbatement params 1 2 (fun _ => 4 / 2) (abatement params 1 4 2) :=
  isVarietyAbatement_const params (by norm_num) (by norm_num)

/-- At the monopoly price `1 / β`, equilibrium spending on equipment is `β γ τ A`, and the
spending on the three inputs is `(α + β γ + (1 - β) β γ) τ A`. -/
example (P : Parameters) (τ A : ℝ) :
    P.α * τ * A + equipmentPrice P * (P.β ^ 2 * P.γ * τ * A) + (1 - P.β) * P.β * P.γ * τ * A =
      (P.α + P.β * P.γ + (1 - P.β) * P.β * P.γ) * τ * A := by
  have := P.β_pos.ne'
  unfold equipmentPrice
  field_simp

/-- Positive expenditure with constant growth factor `2` gives a maturing abatement sector. -/
example : IsMaturing (fun t => (2 : ℝ) ^ t) (fun _ => 1) := by
  intro t _
  have h : (0 : ℝ) < 2 ^ t := by positivity
  refine ⟨by simp [h], ?_⟩
  simp only [expenditureGrowth, mul_one]
  apply le_of_eq
  field_simp
  ring

/-- The all-zero tax path is not maturing: its expenditure is not positive. -/
example (A : ℕ → ℝ) : ¬ IsMaturing (fun _ => 0) A := by
  intro h
  simpa using (h 1 le_rfl).1

/-- `D(S) = exp S` is a damage function. -/
example : IsDamageFunction Real.exp 0 := by
  refine ⟨Real.differentiable_exp, ?_, (Real.exp_pos 0).le, fun S => ?_, fun S => ?_⟩
  · simp [Real.deriv_exp]
  · simpa [Real.deriv_exp] using Real.exp_pos S
  · simpa [Real.deriv_exp] using Real.exp_pos S

end DomainsTest.Economics.AbatementInnovation
