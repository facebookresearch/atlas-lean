/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.Externalities.IrreversibleEmissionReduction
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! A model with `r = 1`, `α = 0`, `σ₁ = 1`, no decay, `β = 1`, `σ₂ = 0`, `E₀ = 1` and `k = 1`,
whose characteristic equation is `1 = γ (γ - 1) / 2 + η`: it holds at `(γ, η) = (2, 0)` and fails
at `(3, 0)`. The zero function does not solve the Bellman equation of the adopt region, and no
function paired with itself solves the Bellman system, since value matching charges the sunk
cost. The adopt region's solution meets the boundary conditions at `θ = 0`, while the no-adopt
region's solution with `a = 1` at the other root, `(γ, η) = (-1, 0)`, solves its equation but
blows up as `θ → 0⁺`, so that the boundary conditions exclude it. -/

open Filter Topology Domains.Economics.IrreversibleEmissionReduction

namespace IrreversibleEmissionReductionTest

/-- A model with no decay. -/
private def ex : Model where
  r := 1
  α := 0
  σ₁ := 1
  δ := 0
  β := 1
  σ₂ := 0
  E₀ := 1
  k := 1
  α_lt_r := by norm_num
  σ₁_nonneg := by norm_num
  δ_nonneg := le_rfl
  σ₂_nonneg := le_rfl
  E₀_nonneg := by norm_num
  k_pos := by norm_num

/-- The model `ex` with the volatility `σ₂ = 1` of the stock, whose characteristic equation is
`1 = γ (γ - 1) / 2 + η² / 2 + η`. -/
private def ex₂ : Model where
  r := 1
  α := 0
  σ₁ := 1
  δ := 0
  β := 1
  σ₂ := 1
  E₀ := 1
  k := 1
  α_lt_r := by norm_num
  σ₁_nonneg := by norm_num
  δ_nonneg := le_rfl
  σ₂_nonneg := by norm_num
  E₀_nonneg := by norm_num
  k_pos := by norm_num

example : socialBenefit 2 3 = -18 := by norm_num [socialBenefit]

-- The adopt region's explicit solution.
example : ex.SolvesAdoptBellman
    (fun θ M => -(θ * M ^ 2) / (ex.r - ex.α) - ex.σ₂ ^ 2 * θ / (ex.r - ex.α) ^ 2) :=
  (ex.bellmanSolutions_noDecay rfl).1

-- The no-adopt region's explicit solution with `a = 1`, `γ = 2` and `η = 0`, which solve the
-- characteristic equation.
example : ex.SolvesNoAdoptBellman (fun θ M => 1 * θ ^ (2 : ℝ) * Real.exp (0 * M) -
    θ * M ^ 2 / (ex.r - ex.α) - 2 * ex.β ^ 2 * ex.E₀ ^ 2 * θ / (ex.r - ex.α) ^ 3 -
    2 * ex.β * ex.E₀ * θ * M / (ex.r - ex.α) ^ 2 - ex.σ₂ ^ 2 * θ / (ex.r - ex.α) ^ 2) :=
  ((ex.bellmanSolutions_noDecay rfl).2 1 2 0).2 (Or.inr (by norm_num [ex]))

-- A root with `η ≠ 0`, which uses the term `β E₀ η`: `(γ, η) = (1, 1)`.
example : ex.SolvesNoAdoptBellman (fun θ M => 1 * θ ^ (1 : ℝ) * Real.exp (1 * M) -
    θ * M ^ 2 / (ex.r - ex.α) - 2 * ex.β ^ 2 * ex.E₀ ^ 2 * θ / (ex.r - ex.α) ^ 3 -
    2 * ex.β * ex.E₀ * θ * M / (ex.r - ex.α) ^ 2 - ex.σ₂ ^ 2 * θ / (ex.r - ex.α) ^ 2) :=
  ((ex.bellmanSolutions_noDecay rfl).2 1 1 1).2 (Or.inr (by norm_num [ex]))

-- In the model with `σ₂ = 1`, the root `(γ, η) = (2, -2)` uses the term `σ₂² η² / 2` too.
example : ex₂.SolvesNoAdoptBellman (fun θ M => 1 * θ ^ (2 : ℝ) * Real.exp (-2 * M) -
    θ * M ^ 2 / (ex₂.r - ex₂.α) - 2 * ex₂.β ^ 2 * ex₂.E₀ ^ 2 * θ / (ex₂.r - ex₂.α) ^ 3 -
    2 * ex₂.β * ex₂.E₀ * θ * M / (ex₂.r - ex₂.α) ^ 2 - ex₂.σ₂ ^ 2 * θ / (ex₂.r - ex₂.α) ^ 2) :=
  ((ex₂.bellmanSolutions_noDecay rfl).2 1 2 (-2)).2 (Or.inr (by norm_num [ex₂]))

-- With `γ = 3` the characteristic equation fails, and the function with `a = 1` is no solution.
example : ¬ ex.SolvesNoAdoptBellman (fun θ M => 1 * θ ^ (3 : ℝ) * Real.exp (0 * M) -
    θ * M ^ 2 / (ex.r - ex.α) - 2 * ex.β ^ 2 * ex.E₀ ^ 2 * θ / (ex.r - ex.α) ^ 3 -
    2 * ex.β * ex.E₀ * θ * M / (ex.r - ex.α) ^ 2 - ex.σ₂ ^ 2 * θ / (ex.r - ex.α) ^ 2) := by
  intro h
  have := ((ex.bellmanSolutions_noDecay rfl).2 1 3 0).1 h
  norm_num [ex] at this

-- The zero function does not solve the Bellman equation of the adopt region.
example : ¬ ex.SolvesAdoptBellman fun _ _ => 0 := by
  rintro ⟨-, h⟩
  have := h 1 one_pos 1
  norm_num [socialBenefit] at this

-- No function paired with itself solves the Bellman system: value matching charges the sunk cost.
example (W : ℝ → ℝ → ℝ) (θstar : ℝ → ℝ) : ¬ ex.IsBellmanSolution W W θstar := by
  rintro ⟨-, -, -, -, h⟩
  have hK : ex.k * ex.E₀ = 1 := by norm_num [ex]
  linarith [(h 0).2.1]

-- The adopt region's solution meets the boundary conditions at `θ = 0`.
example (M : ℝ) :
    (fun θ M => -(θ * M ^ 2) / (ex.r - ex.α) - ex.σ₂ ^ 2 * θ / (ex.r - ex.α) ^ 2) 0 M = 0 ∧
      Tendsto (fun θ => -(θ * M ^ 2) / (ex.r - ex.α) - ex.σ₂ ^ 2 * θ / (ex.r - ex.α) ^ 2)
        (𝓝[>] 0) (𝓝 0) := by
  refine ⟨by simp, ?_⟩
  have h : Continuous fun θ : ℝ =>
      -(θ * M ^ 2) / (ex.r - ex.α) - ex.σ₂ ^ 2 * θ / (ex.r - ex.α) ^ 2 := by
    fun_prop
  simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds

-- At the other root `(γ, η) = (-1, 0)` of the characteristic equation, the no-adopt region's
-- solution with `a = 1` solves its equation, but it does not tend to `0` as `θ → 0⁺`.
example : ex.SolvesNoAdoptBellman (fun θ M => 1 * θ ^ (-1 : ℝ) * Real.exp (0 * M) -
      θ * M ^ 2 / (ex.r - ex.α) - 2 * ex.β ^ 2 * ex.E₀ ^ 2 * θ / (ex.r - ex.α) ^ 3 -
      2 * ex.β * ex.E₀ * θ * M / (ex.r - ex.α) ^ 2 - ex.σ₂ ^ 2 * θ / (ex.r - ex.α) ^ 2) ∧
    ¬ Tendsto (fun θ => 1 * θ ^ (-1 : ℝ) * Real.exp (0 * 0) - θ * 0 ^ 2 / (ex.r - ex.α) -
      2 * ex.β ^ 2 * ex.E₀ ^ 2 * θ / (ex.r - ex.α) ^ 3 -
      2 * ex.β * ex.E₀ * θ * 0 / (ex.r - ex.α) ^ 2 - ex.σ₂ ^ 2 * θ / (ex.r - ex.α) ^ 2)
      (𝓝[>] 0) (𝓝 0) := by
  refine ⟨((ex.bellmanSolutions_noDecay rfl).2 1 (-1) 0).2 (Or.inr (by norm_num [ex])), ?_⟩
  have hinv : Tendsto (fun θ : ℝ => θ ^ (-1 : ℝ)) (𝓝[>] 0) atTop := by
    simpa [Real.rpow_neg_one] using tendsto_inv_nhdsGT_zero (𝕜 := ℝ)
  have hlin : Tendsto (fun θ : ℝ => -(2 * θ)) (𝓝[>] 0) (𝓝 0) := by
    have h : Continuous fun θ : ℝ => -(2 * θ) := by fun_prop
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  have htop := hinv.atTop_add hlin
  refine not_tendsto_nhds_of_tendsto_atTop (htop.congr fun θ => ?_) 0
  norm_num [ex]
  ring

end IrreversibleEmissionReductionTest
