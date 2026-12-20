/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.EquityConstrainedDistancing.Equilibria

/-!
# Tests for the Nash equilibria of the two-type social distancing game

On the models with `r = 1`, `I₀ = 1/2`, `α = 1`, `[u_m, u_M] = [0, 1]`, unit masses,
`G = (1, 2)` and no interaction benefits:

* with `T = 1`: staying home costs `G j I₀`, the cost difference of the two actions vanishes for
  the profile `(0, 0)`, and `(0, 0)` is a Nash equilibrium (Corollary 2), of the first form of
  Corollary 1;
* with `T = 0` (no epidemic wave): the infection pressure vanishes, so every two-point profile is
  a Nash equilibrium, in particular the interior profile `(1/2, 1/2)`, which has none of the
  forms of Corollary 1: its hypothesis `T > 0` cannot be dropped.
-/

open MeasureTheory Set

namespace DomainsTest.Biology.Epidemiology.EquityConstrainedDistancing.Equilibria

open Domains.Biology.Epidemiology.EquityConstrainedDistancing Model

-- The model with `[0, 1]`, unit masses, `G = (1, 2)`, no interaction benefits and horizon `T`.
private noncomputable def model (T : ℝ) (hT : 0 ≤ T) : Model where
  r := 1
  I₀ := 1 / 2
  α := fun _ => 1
  um := 0
  uM := 1
  T := T
  n := fun _ => 1
  G := ![1, 2]
  s := fun _ _ => 0
  r_pos := one_pos
  I₀_pos := by norm_num
  I₀_lt_one := by norm_num
  um_nonneg := le_rfl
  um_le_uM := zero_le_one
  T_nonneg := hT
  n_pos := fun _ => one_pos
  G_pos := by simp
  G_lt := by norm_num
  s_nonneg := fun _ _ => le_rfl

-- The model with horizon `1`.
private noncomputable def M₁ : Model := model 1 zero_le_one

-- The model with horizon `0`.
private noncomputable def M₀ : Model := model 0 le_rfl

-- The profile `(0, 0)` puts everyone at `u_m = 0`.
private theorem twoPoint_zero_eq : M₁.twoPoint 0 = fun _ => Measure.dirac 0 := by
  funext j
  simp [twoPoint, M₁, model]

-- At `(0, 0)` the infection pressure vanishes.
private theorem infectionPressure_twoPoint_zero : M₁.infectionPressure (M₁.twoPoint 0) = 0 := by
  rw [twoPoint_zero_eq]
  simp [infectionPressure, freeInfected]

/-- At `(0, 0)`, the mean actions vanish and staying home costs `G j I₀`. -/
example (j : Fin 2) (u : ℝ) : M₁.meanAction (M₁.twoPoint 0) j = 0 ∧
    M₁.cost (M₁.twoPoint 0) 0 u = 1 / 2 := by
  refine ⟨by simp [meanAction, twoPoint_zero_eq], ?_⟩
  rw [cost, infectionPressure_twoPoint_zero]
  simp [meanAction, M₁, model]

/-- At `(0, 0)` the cost difference of the two actions vanishes. -/
example (j : Fin 2) : M₁.costDiff 0 j = 0 := by
  rw [costDiff, infectionPressure_twoPoint_zero]
  simp [M₁, model]

/-- Corollary 2: `(0, 0)` is a Nash equilibrium when `u_m = 0`, of the first form of
Corollary 1. -/
example : M₁.IsNashEquilibrium (M₁.twoPoint 0) ∧ ((0 : Fin 2 → ℝ) 0 = 0 ∧ (0 : Fin 2 → ℝ) 1 = 0) :=
  ⟨isNashEquilibrium_twoPoint_zero (by simp [M₁, model]), by simp⟩

/-- With `T = 1`, every action distribution that is a Nash equilibrium is a two-point profile. -/
example {μ : Fin 2 → Measure ℝ} (hμ : M₁.IsActionDistribution μ)
    (hne : M₁.IsNashEquilibrium μ) :
    ∃ ũ : Fin 2 → ℝ, (∀ j, ũ j ∈ Icc (0 : ℝ) 1) ∧ μ = M₁.twoPoint ũ :=
  M₁.eq_twoPoint_of_isNashEquilibrium (by norm_num [M₁, model]) hμ hne

/-- With `T = 0`, the interior profile `(1/2, 1/2)` is a Nash equilibrium of none of the forms of
Corollary 1. -/
example : M₀.IsNashEquilibrium (M₀.twoPoint ![1 / 2, 1 / 2]) ∧
    ¬ ((![1 / 2, 1 / 2] : Fin 2 → ℝ) 0 = 0 ∨ (![1 / 2, 1 / 2] : Fin 2 → ℝ) 0 = 1 ∨
      (![1 / 2, 1 / 2] : Fin 2 → ℝ) 1 = 0) := by
  have hũ : ∀ j, (![1 / 2, 1 / 2] : Fin 2 → ℝ) j ∈ Icc (0 : ℝ) 1 := by
    intro j; fin_cases j <;> norm_num
  have hF : M₀.infectionPressure (M₀.twoPoint ![1 / 2, 1 / 2]) = 0 := by
    simp [infectionPressure, M₀, model]
  have hΔ : ∀ j, M₀.costDiff ![1 / 2, 1 / 2] j = 0 := by
    intro j
    rw [costDiff, hF]
    simp [M₀, model]
  refine ⟨(isNashEquilibrium_twoPoint_iff hũ).2 fun j => ⟨fun _ => hΔ j, fun _ => (hΔ j).ge,
    fun _ => (hΔ j).le⟩, by norm_num⟩

end DomainsTest.Biology.Epidemiology.EquityConstrainedDistancing.Equilibria
