/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.ParatransgenicBaits

/-! # The Ross–Macdonald model with paratransgenic baits, with and without baits

* Without baits: with $a = b = c = p = \delta = \mu = 1$, $m = 4$ and
  $x = \gamma = \theta = \tau = 0$, the reproduction number is $4$, and the endemic equilibrium is
  $(3/5, 3/8, 0)$.
* With baits: with $a = b = c = \gamma = \theta = \delta = \mu = x = 1$, $p = 1/2$, $m = 10$ and
  $\tau = 0$, the disease-free proportion of removed mosquitoes is $1/5$, the incubation-period
  hazard is $3/2$, the reproduction number is $2$, and the endemic equilibrium is
  $(5/12, 1/7, 6/35)$, with $r_m^* = r_{df}(1 - i_m^*)$.
-/

namespace DomainsTest.Biology.Epidemiology.ParatransgenicBaits

open Domains.Biology.Epidemiology.ParatransgenicBaits

private noncomputable def P₀ : Params where
  a := 1
  b := 1
  c := 1
  m := 4
  p := 1
  x := 0
  γ := 0
  θ := 0
  δ := 1
  μ := 1
  τ := 0
  a_pos := one_pos
  b_pos := one_pos
  c_pos := one_pos
  m_pos := by norm_num
  p_pos := one_pos
  p_le_one := le_rfl
  x_nonneg := le_rfl
  γ_nonneg := le_rfl
  θ_nonneg := le_rfl
  δ_pos := one_pos
  μ_pos := one_pos
  τ_nonneg := le_rfl

private theorem removedFraction_P₀ : P₀.removedFraction = 0 := by
  rw [Params.removedFraction]; simp [P₀]

private theorem incubationHazard_P₀ : P₀.incubationHazard = 1 := by
  rw [Params.incubationHazard]; simp [P₀]

-- Without baits the reproduction number is the Ross–Macdonald number `a² b c m e^{-δτ}/(μδ)`.
example : P₀.reproductionNumber = 4 := by
  rw [P₀.reproductionNumber_of_x_eq_zero rfl]; simp [P₀]

-- The endemic equilibrium.
example : P₀.IsEquilibrium (3 / 5) (3 / 8) 0 := by
  rw [Params.IsEquilibrium, incubationHazard_P₀]
  norm_num [P₀]

-- The constant endemic state is a solution of the delay system.
example : P₀.IsSolution (fun _ => 3 / 5) (fun _ => 3 / 8) (fun _ => 0) := by
  rw [Params.isSolution_const_iff, Params.IsEquilibrium, incubationHazard_P₀]
  norm_num [P₀]

-- The theorem gives the endemic equilibrium with the page's `i_h^* = 3/5`.
example : ∃ im, 0 < im ∧ im < 1 ∧ P₀.IsEquilibrium (3 / 5) im (P₀.removedFraction * (1 - im)) := by
  have hR : 1 < P₀.reproductionNumber := by
    rw [P₀.reproductionNumber_of_x_eq_zero rfl]; norm_num [P₀]
  obtain ⟨-, -, im, h0, h1, h, -⟩ := (P₀.equilibria.2.2 hR)
  refine ⟨im, h0, h1, ?_⟩
  convert h using 1
  rw [P₀.reproductionNumber_of_x_eq_zero rfl, removedFraction_P₀, incubationHazard_P₀]
  norm_num [P₀]

/-! ### With baits -/

private noncomputable def P₂ : Params where
  a := 1
  b := 1
  c := 1
  m := 10
  p := 1 / 2
  x := 1
  γ := 1
  θ := 1
  δ := 1
  μ := 1
  τ := 0
  a_pos := one_pos
  b_pos := one_pos
  c_pos := one_pos
  m_pos := by norm_num
  p_pos := by norm_num
  p_le_one := by norm_num
  x_nonneg := zero_le_one
  γ_nonneg := zero_le_one
  θ_nonneg := zero_le_one
  δ_pos := one_pos
  μ_pos := one_pos
  τ_nonneg := le_rfl

private theorem removedFraction_P₂ : P₂.removedFraction = 1 / 5 := by
  rw [Params.removedFraction]; norm_num [P₂]

private theorem incubationHazard_P₂ : P₂.incubationHazard = 3 / 2 := by
  rw [Params.incubationHazard]; norm_num [P₂]

-- The bait terms lower the reproduction number from `10` without baits to `2`.
example : P₂.reproductionNumber = 2 := by
  rw [Params.reproductionNumber, removedFraction_P₂, incubationHazard_P₂]
  norm_num [P₂]

-- The endemic equilibrium, with `r_m* = r_df (1 - i_m*) = (1/5)(6/7)`.
example : P₂.IsEquilibrium (5 / 12) (1 / 7) (6 / 35) := by
  rw [Params.IsEquilibrium, incubationHazard_P₂]
  norm_num [P₂]

-- The disease-free state `(0, 0, 1/5)` is an equilibrium.
example : P₂.IsEquilibrium 0 0 (1 / 5) := by
  rw [← removedFraction_P₂]; exact P₂.equilibria.1

end DomainsTest.Biology.Epidemiology.ParatransgenicBaits
