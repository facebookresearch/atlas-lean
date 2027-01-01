/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all Domains.Biology.PopulationDynamics.InducibleDefencePredatorPrey

/-!
# Tests for the predator–prey model with inducible defence

For $\omega = 1/2$, $\phi = 1$, $\xi = 3$ and $\delta = 1$ the transcritical threshold is $m = 2$:
the invasion rate is $1/2$ at $m = 1$ and $-1/4$ at $m = 3$, so the prey-only equilibrium is
locally exponentially stable at $m = 3$, while at $m = 1$ it has an unstable direction and a
coexistence equilibrium exists.
-/

namespace DomainsTest.Biology.PopulationDynamics.InducibleDefencePredatorPrey

open Domains.Biology.PopulationDynamics.InducibleDefence

-- Parameters with `ω = 1/2`, `φ = 1`, `ξ = 3` and `δ = 1`.
noncomputable def P₀ : Params := ⟨1 / 2, 1, 3, 1⟩

theorem admissible_P₀ : P₀.Admissible := by norm_num [Params.admissible_iff, P₀]

theorem death_lt_conversion_P₀ : P₀.death < P₀.conversion := show (1 : ℝ) < 3 by norm_num

-- The transcritical threshold is `3 / 1 - 1 = 2`.
theorem transcriticalThreshold_P₀ : transcriticalThreshold P₀ = 2 := by
  norm_num [transcriticalThreshold_eq, P₀]

-- The invasion rate changes sign across the threshold.
example : invasionRate P₀ 1 = 1 / 2 := by norm_num [invasionRate_eq, P₀]

example : invasionRate P₀ 3 = -1 / 4 := by norm_num [invasionRate_eq, P₀]

-- Above the threshold the prey-only equilibrium is locally exponentially stable.
example : MathlibExt.Analysis.ODE.IsLocallyExponentiallyStable (field P₀ 3) ![1, 0] :=
  (stable_preyOnly P₀ admissible_P₀ death_lt_conversion_P₀
    (by rw [transcriticalThreshold_P₀]; norm_num)).1

-- Below the threshold it has an eigenvalue with positive real part, and prey and predators
-- coexist at an equilibrium.
example : ∃ z ∈ spectrum ℂ ((!![-1, -(1 / (1 + 1)); 0, invasionRate P₀ 1] :
    Matrix (Fin 2) (Fin 2) ℝ).map (algebraMap ℝ ℂ)), 0 < z.re :=
  (exists_eigenvalue_re_pos_preyOnly P₀ admissible_P₀ death_lt_conversion_P₀ one_pos
    (by rw [transcriticalThreshold_P₀]; norm_num)).2

example : ∃ x : Fin 2 → ℝ, field P₀ 1 x = 0 ∧ 0 < x 0 ∧ x 0 < 1 ∧ 0 < x 1 :=
  exists_coexistence P₀ admissible_P₀ death_lt_conversion_P₀ one_pos
    (by rw [transcriticalThreshold_P₀]; norm_num)

end DomainsTest.Biology.PopulationDynamics.InducibleDefencePredatorPrey
