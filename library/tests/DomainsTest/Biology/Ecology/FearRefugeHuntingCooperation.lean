/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.FearRefugeHuntingCooperation
import Mathlib.Tactic.NormNum

/-! # Tests for the fear–refuge–cooperation predator–prey model

At the parameters `ex` (with `r₀ = 2`, `r₁ = 1`, so `N₁ = 1`) the extinction state is unstable and
the prey-only state `E₁ = (1, 0)` is locally exponentially stable; at `exInvade` (with `α = 10`,
`r₀ = 11`, so `N₁ = 10`) the predator invades `E₁`. -/

open MathlibExt.Analysis.ODE Domains.Biology.Ecology.FearRefugeHuntingCooperation

namespace DomainsTest.Biology.Ecology.FearRefugeHuntingCooperation

/-- Parameters with `r₀ = 2`, `α₁ = 1/2`, `m = 1/2` and every other parameter `1`. -/
noncomputable def ex : Params :=
  { r₀ := 2, r₁ := 1, r₂ := 1, k₁ := 1, k₂ := 1, α := 1, a := 1, m := 1 / 2, c := 1,
    α₁ := 1 / 2, d₁ := 1, q := 1, E := 1, c₁ := 1, c₂ := 1 }

theorem ex_admissible : ex.Admissible := by
  constructor <;> norm_num [ex]

-- At `(N, P) = (1, 1)`, `g(1) = 1`, so `N' = 1 - 1 - 2 - 1/2` and `P' = 1/4 - 1 - 1/2`.
example : ex.field ![1, 1] 0 = -5 / 2 := by
  rw [Params.field_zero]
  norm_num [ex]

example : ex.field ![1, 1] 1 = -5 / 4 := by
  rw [Params.field_one]
  norm_num [ex]

-- `E₀` is unstable since `r₀ = 2 > r₁ = 1`.
example : ¬ IsLyapunovStable ex.field 0 :=
  (Params.equilibria_stability ex_admissible).2.1.2.2.2.2 (by norm_num [ex])

-- `(1, 0)` is the only prey-only equilibrium with `N > 0`.
example : ex.field ![1, 0] = 0 :=
  ((Params.equilibria_stability ex_admissible).2.2.1 1 one_pos).2 (by norm_num [ex])

-- At `E₁ = (1, 0)`, `λ_P = 1/4 - 2 < 0`, so `E₁` is locally exponentially stable.
example : IsLocallyExponentiallyStable ex.field ![1, 0] := by
  have h := ((Params.equilibria_stability ex_admissible).2.2.2.2.1 (by norm_num [ex])).2.2.2.1
    (by norm_num [ex])
  norm_num [ex] at h
  exact h

-- Item 4 at `ex`: just above `r₀ = r₁`, the prey-only equilibrium of the model with `r₀ = s` is
-- locally exponentially stable.
example : ∃ δ > 0, ∀ s : ℝ, ex.r₁ < s → s < ex.r₁ + δ →
    IsLocallyExponentiallyStable ({ ex with r₀ := s }).field ![(s - ex.r₁) / ex.r₂, 0] :=
  (Params.equilibria_stability ex_admissible).2.2.2.1

/-- Parameters with `r₀ = 11`, `α = 10`, `α₁ = 1/2`, `m = 1/2` and every other parameter `1`. -/
noncomputable def exInvade : Params :=
  { ex with r₀ := 11, α := 10 }

theorem exInvade_admissible : exInvade.Admissible := by
  constructor <;> norm_num [exInvade, ex]

-- At `E₁ = (10, 0)`, `λ_P = 50/11 - 2 > 0`: the expression of the page is
-- `10 (1 - 5 + 1) + 2 = -28 < 0`, and `E₁` is unstable.
example : ¬ IsLyapunovStable exInvade.field ![10, 0] := by
  have h := ((Params.equilibria_stability exInvade_admissible).2.2.2.2.1
    (by norm_num [exInvade, ex])).2.2.2.2 (by norm_num [exInvade, ex])
  norm_num [exInvade, ex] at h
  exact h

end DomainsTest.Biology.Ecology.FearRefugeHuntingCooperation
