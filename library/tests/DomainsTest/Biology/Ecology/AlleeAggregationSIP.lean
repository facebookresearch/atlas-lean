/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.AlleeAggregationSIP

/-!
# Tests for the Allee–aggregation SIP model

Witnesses for the declarations of `Domains.Biology.Ecology.AlleeAggregationSIP` with the
parameters `a₀ = K = a₁ = d₀ = d₁ = d₂ = d₃ = 1`, `a₂ = 2`, `e₀ = 2` and `r = 1 / 2`:

* the zero state is an equilibrium, the constant zero function is a solution, and it stays
  nonnegative;
* for `L = -1 / 2` the predator-free equilibrium is `(1 / 2, 1 / 6, 0)`, and it is an equilibrium;
* at the susceptible density `S = 1` the infected density `(a₂ - d₂ S ^ r) / d₃` and the predator
  density `(e₀ S - a₁) / d₁` are both `1`, and the window `a₁ / e₀ < S < (a₂ / d₂) ^ (1 / r)` is
  `1 / 2 < S < 4`, which contains `S = 1`.
-/

open Domains.Biology.Ecology.AlleeAggregationSIP

namespace DomainsTest.Biology.Ecology.AlleeAggregationSIP

/-- The parameters of the tests. -/
noncomputable def params : Params where
  a₀ := 1
  K := 1
  a₁ := 1
  a₂ := 2
  e₀ := 2
  d₀ := 1
  d₁ := 1
  d₂ := 1
  d₃ := 1
  r := 1 / 2
  a₀_pos := one_pos
  K_pos := one_pos
  a₁_pos := one_pos
  a₂_pos := two_pos
  e₀_pos := two_pos
  d₀_pos := one_pos
  d₁_pos := one_pos
  d₂_pos := one_pos
  d₃_pos := one_pos
  r_pos := by norm_num
  r_lt_one := by norm_num

/-- The Allee threshold `L = -1 / 2` is allowed. -/
example : params.IsAllee (-1 / 2) := by
  constructor <;> simp [params] <;> norm_num

/-- The extinction state is an equilibrium. -/
example (L : ℝ) : params.field L 0 = 0 := by
  ext i
  fin_cases i <;> simp [Params.field]

/-- The zero function is a solution, and it is nonnegative. -/
example (L : ℝ) : params.IsSolution L (fun _ => 0) := by
  intro t _
  have : params.field L (0 : Fin 3 → ℝ) = 0 := by
    ext i
    fin_cases i <;> simp [Params.field]
  rw [show (fun _ : ℝ => (0 : Fin 3 → ℝ)) t = 0 from rfl, this]
  exact hasDerivAt_const _ _

/-- The values of `I` and `P` at `S = 1` and the coexistence window. -/
example : params.coexistenceI 1 = 1 ∧ params.coexistenceP 1 = 1 := by
  simp [Params.coexistenceI, Params.coexistenceP, params]
  norm_num

example : (0 < params.coexistenceI 1 ∧ 0 < params.coexistenceP 1) ↔
    params.a₁ / params.e₀ < 1 ∧ 1 < (params.a₂ / params.d₂) ^ (1 / params.r) :=
  Params.coexistence_window_iff one_pos

/-- The predator-free equilibrium at `L = -1 / 2`: `S₂ = 1 / 2` and `I₂ = 1 / 6`. -/
theorem predatorFreeS_params : params.predatorFreeS = 1 / 2 := by
  simp [Params.predatorFreeS, params]

theorem predatorFreeI_params : params.predatorFreeI (-1 / 2) = 1 / 6 := by
  unfold Params.predatorFreeI
  rw [predatorFreeS_params]
  simp [params]
  norm_num

example : params.field (-1 / 2) (params.predatorFree (-1 / 2)) = 0 :=
  Params.field_predatorFree (by rw [predatorFreeI_params]; norm_num)

end DomainsTest.Biology.Ecology.AlleeAggregationSIP
