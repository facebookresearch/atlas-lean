/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.MichaelisMentenSelkov

/-! # Tests for the Michaelis–Menten Selkov system -/

namespace DomainsTest.Biology.Dynamics.MichaelisMentenSelkov

open Filter Topology Domains.Biology.Dynamics.MichaelisMentenSelkov

-- `γ = 2`, `α = 1`, `β = 1`, `ν = 1/2`: the steady state is `(3, 1)`, stable since `γ ≤ 3`.
private noncomputable def ex : Parameters where
  γ := 2
  α := 1
  β := 1
  ν := 1 / 2
  one_lt_γ := by norm_num
  α_pos := one_pos
  β_pos := one_pos
  ν_pos := by norm_num
  ν_lt_one := by norm_num

-- The reaction term at `(3, 1)` is `3 / (1 + (1 + 3) / 2) = 1`.
example : ex.rate 3 1 = 1 := by
  rw [Parameters.rate_def]
  norm_num [ex]

-- The steady-state formula gives `(3, 1)`, a zero of the field.
example : ex.field ![3, 1] = 0 := by
  rw [ex.field_eq_zero_iff _ (by norm_num) (by norm_num)]
  funext i
  fin_cases i <;> norm_num [ex]

-- No other state with positive coordinates is a zero of the field.
example : ex.field ![1, 1] ≠ 0 := by
  rw [Ne, ex.field_eq_zero_iff _ (by norm_num) (by norm_num)]
  intro h
  have := congrFun h 0
  norm_num [ex] at this

-- Stable branch: `γ = 2 ≤ 3`, so the Jacobian at the steady state is Hurwitz.
example : ∃ J : Matrix (Fin 2) (Fin 2) ℝ,
    HasFDerivAt ex.field (LinearMap.toContinuousLinearMap (Matrix.toLin' J)) ex.steadyState ∧
      J.IsHurwitz := by
  obtain ⟨J, hJ, hstab, -⟩ := ex.steadyState_stability
  exact ⟨J, hJ, (hstab (Or.inl (by norm_num [ex]))).1⟩

-- `γ = 3`, `α = 1`, `β = 1`, `ν = 1/5`: `x* = 3/2 < 3` and `α₀ = 8/15 < 1`.
private noncomputable def ex2 : Parameters where
  γ := 3
  α := 1
  β := 1
  ν := 1 / 5
  one_lt_γ := by norm_num
  α_pos := one_pos
  β_pos := one_pos
  ν_pos := by norm_num
  ν_lt_one := by norm_num

-- Unstable branch: the Jacobian has an eigenvalue with positive real part.
example : ∃ J : Matrix (Fin 2) (Fin 2) ℝ,
    HasFDerivAt ex2.field (LinearMap.toContinuousLinearMap (Matrix.toLin' J)) ex2.steadyState ∧
      ∃ μ ∈ spectrum ℂ (J.map (algebraMap ℝ ℂ)), 0 < μ.re := by
  obtain ⟨J, hJ, -, hunst⟩ := ex2.steadyState_stability
  exact ⟨J, hJ, hunst (by norm_num [ex2]) (by norm_num [ex2])⟩

-- The escape threshold for `α = 1`, `γ = 2` serves every `β > 0`, `0 < ν < 1`, e.g. `ex`.
example : ∃ ε > 0, ∀ z : ℝ → Fin 2 → ℝ, MathlibExt.Analysis.ODE.IsForwardSolution ex.field z →
    1 / ε < z 0 0 → 0 < z 0 1 →
    z 0 0 * z 0 1 ^ ((2 : ℝ) - 1) < ε → Tendsto (fun t => z t 0 / t) atTop (𝓝 1) := by
  obtain ⟨ε, hε, h⟩ := escape_asymptotics (α := 1) (γ := 2) one_pos (by norm_num)
  exact ⟨ε, hε, fun z hz hx hy hu => (h ex rfl rfl z hz hx hy hu).1⟩

end DomainsTest.Biology.Dynamics.MichaelisMentenSelkov
