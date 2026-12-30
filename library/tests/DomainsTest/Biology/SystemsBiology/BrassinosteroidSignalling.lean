/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.SystemsBiology.BrassinosteroidSignalling

/-!
# Tests for the brassinosteroid signalling model

Examples of `field_eq`, `wellPosed`, `existsUnique_steadyState` and `linearization`: the field at
the origin and the solution from the origin for the parameter set with every constant equal to
`1` and both Hill exponents equal to `2`, the unique steady state for any parameters, and, at a
steady state for any parameters, local exponential stability from a Hurwitz Jacobian and a
Jacobian that is not Hurwitz on the boundary `a₂ a₁ = a₀`.
-/

open Set Polynomial MathlibExt.Analysis.ODE Domains.Biology.SystemsBiology.BrassinosteroidSignalling

namespace DomainsTest.Biology.SystemsBiology.BrassinosteroidSignalling

/-- Every constant equal to `1` and both Hill exponents equal to `2`. -/
noncomputable def unitParams : Params where
  βk := 1
  βb := 1
  κ := 1
  θb := 1
  ε := 1
  δz := 1
  ρz := 1
  θz := 1
  hb := 2
  hz := 2
  βk_pos := one_pos
  βb_pos := one_pos
  one_le_κ := le_rfl
  θb_pos := one_pos
  ε_pos := one_pos
  δz_pos := one_pos
  ρz_pos := one_pos
  θz_pos := one_pos

-- At the origin only BR synthesis acts: `F(0, 0, 0) = (1, 0, 0)`.
example : field unitParams 0 = ![1, 0, 0] := by
  rw [field_eq]
  ext i
  fin_cases i <;> simp [unitParams]

-- The solution from the origin exists for all `t ≥ 0`, stays in `M = [0, 2] × [0, 1]²`, and every
-- solution from the origin equals it.
example : ∃ x : ℝ → Fin 3 → ℝ, x 0 = 0 ∧ (∀ t, 0 ≤ t → x t ∈ Icc (0 : Fin 3 → ℝ) ![2, 1, 1]) ∧
    ∀ y : ℝ → Fin 3 → ℝ, y 0 = 0 → IsForwardSolution (field unitParams) y →
      ∀ t, 0 ≤ t → y t = x t := by
  have hM : ![1 + unitParams.βk * unitParams.κ, 1, 1] = ![2, 1, 1] := by
    norm_num [unitParams]
  obtain ⟨x, hx0, -, -, hxM, huniq⟩ := wellPosed unitParams (x₀ := 0)
    ⟨le_rfl, by rw [hM]; intro i; fin_cases i <;> norm_num⟩
  exact ⟨x, hx0, fun t ht => hM ▸ hxM t ht, huniq⟩

-- For any parameters the model has exactly one steady state in `M`.
example (p : Params) : ∃! x : Fin 3 → ℝ,
    x ∈ Icc (0 : Fin 3 → ℝ) ![1 + p.βk * p.κ, 1, 1] ∧ field p x = 0 :=
  existsUnique_steadyState p

-- A Hurwitz Jacobian at the steady state gives local exponential stability.
example (p : Params) {xs : Fin 3 → ℝ} (hxs : xs ∈ Icc (0 : Fin 3 → ℝ) ![1 + p.βk * p.κ, 1, 1])
    (hf : field p xs = 0)
    (hH : (LinearMap.toMatrix'
      (fderiv ℝ (field p) xs : (Fin 3 → ℝ) →ₗ[ℝ] Fin 3 → ℝ)).IsHurwitz) :
    IsLocallyExponentiallyStable (field p) xs := by
  obtain ⟨a₂, a₁, a₀, -, hiff, hst, -⟩ := linearization p hxs hf _ rfl
  obtain ⟨h2, h0, h20⟩ := hiff.1 hH
  obtain ⟨δ, C, α, hδ, hC, hα, h⟩ := hst h2 h0 h20
  exact ⟨δ, C, α, hδ, hC, hα, fun x hx hx0 t ht => (h (x 0) hx0).2 x hx rfl t ht⟩

-- On the boundary `a₂ a₁ = a₀` (with `a₂, a₀ > 0`) the Jacobian is not Hurwitz: `i √a₁` is an
-- eigenvalue with real part `0`.
example (p : Params) {xs : Fin 3 → ℝ} (hxs : xs ∈ Icc (0 : Fin 3 → ℝ) ![1 + p.βk * p.κ, 1, 1])
    (hf : field p xs = 0) (J : Matrix (Fin 3) (Fin 3) ℝ)
    (hJ : J = LinearMap.toMatrix' (fderiv ℝ (field p) xs : (Fin 3 → ℝ) →ₗ[ℝ] Fin 3 → ℝ)) :
    ∃ a₂ a₁ a₀ : ℝ, J.charpoly = X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀ ∧
      (0 < a₂ → 0 < a₀ → a₀ = a₂ * a₁ → ¬ J.IsHurwitz) := by
  obtain ⟨a₂, a₁, a₀, hcub, -, -, himag⟩ := linearization p hxs hf J hJ
  refine ⟨a₂, a₁, a₀, hcub, fun h2 h0 h20 hH => ?_⟩
  have := hH _ (himag h2 h0 h20).2.1
  simp at this

end DomainsTest.Biology.SystemsBiology.BrassinosteroidSignalling
