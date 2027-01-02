/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Neuroscience.OjaCrosstalk

/-! # Tests for the two-input Oja rule with crosstalk -/

-- Without crosstalk (`q = 1`), with `v = 2`, `δ = 0` and `c = -1`: the rule is the plain Oja
-- rule, the vector field at a point, the discriminant, the two eigenvalues `3` and `1`, a locally
-- exponentially stable equilibrium, and, since `q = 1 > q* = 2/3`, local exponential stability of
-- the segregated equilibrium `s = (1, -1)/√2`.

namespace DomainsTest.Biology.Neuroscience.OjaCrosstalk

open Domains.Biology.Neuroscience.OjaCrosstalk

/-- `v = 2`, `δ = 0`, `c = -1`, `q = 1`. -/
noncomputable def P₀ : Params :=
  ⟨2, 0, -1, 1, by norm_num, le_rfl, by norm_num, by norm_num, by norm_num [abs_of_neg],
    by norm_num, by norm_num⟩

/-- With `q = 1` the rule with crosstalk is the plain Oja rule. -/
example (C : Matrix (Fin 2) (Fin 2) ℝ) :
    field (crosstalk 1) C = WantedExt.Biology.Neuroscience.OjaRuleWanted.ojaField C :=
  field_crosstalk_one C

/-- At `w = (1, 0)` the field is `ECw - (wᵀCw)w = (2, -1) - 2 (1, 0) = (0, -1)`. -/
example : field (crosstalk 1) (covariance 2 0 (-1)) ![1, 0] = ![0, -1] := by
  rw [field_apply, crosstalk_eq, covariance_eq]
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The discriminant is `(2qc)^2 = 4`. -/
example : discriminant 2 0 (-1) 1 = 4 := by
  rw [discriminant_eq]
  norm_num

/-- The eigenvalues of `EC` are `3` and `1`. -/
example (z : ℂ) :
    z ∈ spectrum ℂ ((crosstalk 1 * covariance 2 0 (-1)).map (algebraMap ℝ ℂ)) ↔
      z = (3 : ℝ) ∨ z = (1 : ℝ) := by
  have h4 : Real.sqrt (discriminant 2 0 (-1) 1) = 2 := by
    rw [discriminant_eq, show ((2 * 1 * -1 + (1 - 1) * (2 * 2 + 0)) ^ 2 + (2 * 1 - 1) * 0 ^ 2 : ℝ)
      = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  obtain ⟨-, μ₁, μ₂, hμ₁, hμ₂, hspec, -⟩ := eigenvalues_eigenlines P₀
  have h1 : μ₁ = 3 := by
    rw [hμ₁]
    simp only [P₀, h4]
    norm_num
  have h2 : μ₂ = 1 := by
    rw [hμ₂]
    simp only [P₀, h4]
    norm_num
  have h := hspec z
  rw [h1, h2] at h
  exact h

/-- Some equilibrium is locally exponentially stable. -/
example : ∃ w : Fin 2 → ℝ, MathlibExt.Analysis.ODE.IsLocallyExponentiallyStable
    (field (crosstalk 1) (covariance 2 0 (-1))) w := by
  have hq : ¬ (P₀.δ = 0 ∧ P₀.q = P₀.v / (P₀.v - P₀.c)) := by
    simp only [P₀]
    norm_num
  obtain ⟨μ₁, μ₂, -, -, -, -, w₁, w₂, -, -, -, -, -, -, hst, -, -⟩ := equilibria_stability P₀ hq
  exact ⟨w₁, (hst w₁ (Set.mem_insert _ _)).2⟩

/-- Without crosstalk the segregated equilibrium `(1, -1)/√2` is locally exponentially stable. -/
example : MathlibExt.Analysis.ODE.IsLocallyExponentiallyStable
    (field (crosstalk 1) (covariance 2 0 (-1))) ![Real.sqrt (2 * 1 - 1) / Real.sqrt 2,
      -(Real.sqrt (2 * 1 - 1) / Real.sqrt 2)] := by
  obtain ⟨s, u, hs, -, -, -, -, -, -, -, -, hgt, -⟩ := unbiased_bifurcation P₀ rfl
  have hq : P₀.v / (P₀.v - P₀.c) < P₀.q := by
    simp only [P₀]
    norm_num
  have h := ((hgt hq).2.1 s (Set.mem_insert _ _)).1
  rw [hs] at h
  exact h

end DomainsTest.Biology.Neuroscience.OjaCrosstalk
