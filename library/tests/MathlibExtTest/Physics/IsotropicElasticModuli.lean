/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Physics.IsotropicElasticModuli
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp

/-!
# Isotropic elastic moduli checks

1. The isotropic Hooke law $\varepsilon = ((1 + \sigma) S - \sigma \operatorname{tr}(S) I) / Y$
   satisfies the hypothesis of `isotropic_elastic_moduli`, so the theorem is not vacuous.
2. Applied to that law with $Y = 1$ and $\sigma = 1/4$, the theorem gives the pure-shear relation
   $g = \frac{2}{5} \cdot 2 \varepsilon_{xy}$, the shear modulus being $\mu = 2/5$.
3. The only pair $(Y, \sigma)$ with bulk and shear moduli $K = \mu = 1$ is $(9/4, 1/8)$.
-/

open Matrix WantedExt.Physics

namespace MathlibExtTest.Physics.IsotropicElasticModuli

-- 1. The isotropic Hooke law satisfies the hypothesis.
example (Y σ : ℝ) (hY : Y ≠ 0) (Q : Matrix (Fin 3) (Fin 3) ℝ) (s : Fin 3 → ℝ)
    (hQ : Qᵀ * Q = 1) :
    Y⁻¹ • ((1 + σ) • (Q * diagonal s * Qᵀ) -
        (σ * trace (Q * diagonal s * Qᵀ)) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) =
      Q * diagonal (fun i => (s i - σ * (∑ j, s j - s i)) / Y) * Qᵀ := by
  have hQ' : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQ
  have htr : trace (Q * diagonal s * Qᵀ) = ∑ j, s j := by
    rw [trace_mul_comm, ← Matrix.mul_assoc, hQ, Matrix.one_mul, trace_diagonal]
  have hd : diagonal (fun i => (s i - σ * (∑ j, s j - s i)) / Y) =
      Y⁻¹ • ((1 + σ) • diagonal s - (σ * ∑ j, s j) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) := by
    ext i j
    by_cases h : i = j
    · subst h
      simp [diagonal_apply_eq]
      field_simp
      ring
    · simp [diagonal_apply_ne _ h, one_apply_ne h]
  rw [htr, hd, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hQ']

-- 2. The shear relation for the isotropic Hooke law with `Y = 1` and `σ = 1 / 4`.
example (g : ℝ)
    (strain : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (hHooke : ∀ (Q : Matrix (Fin 3) (Fin 3) ℝ) (s : Fin 3 → ℝ), Qᵀ * Q = 1 →
      strain (Q * diagonal s * Qᵀ) =
        Q * diagonal (fun i => (s i - 1 / 4 * (∑ j, s j - s i)) / 1) * Qᵀ) :
    g = 2 / 5 * (2 * strain !![0, g, 0; g, 0, 0; 0, 0, 0] 0 1) := by
  have h := (isotropic_elastic_moduli (Y := 1) (σ := 1 / 4) one_pos (by norm_num) (by norm_num)
    strain hHooke).2.1 g
  norm_num at h
  exact h

-- 3. The moduli `K = μ = 1` come from `(Y, σ) = (9 / 4, 1 / 8)` and from no other pair.
example (strain : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (hHooke : ∀ (Q : Matrix (Fin 3) (Fin 3) ℝ) (s : Fin 3 → ℝ), Qᵀ * Q = 1 →
      strain (Q * diagonal s * Qᵀ) =
        Q * diagonal (fun i => (s i - 1 / 4 * (∑ j, s j - s i)) / 1) * Qᵀ)
    (p : ℝ × ℝ) (hp : 0 < p.1 ∧ -1 < p.2 ∧ p.2 < 1 / 2 ∧
      p.1 / (3 * (1 - 2 * p.2)) = 1 ∧ p.1 / (2 * (1 + p.2)) = 1) :
    p = (9 / 4, 1 / 8) := by
  have h := (isotropic_elastic_moduli (Y := 1) (σ := 1 / 4) one_pos (by norm_num) (by norm_num)
    strain hHooke).2.2.2.2.1 1 1 one_pos one_pos
  exact h.unique hp (by norm_num)

end MathlibExtTest.Physics.IsotropicElasticModuli
