/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.InfiniteHorizonLQR
import Mathlib.Algebra.Order.Star.Real

open Matrix

namespace CSLibExt.MachineLearning.LinearQuadraticRegulator

-- The scalar matrix `c` as a `1 × 1` matrix.
private abbrev sc (c : ℝ) : Matrix (Fin 1) (Fin 1) ℝ := c • 1

private theorem isConvergent_zero : IsConvergent (0 : Matrix (Fin 1) (Fin 1) ℝ) := by
  intro μ hμ
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have h := hv.apply_eq_smul
  simp only [Matrix.map_zero, map_zero, LinearMap.zero_apply] at h
  rcases smul_eq_zero.1 h.symm with h0 | h0
  · simp [h0]
  · exact absurd h0 hv.2

-- The scalar plant `x ↦ 2 x + u` with `C = R = 1`: stabilizable and detectable, and
-- `p = 2 + √5` solves the algebraic Riccati equation.
private theorem stab : IsStabilizable (sc 2) (sc 1) :=
  ⟨sc (-2), by convert isConvergent_zero using 1; ext i j; fin_cases i; fin_cases j; simp⟩

private theorem det : IsDetectable (sc 1) (sc 2) :=
  ⟨sc (-2), by convert isConvergent_zero using 1; ext i j; fin_cases i; fin_cases j; simp⟩

private theorem fixed :
    riccatiMap (sc 2) (sc 1) ((sc 1)ᵀ * sc 1) (sc 1) (sc (2 + √5)) = sc (2 + √5) := by
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hp : 0 < 1 + (2 + √5) := by positivity
  ext i j
  fin_cases i; fin_cases j
  simp [riccatiMap]
  field_simp
  nlinarith [h5]

private theorem fixed_psd : (sc (2 + √5)).PosSemidef :=
  PosSemidef.one.smul (by positivity)

private theorem hR : (sc 1).PosDef := by simpa using PosDef.one

private abbrev x₁ : Fin 1 → ℝ := fun _ => 1

-- Part 2: from `x₀ = 1` the optimal feedback costs `2 + √5`.
example (u : ℕ → Fin 1 → ℝ)
    (hu : ∀ k, u k = -(riccatiGain (sc 2) (sc 1) (sc 1) (sc (2 + √5)) *ᵥ
      lqrState (sc 2) (sc 1) x₁ u k)) :
    lqrInfiniteCost (sc 2) (sc 1) ((sc 1)ᵀ * sc 1) (sc 1) x₁ u = ENNReal.ofReal (2 + √5) := by
  have h := ((lqrInfiniteCost_stabilizing_feedback (sc 2) (sc 1) (sc 1) hR stab det fixed_psd
    fixed).2.1 x₁).2 u hu
  rw [h.2]
  congr 1
  simp [dotProduct, Matrix.mulVec]

-- Part 3 with `L = 2`, for which `A - B L = 0`: the Stein series is `Q + Lᵀ R L = 5`, the
-- feedback `u_k = -2 x_k` costs `5` from `x₀ = 1`, and `2 + √5 ≤ 5`.
private theorem hL : IsConvergent (sc 2 - sc 1 * sc 2) := by
  convert isConvergent_zero using 1; ext i j; fin_cases i; fin_cases j; simp

private theorem stein :
    steinSeries (sc 2 - sc 1 * sc 2) ((sc 1)ᵀ * sc 1 + (sc 2)ᵀ * sc 1 * sc 2) = sc 5 := by
  have h := ((lqrInfiniteCost_stabilizing_feedback (sc 2) (sc 1) (sc 1) hR stab det fixed_psd
    fixed).2.2 (sc 2) hL).2.2.1 ((sc 1)ᵀ * sc 1 + (sc 2)ᵀ * sc 1 * sc 2)
    (by ext i j; fin_cases i; fin_cases j; simp)
  rw [← h]
  ext i j; fin_cases i; fin_cases j; norm_num

example (u : ℕ → Fin 1 → ℝ) (hu : ∀ k, u k = -(sc 2 *ᵥ lqrState (sc 2) (sc 1) x₁ u k)) :
    lqrInfiniteCost (sc 2) (sc 1) ((sc 1)ᵀ * sc 1) (sc 1) x₁ u = ENNReal.ofReal 5 := by
  have h := (((lqrInfiniteCost_stabilizing_feedback (sc 2) (sc 1) (sc 1) hR stab det fixed_psd
    fixed).2.2 (sc 2) hL).2.2.2.1 x₁).2 u hu
  rw [h, stein]
  congr 1
  simp [dotProduct, Matrix.mulVec]

example : 2 + √5 ≤ 5 := by
  have h := ((lqrInfiniteCost_stabilizing_feedback (sc 2) (sc 1) (sc 1) hR stab det fixed_psd
    fixed).2.2 (sc 2) hL).2.2.2.2.2
  rw [stein] at h
  have := h.dotProduct_mulVec_nonneg x₁
  simp [dotProduct, Matrix.mulVec] at this
  linarith

end CSLibExt.MachineLearning.LinearQuadraticRegulator
