/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.GeneralizedContactMatrices

/-!
# Tests for the basic reproduction number of generalized contact matrices

For two groups of sizes $1$ and $2$, the weighted contact matrix has entry
$\tilde G_{12} = G_{12} \cdot 1 / 2$; refining every group into a single subgroup is random
mixing and keeps the spectral radius; and the reproduction number formula holds for every
transmissibility $\Phi \ge 0$.
-/

namespace DomainsTest.Biology.Epidemiology.GeneralizedContactMatrices

open Matrix MathlibExt.Biology.Epidemiology
open MathlibExt.Biology.Epidemiology.GeneralizedContactMatrices

/- The weighted contact matrix of two groups of sizes `1` and `2`. -/
example (G : Matrix (Fin 2) (Fin 2) ℝ) :
    (diagonal (![1, 2] : Fin 2 → ℝ) * G * (diagonal (![1, 2] : Fin 2 → ℝ))⁻¹) 0 1 =
      G 0 1 * 1 / 2 := by
  have hN : ∀ a, 0 < (![1, 2] : Fin 2 → ℝ) a := by
    intro a
    fin_cases a <;> norm_num
  simpa using (r0_seir_eq_div_mul_spectralRadius G hN (Φ := 1) (Ψ := 1) (Γ := 1) zero_le_one
    one_ne_zero zero_lt_one).1 0 1

/- Refining each group into one subgroup is random mixing and keeps the spectral radius. -/
example {K : Type*} [Fintype K] [DecidableEq K] (R : Matrix K K ℝ) (N : K → ℝ)
    (hN : ∀ i, 0 < N i) :
    spectralRadius ℂ ((Matrix.of (fun p q : K × Unit => R p.1 q.1) *
        (diagonal fun p : K × Unit => N p.1)⁻¹).map (algebraMap ℝ ℂ)) =
      spectralRadius ℂ ((R * (diagonal N)⁻¹).map (algebraMap ℝ ℂ)) := by
  refine (spectralRadius_eq_of_randomMixing R N _ _ hN (fun p => hN p.1) ?_ ?_).2
  · intro i j
    by_cases h : i = j
    · subst h
      simp
    · simp [h]
  · intro i α j β
    simp only [Matrix.of_apply]
    field_simp [(hN i).ne', (hN j).ne']

/- The reproduction number of the generalized contact matrix, for any `Φ ≥ 0`. -/
example {ι : Type*} [Fintype ι] [DecidableEq ι] (G : Matrix ι ι ℝ) {N : ι → ℝ}
    (hN : ∀ a, 0 < N a) {Φ : ℝ} (hΦ : 0 ≤ Φ) :
    NextGenerationMatrix.R0 (fromBlocks 0 (Φ • (diagonal N * G * (diagonal N)⁻¹)) 0 0)
        (fromBlocks ((2 : ℝ) • 1) 0 (-((2 : ℝ) • 1)) ((3 : ℝ) • 1)) =
      Φ / 3 *
        (spectralRadius ℂ ((diagonal N * G * (diagonal N)⁻¹).map (algebraMap ℝ ℂ))).toReal :=
  (r0_seir_eq_div_mul_spectralRadius G hN hΦ two_ne_zero (by norm_num)).2

end DomainsTest.Biology.Epidemiology.GeneralizedContactMatrices
