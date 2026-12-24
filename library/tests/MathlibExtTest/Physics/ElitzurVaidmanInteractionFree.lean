/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Physics.ElitzurVaidmanInteractionFree
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Tests for the Elitzur–Vaidman interaction-free measurement

Without the object the single-stage port `D₁` is dark, and with the object in arm `2` it fires
with probability `1 / 4`. One Zeno stage (`N = 1`, `θ = π / 2`) never lets the photon survive,
since `cos (π / 2) = 0`, so it is absorbed with probability `1`. Two stages (`N = 2`, `θ = π / 4`)
let it survive with probability `cos (π / 4) ^ 4 = 1 / 4`, and for all large `N` the survival
probability exceeds `1 / 2`.
-/

open Filter Matrix MathlibExt.Physics

namespace MathlibExtTest.Physics.ElitzurVaidmanInteractionFree

-- The single stage: `D₁` is dark without the object and fires with probability `1 / 4` with it.
example :
    let B : Matrix (Fin 2) (Fin 2) ℂ := ((Real.sqrt 2 : ℂ))⁻¹ • !![1, Complex.I; Complex.I, 1]
    let P₁ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]
    let free : Fin 2 → ℂ := P₁ *ᵥ (B *ᵥ (B *ᵥ ![1, 0]))
    let blocked : Fin 2 → ℂ := P₁ *ᵥ (B *ᵥ (P₁ *ᵥ (B *ᵥ ![1, 0])))
    Complex.normSq (free 0) + Complex.normSq (free 1) = 0 ∧
      Complex.normSq (blocked 0) + Complex.normSq (blocked 1) = 1 / 4 :=
  ⟨elitzur_vaidman_interaction_free_measurement.1.2.2,
    elitzur_vaidman_interaction_free_measurement.2.1.2.2⟩

-- One Zeno stage: the photon never survives, and it is absorbed with probability `1`.
example :
    let θ := Real.pi / (2 * ((1 : ℕ) : ℝ))
    let P₁ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]
    let P₂ : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 0, 1]
    let R : Matrix (Fin 2) (Fin 2) ℂ :=
      !![(Real.cos θ : ℂ), -(Real.sin θ : ℂ); (Real.sin θ : ℂ), (Real.cos θ : ℂ)]
    let survive : Fin 2 → ℂ := (P₁ * R) ^ 1 *ᵥ ![1, 0]
    let absorb : Fin 2 → ℂ := P₂ *ᵥ (R *ᵥ ((P₁ * R) ^ 0 *ᵥ ![1, 0]))
    Complex.normSq (survive 0) + Complex.normSq (survive 1) = 0 ∧
      Complex.normSq (absorb 0) + Complex.normSq (absorb 1) = 1 := by
  intro θ P₁ P₂ R survive absorb
  have h := elitzur_vaidman_interaction_free_measurement.2.2.1 1 one_pos
  have hθ : Real.pi / (2 * ((1 : ℕ) : ℝ)) = Real.pi / 2 := by
    push_cast
    ring
  have habsorb := h.2.2.2.2
  rw [Finset.sum_range_one] at habsorb
  refine ⟨h.2.2.2.1.trans ?_, habsorb.trans ?_⟩
  · rw [hθ, Real.cos_pi_div_two]
    norm_num
  · rw [hθ, Real.cos_pi_div_two]
    norm_num

-- Two Zeno stages: the photon survives with probability `cos (π / 4) ^ 4 = 1 / 4`.
example :
    let θ := Real.pi / (2 * ((2 : ℕ) : ℝ))
    let P₁ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]
    let R : Matrix (Fin 2) (Fin 2) ℂ :=
      !![(Real.cos θ : ℂ), -(Real.sin θ : ℂ); (Real.sin θ : ℂ), (Real.cos θ : ℂ)]
    let survive : Fin 2 → ℂ := (P₁ * R) ^ 2 *ᵥ ![1, 0]
    Complex.normSq (survive 0) + Complex.normSq (survive 1) = 1 / 4 := by
  intro θ P₁ R survive
  refine ((elitzur_vaidman_interaction_free_measurement.2.2.1 2 two_pos).2.2.2.1).trans ?_
  have hθ : Real.pi / (2 * ((2 : ℕ) : ℝ)) = Real.pi / 4 := by
    push_cast
    ring
  rw [hθ, Real.cos_pi_div_four, pow_mul, div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

-- For all large `N`, the photon survives the `N` stages with probability above `1 / 2`.
example : ∀ᶠ N : ℕ in atTop, 1 / 2 < Real.cos (Real.pi / (2 * N)) ^ (2 * N) :=
  elitzur_vaidman_interaction_free_measurement.2.2.2.eventually (lt_mem_nhds (by norm_num))

end MathlibExtTest.Physics.ElitzurVaidmanInteractionFree
