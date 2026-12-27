/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.GeneralizedHouseholderSpectrum
import Mathlib.Tactic.NormNum

open Matrix Polynomial Submodule WithLp
open scoped Matrix.Norms.L2Operator

private def e0 : Fin 2 → ℝ := ![1, 0]
private def e1 : Fin 2 → ℝ := ![0, 1]

-- Dimension 1 boundary (`Unit`): `H = 0` at `β = 1`, `τ = 1`, projection onto `⊥`.
example :
    (generalizedHouseholder 1 (fun _ : Unit => (1 : ℝ))).det = 0 ∧
    (generalizedHouseholder 1 (fun _ : Unit => (1 : ℝ))).charpoly = X ∧
    ‖generalizedHouseholder 1 (fun _ : Unit => (1 : ℝ))‖ ≤ 1 := by
  have hk : (fun _ : Unit => (1 : ℝ)) ≠ 0 := fun h => by simpa using congrFun h ()
  have h := generalizedHouseholder_spectrum_det_norm 1 (fun _ : Unit => (1 : ℝ)) hk
  refine ⟨by simpa [dotProduct] using h.2.2.1, ?_, ?_⟩
  · simpa [dotProduct] using h.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.1.mpr (by norm_num [dotProduct])

-- Dimension 2, standard reflection (`β = 2`, unit normal `e0`, `τ = 2`).
example :
    spectrum ℝ (generalizedHouseholder 2 e0) = {1, -1} ∧
    ‖generalizedHouseholder 2 e0‖ ≤ 1 ∧
    (generalizedHouseholder 2 e0).toEuclideanLin =
      (ℝ ∙ toLp 2 e0)ᗮ.reflection.toLinearEquiv.toLinearMap := by
  have hk : e0 ≠ 0 := fun h => by simpa [e0] using congrFun h 0
  have h := generalizedHouseholder_spectrum_det_norm 2 e0 hk
  have hdot : e0 ⬝ᵥ e0 = 1 := by norm_num [dotProduct, e0, Fin.sum_univ_two]
  refine ⟨?_, ?_, ?_⟩
  · have hs := h.2.2.2.2.1 (by simp)
    rwa [hdot, show (1 - 2 * 1 : ℝ) = -1 by norm_num] at hs
  · exact h.2.2.2.2.2.2.2.2.1.mpr (by norm_num [hdot])
  · exact h.2.2.2.2.2.2.2.2.2.2 (by norm_num [hdot])

-- Dimension 2, orthogonal projection (`β = 1`, unit normal `e0`, `τ = 1`).
example :
    (generalizedHouseholder 1 e0).toEuclideanLin =
      (ℝ ∙ toLp 2 e0)ᗮ.starProjection.toLinearMap ∧
    (generalizedHouseholder 1 e0).det = 0 := by
  have hk : e0 ≠ 0 := fun h => by simpa [e0] using congrFun h 0
  have h := generalizedHouseholder_spectrum_det_norm 1 e0 hk
  have hdot : e0 ⬝ᵥ e0 = 1 := by norm_num [dotProduct, e0, Fin.sum_univ_two]
  exact ⟨h.2.2.2.2.2.2.2.2.2.1 (by norm_num [hdot]), by simpa [hdot] using h.2.2.1⟩

-- Degenerate case `β = 0`: `H = 1`, norm at most 1, `τ = 0` boundary.
example :
    generalizedHouseholder 0 e0 = 1 ∧ ‖generalizedHouseholder 0 e0‖ ≤ 1 := by
  have hk : e0 ≠ 0 := fun h => by simpa [e0] using congrFun h 0
  have h := generalizedHouseholder_spectrum_det_norm 0 e0 hk
  exact ⟨h.2.2.2.2.2.2.1 rfl, h.2.2.2.2.2.2.2.2.1.mpr (by norm_num [dotProduct])⟩

-- Non-unit normal (`k = ![2, 0]`, `β = 3/4`, so `τ = 3 > 2`): operator norm exceeds 1.
example : ¬ ‖generalizedHouseholder (3 / 4) ![2, 0]‖ ≤ 1 := by
  have hk : (![2, 0] : Fin 2 → ℝ) ≠ 0 := fun h => by simpa using congrFun h 0
  have h := generalizedHouseholder_spectrum_det_norm (3 / 4) ![2, 0] hk
  rw [h.2.2.2.2.2.2.2.2.1]
  norm_num [dotProduct, Fin.sum_univ_two]

-- Negative `β` (`τ < 0`): operator norm exceeds 1 and eigenspaces split cleanly.
example :
    ¬ ‖generalizedHouseholder (-1) e1‖ ≤ 1 ∧
    Module.End.eigenspace (generalizedHouseholder (-1) e1).toEuclideanLin 1 =
      (ℝ ∙ toLp 2 e1)ᗮ ∧
    Module.End.eigenspace (generalizedHouseholder (-1) e1).toEuclideanLin 2 =
      ℝ ∙ toLp 2 e1 := by
  have hk : e1 ≠ 0 := fun h => by simpa [e1] using congrFun h 1
  have h := generalizedHouseholder_spectrum_det_norm (-1) e1 hk
  have hdot : e1 ⬝ᵥ e1 = 1 := by norm_num [dotProduct, e1, Fin.sum_univ_two]
  have heig := h.2.2.2.2.2.1 (by norm_num)
  refine ⟨?_, heig.1, ?_⟩
  · rw [h.2.2.2.2.2.2.2.2.1]; norm_num [hdot]
  · have he := heig.2
    rwa [hdot, show (1 - (-1) * 1 : ℝ) = 2 by norm_num] at he
