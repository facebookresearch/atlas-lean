/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.GeneralizedHouseholder
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Tactic.NormNum

open Matrix WithLp

private def e₀ : Fin 2 → ℝ := ![1, 0]
private def e₁ : Fin 2 → ℝ := ![0, 1]

-- In dimension one a unit normal spans the whole space; at β = 1 the spectrum is just {0}.
example : spectrum ℝ (generalizedHouseholder 1 (fun _ : Unit => (1 : ℝ))) = {0} := by
  have h : generalizedHouseholder 1 (fun _ : Unit => (1 : ℝ)) = 0 := by
    ext i j
    cases i
    cases j
    norm_num [generalizedHouseholder, Matrix.sub_apply, Matrix.vecMulVec_apply]
  rw [h, spectrum.zero_eq]

-- A normal of length two has effective coefficient four when β = 1, not one.
example : (generalizedHouseholder 1 (fun _ : Unit => (2 : ℝ))).det = -3 := by
  rw [det_generalizedHouseholder]
  norm_num [dotProduct]

-- The same normal yields the zero projection once the coefficient is divided by four.
example : (generalizedHouseholder (1 / 4) (fun _ : Unit => (2 : ℝ))).det = 0 := by
  rw [det_generalizedHouseholder]
  norm_num [dotProduct]

example (β : ℝ) : generalizedHouseholder β e₀ *ᵥ e₁ = e₁ := by
  rw [generalizedHouseholder_mulVec]
  norm_num [dotProduct, e₀, e₁, Fin.sum_univ_two]

example : generalizedHouseholder 0 e₀ = 1 := by
  simp [generalizedHouseholder]

-- A unit vector is sent to a vector of length two when β = 3, outside the claimed interval.
example : ‖toEuclideanCLM (n := Unit) (𝕜 := ℝ)
    (generalizedHouseholder 3 (fun _ : Unit => (1 : ℝ)))
    (toLp 2 (fun _ : Unit => (1 : ℝ)))‖ = 2 := by
  rw [toEuclideanCLM_toLp, generalizedHouseholder_mulVec]
  norm_num [dotProduct, EuclideanSpace.norm_eq]
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : 0 ≤ (2 : ℝ))]
