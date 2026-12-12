/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.RiemannThetaPazukiConstant

open Complex Matrix
open scoped Real

-- `c_D(g)` is at most Pazuki's constant for `g = 7`, the first case covered.
example : Siegel.davidThetaConst 7 ≤
    (2 + 2 / (3 : ℝ) ^ (1 / 4 : ℝ) * (2 : ℝ) ^ (((7 : ℕ) : ℝ) ^ 3 / 4)) ^ 7 :=
  Siegel.davidThetaConst_le le_rfl

-- The comparison for a large genus, where the integer bound is not checked case by case.
example : Siegel.davidThetaConst 100 ≤
    (2 + 2 / (3 : ℝ) ^ (1 / 4 : ℝ) * (2 : ℝ) ^ (((100 : ℕ) : ℝ) ^ 3 / 4)) ^ 100 :=
  Siegel.davidThetaConst_le (by norm_num)

-- Pazuki's Proposition 5.5 (ii) with his constant, for `g ≥ 7`.
example {g : ℕ} (hg : 7 ≤ g) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ ∈ Siegel.fundamentalDomain g) (z : Fin g → ℂ) :
    Siegel.thetaNorm τ z ^ 2 ≤
      (2 + 2 / (3 : ℝ) ^ (1 / 4 : ℝ) * (2 : ℝ) ^ ((g : ℝ) ^ 3 / 4)) ^ g *
        (τ.map im).det ^ (1 / 2 : ℝ) :=
  Siegel.thetaNorm_sq_le_pazuki_const_mul_det_rpow hg hτ z

-- At `z = 0`, for `g = 8`.
example {τ : Matrix (Fin 8) (Fin 8) ℂ} (hτ : τ ∈ Siegel.fundamentalDomain 8) :
    Siegel.thetaNorm τ 0 ^ 2 ≤
      (2 + 2 / (3 : ℝ) ^ (1 / 4 : ℝ) * (2 : ℝ) ^ (((8 : ℕ) : ℝ) ^ 3 / 4)) ^ 8 *
        (τ.map im).det ^ (1 / 2 : ℝ) :=
  Siegel.thetaNorm_sq_le_pazuki_const_mul_det_rpow (by norm_num) hτ 0
