/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.ODE.CubeRootPicard
import Mathlib.Analysis.ODE.ExistUnique

open Set Real
open scoped NNReal

-- Negative cubes use the negative real root, not the total real-power operation at a negative base.
example {u : ℝ} (hu : 0 < u) : cubeRootPicardField 1 (-(u ^ 3)) = -u := by
  have hu3 : ¬ 0 ≤ -(u ^ 3) := not_le.mpr (neg_neg_of_pos (pow_pos hu 3))
  simp only [cubeRootPicardField, ite_eq_right hu3, neg_neg, one_mul]
  rw [show (u ^ 3) ^ (3 : ℝ)⁻¹ = u from pow_rpow_inv_natCast (n := 3) hu.le (by decide)]

-- The textbook's minimum with our α, M and L gives the stated half-width.
example : min (1 / 2 : ℝ) ((1 / 2) / (3 + 2 * (1 / 2))) = 1 / 8 := by norm_num

-- Applying Mathlib's Picard theorem to the certificate produces an actual local solution.
example : ∃ y : ℝ → ℝ, y 1 = 1 ∧ ∀ t ∈ Icc (7 / 8 : ℝ) (9 / 8),
    HasDerivWithinAt y (cubeRootPicardField t (y t)) (Icc (7 / 8) (9 / 8)) t :=
  cubeRootPicard_at_one.2.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

-- Already a tiny state interval rules out an arbitrarily large proposed Lipschitz bound.
example : ¬ LipschitzOnWith 1000 (cubeRootPicardField 1) (Icc (-(1 / 100 : ℝ)) (1 / 100)) :=
  cubeRootPicard_at_zero.1 _ (by norm_num) _

-- The failure of the hypothesis does not rule out an ordinary derivative at the initial time.
example : ∃ y : ℝ → ℝ, y 1 = 0 ∧ HasDerivAt y 0 1 := by
  obtain ⟨y, hy, hd⟩ := cubeRootPicard_at_zero.2
  exact ⟨y, hy, by simpa [hy, cubeRootPicardField] using hd 1⟩
