/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SquarefullSums.QuadraticIdealCounts

/-!
# Tests for the uniform class estimate
-/

open MathlibExt.NumberTheory.SquarefullSums

open NumberField Real

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] (E : Imaginary p K)

include E in
example : (Fintype.card (ClassGroup (𝓞 K)) : ℝ) ^ 2 ≤
    8 * correction ^ 4 * (p : ℝ) ^ 2 / √p := by
  have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  exact (le_div_iff₀ (Real.sqrt_pos.mpr hp)).mpr E.classNumber_sq_mul_sqrt_le
