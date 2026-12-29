/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.RowSumGrowthRate
import Mathlib.Algebra.BigOperators.Fin

/-! # Tests for `MathlibExt.LinearAlgebra.Matrix.RowSumGrowthRate` -/

namespace MathlibExtTest.LinearAlgebra.Matrix.RowSumGrowthRate

open Finset Filter Topology

-- Test section: a nonnegative matrix whose rows all sum to `3` has spectral radius `3`.
example : spectralRadius ℂ ((!![1, 2; 3, 0] : Matrix (Fin 2) (Fin 2) ℝ).map (algebraMap ℝ ℂ)) =
    ENNReal.ofReal 3 := by
  set C : Matrix (Fin 2) (Fin 2) ℝ := !![1, 2; 3, 0]
  have hC : ∀ i j, 0 ≤ C i j := fun i j => by fin_cases i <;> fin_cases j <;> norm_num [C]
  obtain ⟨hlim, -, hrow⟩ := Matrix.tendsto_maxRowSum_pow_spectralRadius hC
  have hsum : (fun i => ∑ j, C i j) = fun _ => 3 := funext fun i => by
    fin_cases i <;> norm_num [C, Fin.sum_univ_two]
  have hR : ∀ H : ℕ, (univ.sup' univ_nonempty fun i => ∑ j, (C ^ H) i j) = 3 ^ H := fun H => by
    have hi : ∀ i, ∑ j, (C ^ H) i j = 3 ^ H := fun i => by
      have := hrow H i
      simp only [hsum, inf'_const, sup'_const] at this
      exact le_antisymm this.2 this.1
    simp only [hi, sup'_const]
  refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop 1] with H hH
  rw [hR, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_one_div_cancel (by
    exact_mod_cast (Nat.one_le_iff_ne_zero.1 hH)), Real.rpow_one]

end MathlibExtTest.LinearAlgebra.Matrix.RowSumGrowthRate
