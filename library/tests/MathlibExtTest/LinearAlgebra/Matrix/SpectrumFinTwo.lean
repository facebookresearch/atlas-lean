/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.SpectrumFinTwo

@[expose] public section

open Matrix

namespace MathlibExtTest.LinearAlgebra.Matrix.SpectrumFinTwo

/-- The real spectrum of `diag(1, -1)` is `{1, -1}`. -/
example : spectrum ℝ !![(1 : ℝ), 0; 0, -1] = {1, -1} := by
  rw [spectrum_real_fin_two_of_symm]
  norm_num

/-- The swap matrix `!![0, 1; 1, 0]` has largest eigenvalue `1`. -/
example (h : (!![(0 : ℝ), 1; 1, 0]).IsHermitian) : h.lambdaMax = 1 := by
  rw [h.lambdaMax_eq_of_eq_fin_two rfl]
  norm_num

/-- A repeated eigenvalue: `2 I` has largest eigenvalue `2`. -/
example (h : (!![(2 : ℝ), 0; 0, 2]).IsHermitian) : h.lambdaMax = 2 := by
  rw [h.lambdaMax_eq_of_eq_fin_two rfl]
  norm_num

/-- The general formula on `!![3, 2; 2, 0]`, whose eigenvalues are `4` and `-1`. -/
example (h : (!![(3 : ℝ), 2; 2, 0]).IsHermitian) : h.lambdaMax = 4 := by
  rw [h.lambdaMax_eq_of_eq_fin_two rfl,
    show ((3 - 0) / 2 : ℝ) ^ 2 + 2 ^ 2 = (5 / 2) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]
  norm_num

/-- The swap matrix has a unit eigenvector for its eigenvalue `1`. -/
example : ∃ v : Fin 2 → ℝ, v ⬝ᵥ v = 1 ∧ !![(0 : ℝ), 1; 1, 0] *ᵥ v = (1 : ℝ) • v :=
  exists_dotProduct_self_eq_one_of_mem_spectrum (by
    rw [spectrum_real_fin_two_of_symm]
    norm_num)

end MathlibExtTest.LinearAlgebra.Matrix.SpectrumFinTwo
