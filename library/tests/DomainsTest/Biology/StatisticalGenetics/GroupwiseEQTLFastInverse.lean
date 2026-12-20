/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.StatisticalGenetics.GroupwiseEQTLFastInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests of the group-wise eQTL covariance inverse

Two nonzero rank-one matrices give explicit, nonsingular covariance inverses for positive,
negative, and zero group scale, with residual scale `2`.
`DomainsTest.Biology.StatisticalGenetics.GroupwiseEQTLFastInverse.groups` and
`DomainsTest.Biology.StatisticalGenetics.GroupwiseEQTLFastInverse.confounders`
are the group and confounder matrices.

## Main results

* `DomainsTest.Biology.StatisticalGenetics.GroupwiseEQTLFastInverse.positive_scale`
  checks group scale `3`.
* `DomainsTest.Biology.StatisticalGenetics.GroupwiseEQTLFastInverse.negative_scale`
  checks group scale `-3`.
* `DomainsTest.Biology.StatisticalGenetics.GroupwiseEQTLFastInverse.zero_scale`
  checks group scale `0` with a nonzero confounder update.

Source: W. Cheng, Y. Shi, X. Zhang and W. Wang, "Fast and robust group-wise eQTL mapping using
sparse graphical models", BMC Bioinformatics 16 (2015), 2, Theorem 1 and Eqs. (12)–(13),
https://doi.org/10.1186/s12859-014-0421-z.
-/

namespace DomainsTest.Biology.StatisticalGenetics.GroupwiseEQTLFastInverse

open WantedExt.Biology.GroupwiseEQTLFastInverseWanted
open scoped Matrix

private def groups : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 1, 1]

private def confounders : Matrix (Fin 2) (Fin 2) ℝ := !![1, 2; 2, 4]

private theorem positive_scale :
    ((2 : ℝ) ^ 2 • 1 + (3 : ℝ) ^ 2 • (groups * groupsᵀ) +
      confounders * confoundersᵀ)⁻¹ = !![3 / 25, -2 / 25; -2 / 25, 27 / 350] := by
  rw [covariance_inv_eq 2 2 2 groups confounders 3 2 (by norm_num)]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [groups, confounders, Matrix.inv_def, Ring.inverse_eq_inv,
      Matrix.det_fin_two, Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.one_apply, Matrix.vecHead, Matrix.vecTail, Function.swap]

private theorem negative_scale :
    ((2 : ℝ) ^ 2 • 1 + (-3 : ℝ) ^ 2 • (groups * groupsᵀ) +
      confounders * confoundersᵀ)⁻¹ = !![3 / 25, -2 / 25; -2 / 25, 27 / 350] := by
  rw [covariance_inv_eq 2 2 2 groups confounders (-3) 2 (by norm_num)]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [groups, confounders, Matrix.inv_def, Ring.inverse_eq_inv,
      Matrix.det_fin_two, Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.one_apply, Matrix.vecHead, Matrix.vecTail, Function.swap]

private theorem zero_scale :
    ((2 : ℝ) ^ 2 • 1 + (0 : ℝ) ^ 2 • (groups * groupsᵀ) +
      confounders * confoundersᵀ)⁻¹ = !![6 / 29, -5 / 58; -5 / 58, 9 / 116] := by
  rw [covariance_inv_eq 2 2 2 groups confounders 0 2 (by norm_num)]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [groups, confounders, Matrix.inv_def, Ring.inverse_eq_inv,
      Matrix.det_fin_two, Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.one_apply, Matrix.vecHead, Matrix.vecTail, Function.swap]

end DomainsTest.Biology.StatisticalGenetics.GroupwiseEQTLFastInverse
