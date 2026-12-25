/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SelbergClassDerivativeAPointsLandauRight

open Complex MetaMathlibExt

-- A tuple containing one still gives the integer-product frequency.
example (s : ℂ) : exp (↑(Real.log 6) * s) = (2 : ℂ) ^ s * (3 : ℂ) ^ s := by
  have h := exp_log_nat_prod_mul ![2, 1, 3] (by intro i; fin_cases i <;> decide) s
  norm_num [Fin.prod_univ_succ] at h ⊢
  exact h
