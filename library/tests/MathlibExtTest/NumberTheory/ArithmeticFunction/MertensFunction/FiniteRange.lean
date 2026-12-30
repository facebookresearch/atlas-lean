/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ArithmeticFunction.MertensFunction.FiniteRange

/-! # Tests for `MathlibExt.NumberTheory.ArithmeticFunction.MertensFunction.FiniteRange` -/

namespace MathlibExtTest.MertensFiniteRange

open MetaMathlibExt.MertensSieve MetaMathlibExt.BalazardBordelles

-- The hypothesis `hM_mid` of `MetaMathlibExt.ElMarraki.el_marraki_thm2`, word for word.
example : ∀ u, 685 ≤ u → u < 2160535 → |mertensSum u| ≤ 0.10917 * u / Real.log u :=
  abs_mertensSum_le_mul_div_log_of_mem_Ico

-- At `u = 10^6`: `|M(10^6)| ≤ 7500`.
example : |mertensSum (10 ^ 6)| ≤ 7500 :=
  (abs_mertensSum_le_mul_of_mem_Ico (10 ^ 6) (by norm_num) (by norm_num)).trans (by norm_num)

end MathlibExtTest.MertensFiniteRange
