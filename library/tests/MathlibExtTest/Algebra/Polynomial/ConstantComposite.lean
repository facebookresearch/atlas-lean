/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Polynomial.ConstantComposite

/-!
# Tests for constant composites

A nonzero constant composed with `X ^ 2 + 1` gives a constant outer polynomial, and the
nonconstancy of the inner polynomial cannot be dropped: `X` composed with the constant `1` is the
nonzero constant `1`, but `X` is not constant.
-/

open Polynomial

namespace ConstantCompositeTest

-- With inner polynomial `X ^ 2 + 1`, the outer polynomial `C 3` is recovered as a nonzero
-- constant.
example : ∃ d : ℚ, d ≠ 0 ∧ (C 3 : ℚ[X]) = C d :=
  exists_ne_zero_eq_C_of_comp_eq_C (h := X ^ 2 + C 1) (by rw [natDegree_X_pow_add_C]; norm_num)
    (c := 3) (by norm_num) C_comp

-- For a constant inner polynomial the conclusion fails: `X.comp (C 1) = C 1`, yet `X` is not a
-- constant.
example : (X : ℚ[X]).comp (C 1) = C 1 ∧ ¬ ∃ d : ℚ, (X : ℚ[X]) = C d :=
  ⟨X_comp, fun ⟨d, hd⟩ => by
    have := congrArg natDegree hd
    rw [natDegree_X, natDegree_C] at this
    exact one_ne_zero this⟩

end ConstantCompositeTest
