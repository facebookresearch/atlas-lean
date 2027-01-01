/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Polynomial.ProportionalSubstitutedNumerators

/-!
# Tests for proportional substituted numerators

The polynomial `X ^ 2` is both `X` composed with `X ^ 2` and `X ^ 2` composed with `X`; as
fractions over the denominator `1` these agree, and the numerators are proportional.
-/

open Polynomial

namespace ProportionalSubstitutedNumeratorsTest

-- `X ∘ X ^ 2` and `X ^ 2 ∘ X`, each over the denominator `1`, give the same rational function, so
-- the numerators are proportional.
example : ∃ c : ℚ, c ≠ 0 ∧ (X : ℚ[X]).comp (X ^ 2) = C c * (X ^ 2 : ℚ[X]).comp X :=
  exists_comp_eq_C_mul_comp_of_div_eq_div (b₁ := 1) (b₂ := 1)
    (by rw [natDegree_X_pow]; norm_num) (by rw [natDegree_X]; norm_num)
    isCoprime_one_right isCoprime_one_right one_ne_zero one_ne_zero
    (by simp only [X_comp, comp_X, one_comp])

end ProportionalSubstitutedNumeratorsTest
