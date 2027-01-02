/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Complex.UniqueRootMonicPolynomial

/-!
# Tests for recovering a unique complex root

These named tests can be replayed by the kernel independently of the original elaboration.
-/

public section

open Complex Polynomial

namespace MathlibExtTest.UniqueRootMonicPolynomial

/-- **Recovering the unique root of a monic complex polynomial.** For the cubic with triple root
$2+3i$, the quadratic coefficient is $-3(2+3i)$. -/
theorem cubic_quadratic_coeff : ((X - C (2 + 3 * I)) ^ 3).coeff 2 = -3 * (2 + 3 * I) := by
  let a : ℂ := 2 + 3 * I
  have hroot (z : ℂ) (hz : ((X - C a) ^ 3).IsRoot z) : z = a := by
    simpa [IsRoot.def, sub_eq_zero] using hz
  exact (((monic_X_sub_C a).pow 3).eq_pow_and_coeff_of_unique_root (k := 3)
    (by decide) (by simp [natDegree_pow]) hroot).2

/-- **Recovering the unique root of a monic complex polynomial.** In degree one, the coefficient
immediately below the leading term of $w-5$ is its constant coefficient, $-5$. -/
theorem linear_constant_coeff : (X - C (5 : ℂ)).coeff 0 = -5 := by
  have hroot (z : ℂ) (hz : (X - C (5 : ℂ)).IsRoot z) : z = 5 := by
    simpa [IsRoot.def, sub_eq_zero] using hz
  simpa only [Nat.cast_one, neg_mul, one_mul] using
    ((monic_X_sub_C (5 : ℂ)).eq_pow_and_coeff_of_unique_root
      (by decide) (natDegree_X_sub_C 5) hroot).2

/-- **Recovering the unique root of a monic complex polynomial.** At the double root zero,
the factorization of $w\cdot w$ is $(w-0)^2$. -/
theorem square_factorization : (X * X : ℂ[X]) = (X - C 0) ^ 2 := by
  refine ((monic_X.mul monic_X).eq_pow_and_coeff_of_unique_root (k := 2) (by decide)
    (by simp [natDegree_mul]) ?_).1
  intro z hz
  simpa [IsRoot.def] using hz

end MathlibExtTest.UniqueRootMonicPolynomial
