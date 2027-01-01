/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Polynomial.ChebyshevUReciprocalPair

/-!
# Tests for second-kind Chebyshev polynomials at the mean of a reciprocal pair

- The pair $2, 1/2$ is distinct with product $1$ and mean $5/4$; the formula gives
  $U_2(5/4) = (2^3 - (1/2)^3)/(2 - 1/2) = 21/4$.
- The same value from $U_2(x) = 4x^2 - 1$.
- The pair $i, -i$ has mean $0$, and the formula gives $U_2(0) = (i^3 - (-i)^3)/(2i) = -1$.
-/

open Polynomial Polynomial.Chebyshev

namespace MathlibExtTest.Algebra.Polynomial.ChebyshevUReciprocalPair

example : (U ℂ 2).eval (5 / 4) = 21 / 4 := by
  have h := U_eval_add_div_two_of_mul_eq_one (u := (2 : ℂ)) (v := 1 / 2) (by norm_num)
    (by norm_num) 2
  rw [show ((2 : ℂ) + 1 / 2) / 2 = 5 / 4 by norm_num] at h
  rw [show ((2 : ℕ) : ℤ) = 2 by norm_num] at h
  rw [h]
  norm_num

example : (U ℂ 2).eval (5 / 4) = 21 / 4 := by
  simp only [U_two, eval_sub, eval_mul, eval_ofNat, eval_pow, eval_X, eval_one]
  norm_num

example : (U ℂ 2).eval 0 = -1 := by
  have h := U_eval_add_div_two_of_mul_eq_one (u := Complex.I) (v := -Complex.I)
    (by norm_num [Complex.ext_iff]) (by simp) 2
  rw [show (Complex.I + -Complex.I) / 2 = 0 by ring] at h
  rw [show ((2 : ℕ) : ℤ) = 2 by norm_num] at h
  rw [h]
  have h2 : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  rw [show Complex.I - -Complex.I = 2 * Complex.I by ring, div_eq_iff h2]
  ring_nf
  rw [Complex.I_pow_three]
  ring

end MathlibExtTest.Algebra.Polynomial.ChebyshevUReciprocalPair
