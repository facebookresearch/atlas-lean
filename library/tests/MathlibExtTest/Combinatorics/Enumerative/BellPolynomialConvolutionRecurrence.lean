/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.BellPolynomialConvolutionRecurrence

namespace MetaMathlibExt

-- The coefficient formula over `ℚ`, the instance the Howard potential polynomials use.
example (c : ℕ → ℚ) (n k : ℕ) :
    PowerSeries.coeff n ((PowerSeries.mk fun m => if m = 0 then 0 else c m) ^ k) =
      (k.factorial : ℚ) *
        ∑ j ∈ (Fintype.piFinset fun _ : Fin (n + 1) => Finset.range (n + 1)).filter
          (fun j => (∑ i, j i = k) ∧ ∑ i, (i.val + 1) * j i = n),
          ∏ i, c (i.val + 1) ^ j i / ((j i).factorial : ℚ) :=
  coeff_pow_mk_eq_factorial_mul_sum_prod_pow_div_factorial c n k

-- For `C = X + X^2 + ⋯`, only the tuple `(1, 0)` contributes to `[X^1] C^1`, which is `1`.
example :
    PowerSeries.coeff 1 ((PowerSeries.mk fun m => if m = 0 then (0 : ℚ) else 1) ^ 1) = 1 := by
  rw [coeff_pow_mk_eq_factorial_mul_sum_prod_pow_div_factorial]
  have h : ((Fintype.piFinset fun _ : Fin (1 + 1) => Finset.range (1 + 1)).filter
      fun j => (∑ i, j i = 1) ∧ ∑ i, (i.val + 1) * j i = 1) = {![1, 0]} := by decide
  rw [h, Finset.sum_singleton]
  simp [Fin.prod_univ_two]

-- The two shared theorems give the coefficient as a normalized partial Bell polynomial.
example (c : ℕ → ℚ) (n k : ℕ) :
    PowerSeries.coeff n ((PowerSeries.mk fun m => if m = 0 then 0 else c m) ^ k) =
      (k.factorial : ℚ) / n.factorial *
        partialBellPolynomial n k (fun m => (m.factorial : ℚ) * c m) := by
  rw [coeff_pow_mk_eq_factorial_mul_sum_prod_pow_div_factorial,
    factorial_mul_sum_prod_pow_div_factorial_eq_partialBellPolynomial]

end MetaMathlibExt
