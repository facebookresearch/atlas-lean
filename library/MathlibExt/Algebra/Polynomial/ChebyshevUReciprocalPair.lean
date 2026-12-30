/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Algebra.Field.GeomSum
import MathlibExt.Analysis.Complex.HadamardProduct.WeightTrace

/-!
# Second-kind Chebyshev polynomials at the mean of a reciprocal pair

* `Polynomial.Chebyshev.U_eval_add_div_two_of_mul_eq_one`: for distinct complex numbers $u, v$
  with $uv = 1$ and every $n \ge 0$, $U_n((u + v)/2) = (u^{n+1} - v^{n+1})/(u - v)$.
-/

public section

namespace Polynomial.Chebyshev

/-- **Second-kind Chebyshev polynomials at the mean of a reciprocal pair.** Let $u, v$ be distinct
complex numbers with $uv = 1$, and let $U_n$ be the Chebyshev polynomial of the second kind, with
$U_0(x) = 1$, $U_1(x) = 2x$ and $U_{k+2}(x) = 2xU_{k+1}(x) - U_k(x)$. Then for every integer
$n \ge 0$,

$$U_n\left(\frac{u + v}{2}\right) = \frac{u^{n+1} - v^{n+1}}{u - v}.$$

It follows from `MathlibExt.Analysis.Complex.HadamardProduct.chebyshev_sum`.

Source: as stated on the repository page `chebyshev-u-reciprocal-pair.md` under
`graph/roadmap/Algebra/orthogonal-polynomials/chebyshev-polynomials-of-the-second-kind`, which
credits [Kunle Adegoke, Robert Frontczak and Taras Goy, *Binomial Fibonacci Sums from Chebyshev
Polynomials* (p. 2, definition of $U_n$ and equation (5))][adegoke2023binomial]
(not read; unverified). -/
theorem U_eval_add_div_two_of_mul_eq_one {u v : ℂ} (huv : u ≠ v) (h : u * v = 1) (n : ℕ) :
    (U ℂ n).eval ((u + v) / 2) = (u ^ (n + 1) - v ^ (n + 1)) / (u - v) := by
  rw [← S_comp_two_mul_X, eval_comp, eval_mul, eval_ofNat, eval_X, mul_div_cancel₀ _ two_ne_zero,
    MathlibExt.Analysis.Complex.HadamardProduct.chebyshev_sum u v h n, ← neg_div_neg_eq, neg_sub,
    neg_sub, ← geom₂_sum huv.symm (n + 1), Nat.add_sub_cancel]

end Polynomial.Chebyshev
