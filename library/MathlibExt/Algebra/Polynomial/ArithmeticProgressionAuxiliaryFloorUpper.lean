/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import MathlibExt.Algebra.Polynomial.ArithmeticProgressionIrreducibleArithProgPolyFloorLamPowEq

/-!
# Strict upper bounds for powers of the arithmetic-progression auxiliary root

For natural numbers `m ≥ 2`, `a`, `d > 0` with `(m + 1) * d < 2 * a`, let `lam > 0`
solve Kakuma's auxiliary equation (3). The bound `a * lam ^ p < a + p * d` for
`1 ≤ p ≤ m - 1` follows from a cubic comparison at `p = m - 1` and weighted AM–GM.

## References

* Hiroaki Kakuma, *Irreducibility of Polynomials with Coefficients in a Positive Arithmetic
  Progression*, INTEGERS 26 (2026), Article A92, pp. 7–8, Proposition 4; p. 5, Lemmas 2 and 3.
  https://math.colgate.edu/~integers/aa92/aa92.pdf
* The cubic factorization and monotonicity comparison, normalization by `a`, and weighted AM–GM
  interpolation are adapted from #8083 (https://github.com/facebookresearch/atlas-lean/pull/8083),
  specifically `upper_at_last` and the upper-bound argument in
  `arithProgPoly_floor_lam_pow_eq_of_eight` in
  `MathlibExt.Algebra.Polynomial.ArithmeticProgressionAuxiliaryFloor`. Here the monotonicity
  comparison uses the cubic divided by its positive argument.
-/

namespace MetaMathlibExt

/-- **Strict upper bound on floors at powers of the auxiliary root.** Let $m \ge 2$, let $a$, $d$
be natural numbers with $d > 0$ and $(m + 1)d < 2a$, and let $\lambda > 0$ be a real number with
$a \lambda^{m+2} + (a - d) \lambda^{m+1} - (a + (m + 1)d) \lambda - (a + md) = 0$. Then
$\lfloor a \lambda^p \rfloor < a + pd$ for every integer $p$ with $1 \le p \le m - 1$.

Source: Hiroaki Kakuma, *Irreducibility of Polynomials with Coefficients in a Positive
Arithmetic Progression*, INTEGERS 26 (2026), Article A92, Proposition 4
(`integers-2026-A92-prop-4`). -/
public theorem arithProgPoly_floor_lam_pow_lt {m a d : ℕ} (hm : 2 ≤ m) (hd : 0 < d)
    (had : (m + 1) * d < 2 * a) (lam : ℝ) (hlam : 0 < lam)
    (hG : (a : ℝ) * lam ^ (m + 2) + ((a : ℝ) - d) * lam ^ (m + 1) -
      ((a : ℝ) + (m + 1) * d) * lam - ((a : ℝ) + m * d) = 0) (p : ℕ) (hp1 : 1 ≤ p)
    (hpm : p ≤ m - 1) :
    ⌊(a : ℝ) * lam ^ p⌋ < (a : ℤ) + p * d := by
  have hda : d ≤ a := by
    have h := Nat.mul_le_mul_right d (show 2 ≤ m + 1 by omega)
    omega
  apply Int.floor_lt.mpr
  push_cast
  exact (arithProgPoly_lam_pow_bounds hm hd hda (.inl had.le) lam hlam hG p hp1 hpm).2

end MetaMathlibExt
