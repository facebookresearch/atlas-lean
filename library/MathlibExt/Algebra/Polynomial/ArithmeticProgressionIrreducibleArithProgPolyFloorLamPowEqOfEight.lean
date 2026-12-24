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
# Exact floors at the powers of the arithmetic-progression auxiliary root

For $m \ge 2$, positive integers $a$, $d$ with $m^2 d^2 < 8a$, and $\lambda > 0$ solving
$a \lambda^{m+2} + (a - d) \lambda^{m+1} - (a + (m + 1)d) \lambda - (a + md) = 0$,
`arithProgPoly_floor_lam_pow_eq_of_eight` gives $\lfloor a \lambda^p \rfloor = a + pd - 1$ for
every integer $p$ with $1 \le p \le m - 1$.
-/

namespace MetaMathlibExt

/-- **Exact floors at powers of the auxiliary root (all exponents).** Let $m \ge 2$, let $a$, $d$
be positive integers with $m^2 d^2 < 8a$, and let $\lambda > 0$ be a real number with
$a \lambda^{m+2} + (a - d) \lambda^{m+1} - (a + (m + 1)d) \lambda - (a + md) = 0$. Then
$\lfloor a \lambda^p \rfloor = a + pd - 1$ for every integer $p$ with $1 \le p \le m - 1$.

Source: Hiroaki Kakuma, *Irreducibility of Polynomials with Coefficients in a Positive
Arithmetic Progression*, INTEGERS 26 (2026), Article A92, Proposition 5, second statement
(`integers-2026-A92-prop-5`). -/
public theorem arithProgPoly_floor_lam_pow_eq_of_eight {m a d : ℕ} (hm : 2 ≤ m)
    (ha : 0 < a) (hd : 0 < d) (had : m ^ 2 * d ^ 2 < 8 * a) (lam : ℝ) (hlam : 0 < lam)
    (hG : (a : ℝ) * lam ^ (m + 2) + ((a : ℝ) - d) * lam ^ (m + 1) -
      ((a : ℝ) + (m + 1) * d) * lam - ((a : ℝ) + m * d) = 0) (p : ℕ) (hp1 : 1 ≤ p)
    (hpm : p ≤ m - 1) :
    ⌊(a : ℝ) * lam ^ p⌋ = (a : ℤ) + p * d - 1 := by
  -- `4 p (m - p) ≤ m ^ 2`, so `p (m - p) d ^ 2 < 2 a`: the single-exponent bound applies.
  refine arithProgPoly_floor_lam_pow_eq hm ha hd p hp1 hpm ?_ lam hlam hG
  obtain ⟨q, rfl⟩ : ∃ q, m = p + q := ⟨m - p, by omega⟩
  rw [Nat.add_sub_cancel_left]
  have h4 : 4 * (p * q) ≤ (p + q) ^ 2 := by
    rcases le_total p q with h | h
    · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
      nlinarith [Nat.zero_le (r * r)]
    · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
      nlinarith [Nat.zero_le (r * r)]
  nlinarith [Nat.mul_le_mul_right (d ^ 2) h4]

end MetaMathlibExt
