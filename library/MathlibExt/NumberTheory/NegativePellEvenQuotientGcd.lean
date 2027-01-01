/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.GeneralPellBisectors
import MathlibExt.NumberTheory.NegativePellDivisibility

/-!
# Coprimality of negative Pell terms at indices with even quotient

Let $d > 1$ be a natural number for which $x^2 - d y^2 = -1$ has an integer solution, and let
$(X, Y)$ be the solution in natural numbers with least positive $Y$. Write
$(X + Y\sqrt d)^j = f_j + g_j\sqrt d$. If $n > 0$, $n$ divides $m$, and $m / n$ is even,
then $f_m$ and $f_n$ are coprime. The doubling formula gives $f_n \mid g_{2n}$, and $2n \mid m$
gives $g_{2n} \mid g_m$. Thus a common divisor of $f_m$ and $f_n$ divides the norm at $m$, which
is $1$. Unlike the source, the result does not require $d$ to be square-free.

## References

- Takashi Hirotsu, *General Pell's Equations and Angle Bisectors between Planar Lines with
  Rational Slopes*, INTEGERS 24 (2024), Article A111, pp. 1–26, Theorem 11(b), pp. 19–20.
  The proof here uses Proposition 5, equation (24), Proposition 6, equation (28), and
  Theorem 11(d).
- Thomas Koshy, *Pell and Pell–Lucas Numbers with Applications*, Springer, New York, 2014,
  §2.4 and Theorem 8.4, cited by Hirotsu for the negative Pell sequences and their
  second-coordinate divisibility.
- R. D. Carmichael, *On the numerical factors of the arithmetic forms* $\alpha^n \pm \beta^n$,
  Annals of Mathematics (2) 15 (1913–1914), pp. 30–48, Theorem IV, cited by Hirotsu for
  the divisibility of the second coordinates.
-/

namespace MetaMathlibExt

/-- **Coprimality of negative Pell terms whose indices have an even ratio.** Let $d > 1$ be a
natural number such that $x^2 - dy^2 = -1$ has an integral solution, let $(X, Y)$ be the solution
of $x^2 - dy^2 = -1$ in natural numbers with the least positive $Y$, and for each $n$ let $f_n$
and $g_n$ be the integers with $(X + Y\sqrt d)^n = f_n + g_n \sqrt d$. If $m$ and $n > 0$ are
natural numbers such that $n$ divides $m$ and $m / n$ is even (Hirotsu assumes $0 < n \le m$; the
case $m = 0$ is derived here), then $\gcd(f_m, f_n) = 1$.

Source: Takashi Hirotsu, *General Pell's Equations and Angle Bisectors between Planar Lines with
Rational Slopes*, INTEGERS 24 (2024), Article A111, Theorem 11(b) (`integers-2024-A111-thm-11`). -/
public theorem negPellF_gcd_of_even_quotient (d : ℕ) (hd : 1 < d)
    (hneg : ∃ x y : ℤ, x ^ 2 - d * y ^ 2 = -1) (m n : ℕ) (hn : 0 < n)
    (hdvd : n ∣ m) (heven : Even (m / n)) :
    Int.gcd (negPellF d m) (negPellF d n) = 1 := by
  obtain ⟨k, hk⟩ := heven
  have hm : m = (n + n) * k := by
    calc
      m = n * (m / n) := (Nat.mul_div_cancel' hdvd).symm
      _ = (n + n) * k := by rw [hk, Nat.mul_add, Nat.add_mul]
  have hdiv : n + n ∣ m := ⟨k, hm⟩
  have hGn : negPellF d n ∣ negPellG d (n + n) := by
    rw [(negPell_add d n n).2]
    exact dvd_add (dvd_mul_right _ _) (dvd_mul_left _ _)
  have hGm : negPellG d (n + n) ∣ negPellG d m :=
    (negPellG_dvd_iff d hd hneg m (n + n) (Nat.add_pos_left hn n)).mpr hdiv
  have hg := (Int.gcd_dvd_right (negPellF d m) (negPellF d n)).trans (hGn.trans hGm)
  have hsign : (-1 : ℤ) ^ m = 1 := by
    rw [hm, ← two_mul, Nat.mul_assoc, pow_mul, neg_one_sq, one_pow]
  have hnorm := (negPell_norm_of_solvable d hneg m).trans hsign
  have hgcd : (Int.gcd (negPellF d m) (negPellF d n) : ℤ) ∣ 1 := by
    rw [← hnorm]
    exact dvd_sub (dvd_pow (Int.gcd_dvd_left _ _) two_ne_zero)
      ((dvd_pow hg two_ne_zero).mul_left (d : ℤ))
  exact Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp hgcd)

end MetaMathlibExt
