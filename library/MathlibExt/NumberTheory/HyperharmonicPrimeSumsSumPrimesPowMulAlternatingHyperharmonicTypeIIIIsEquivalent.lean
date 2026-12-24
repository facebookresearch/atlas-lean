/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Nth
public import MathlibExt.NumberTheory.AlternatingHyperharmonic
import Mathlib.Data.Nat.Factorization.PrimePow
import MathlibExt.NumberTheory.AlternatingHyperharmonicTypeIIISquarefree

/-!
# Prime-weighted power sums of type III alternating hyperharmonic numbers

This module proves the eight prime-weighted power sum asymptotics by specializing the
squarefree power sum theorem to numbers with exactly one prime factor.

Source: Rusen Li, *Sums over Primes II*, Journal of Integer Sequences 27 (2024),
Article 24.4.1, Theorem 17 (`jis-2024-24.4.1-thm-17`).
-/

namespace MetaMathlibExt

open Asymptotics Filter Finset

@[expose] public section


/-- **Prime-weighted power sums of type III alternating hyperharmonic numbers.**
Let $\alpha, m \ge 0$, $p, y \ge 1$, and $q \ge 2$ be integers (Li assumes $\alpha, m \ge 1$;
extending to $\alpha, m \in \mathbb{N}$ is derived here). Let $p_\ell$ be the $\ell$-th prime
($p_1 = 2$), let $H_n^{(s,r,3)}$ be the signed iterated partial sum of order $r$, with alternating
signs, of the alternating generalized harmonic numbers
$\bar H_n^{(s)} = \sum_{j=1}^{n} (-1)^{j-1} j^{-s}$, let $\zeta(q) = \sum_{n \ge 1} n^{-q}$, and
let $\bar\zeta$ be the alternating zeta function ($\bar\zeta(1) = \log 2$). For a real sequence
$f$ write
$$S_x(f) = \sum_{\ell=1}^{x} p_\ell^\alpha f(\ell)^m, \qquad
T_x(f) = \sum_{\substack{1 \le \ell \le x \\ p_\ell \le x}} p_\ell^\alpha f(\ell)^m,$$
put $E = my + 1$, $F = m(y-1) + 1$, $A = \alpha + E$ and $B = \alpha + F$, and let
$f_1(\ell) = H_\ell^{(p,2y+1,3)}$, $f_2(\ell) = H_\ell^{(1,2y,3)}$,
$f_3(\ell) = H_{2\ell-1}^{(q,2y,3)}$ and $f_4(\ell) = H_{2\ell}^{(q,2y,3)}$. Then, as the natural
number $x$ tends to infinity,
$$S_x(f_1) \sim \frac{\bar\zeta(p)^m x^A (\log x)^\alpha}{(2^y y!)^m A}, \qquad
T_x(f_1) \sim \frac{\bar\zeta(p)^m x^A}{(2^y y!)^m A (\log x)^E},$$
$$S_x(f_2) \sim \frac{x^B (\log x)^{\alpha+m}}{(2^y (y-1)!)^m B}, \qquad
T_x(f_2) \sim \frac{x^B}{(2^y (y-1)!)^m B (\log x)^{m(y-2)+1}},$$
$$S_x(f_3) \sim \frac{(\zeta(q) + \bar\zeta(q))^m x^B (\log x)^\alpha}{(2 (y-1)!)^m B}, \qquad
T_x(f_3) \sim \frac{(\zeta(q) + \bar\zeta(q))^m x^B}{(2 (y-1)!)^m B (\log x)^F},$$
$$S_x(f_4) \sim \frac{(\zeta(q) - \bar\zeta(q))^m x^B (\log x)^\alpha}{(2 (y-1)!)^m B}, \qquad
T_x(f_4) \sim \frac{(\zeta(q) - \bar\zeta(q))^m x^B}{(2 (y-1)!)^m B (\log x)^F}.$$

The exponent $m(y-2)+1$ of $\log x$ may be negative; the power is then an integer power.

Source: Rusen Li, *Sums over Primes II*, Journal of Integer Sequences 27 (2024),
Article 24.4.1, Theorem 17 (`jis-2024-24.4.1-thm-17`). -/
public theorem sum_primes_pow_mul_alternatingHyperharmonic_typeIII_isEquivalent
    {α m p q y : ℕ}
    (hp : 1 ≤ p) (hy : 1 ≤ y) (hq : 2 ≤ q) :
    let pr : ℕ → ℕ := fun l => Nat.nth Nat.Prime (l - 1)
    let ζq : ℝ := ∑' i : ℕ, 1 / (i : ℝ) ^ q
    let HIII := fun (s : ℝ) (r n : ℕ) =>
      signedIteratedPartialSum true (alternatingGeneralizedHarmonic s) r n
    ((fun x : ℕ => ∑ l ∈ Icc 1 x,
        (pr l : ℝ) ^ α * (HIII p (2 * y + 1) l) ^ m) ~[atTop]
      fun x : ℕ => alternatingZeta p ^ m * (x : ℝ) ^ (α + m * y + 1) * Real.log x ^ (α) /
        (((2 ^ y * y.factorial : ℕ) : ℝ) ^ m * ((α + m * y + 1 : ℕ) : ℝ))) ∧
    ((fun x : ℕ => ∑ l ∈ (Icc 1 x).filter (fun l => pr l ≤ x),
        (pr l : ℝ) ^ α * (HIII p (2 * y + 1) l) ^ m) ~[atTop]
      fun x : ℕ => alternatingZeta p ^ m * (x : ℝ) ^ (α + m * y + 1) /
        (((2 ^ y * y.factorial : ℕ) : ℝ) ^ m * ((α + m * y + 1 : ℕ) : ℝ) *
          Real.log x ^ (m * y + 1))) ∧
    ((fun x : ℕ => ∑ l ∈ Icc 1 x,
        (pr l : ℝ) ^ α * (HIII 1 (2 * y) l) ^ m) ~[atTop]
      fun x : ℕ => (x : ℝ) ^ (α + m * (y - 1) + 1) * Real.log x ^ (α + m) /
        (((2 ^ y * (y - 1).factorial : ℕ) : ℝ) ^ m * ((α + m * (y - 1) + 1 : ℕ) : ℝ))) ∧
    ((fun x : ℕ => ∑ l ∈ (Icc 1 x).filter (fun l => pr l ≤ x),
        (pr l : ℝ) ^ α * (HIII 1 (2 * y) l) ^ m) ~[atTop]
      fun x : ℕ => (x : ℝ) ^ (α + m * (y - 1) + 1) /
        (((2 ^ y * (y - 1).factorial : ℕ) : ℝ) ^ m *
          ((α + m * (y - 1) + 1 : ℕ) : ℝ) * Real.log x ^ ((m : ℤ) * ((y : ℤ) - 2) + 1))) ∧
    ((fun x : ℕ => ∑ l ∈ Icc 1 x,
        (pr l : ℝ) ^ α * (HIII q (2 * y) (2 * l - 1)) ^ m) ~[atTop]
      fun x : ℕ => (ζq + alternatingZeta q) ^ m * (x : ℝ) ^ (α + m * (y - 1) + 1) *
        Real.log x ^ (α) /
        (((2 * (y - 1).factorial : ℕ) : ℝ) ^ m * ((α + m * (y - 1) + 1 : ℕ) : ℝ))) ∧
    ((fun x : ℕ => ∑ l ∈ (Icc 1 x).filter (fun l => pr l ≤ x),
        (pr l : ℝ) ^ α * (HIII q (2 * y) (2 * l - 1)) ^ m) ~[atTop]
      fun x : ℕ => (ζq + alternatingZeta q) ^ m * (x : ℝ) ^ (α + m * (y - 1) + 1) /
        (((2 * (y - 1).factorial : ℕ) : ℝ) ^ m * ((α + m * (y - 1) + 1 : ℕ) : ℝ) *
          Real.log x ^ (m * (y - 1) + 1))) ∧
    ((fun x : ℕ => ∑ l ∈ Icc 1 x,
        (pr l : ℝ) ^ α * (HIII q (2 * y) (2 * l)) ^ m) ~[atTop]
      fun x : ℕ => (ζq - alternatingZeta q) ^ m * (x : ℝ) ^ (α + m * (y - 1) + 1) *
        Real.log x ^ (α) /
        (((2 * (y - 1).factorial : ℕ) : ℝ) ^ m * ((α + m * (y - 1) + 1 : ℕ) : ℝ))) ∧
    ((fun x : ℕ => ∑ l ∈ (Icc 1 x).filter (fun l => pr l ≤ x),
        (pr l : ℝ) ^ α * (HIII q (2 * y) (2 * l)) ^ m) ~[atTop]
      fun x : ℕ => (ζq - alternatingZeta q) ^ m * (x : ℝ) ^ (α + m * (y - 1) + 1) /
        (((2 * (y - 1).factorial : ℕ) : ℝ) ^ m * ((α + m * (y - 1) + 1 : ℕ) : ℝ) *
          Real.log x ^ (m * (y - 1) + 1)))
    := by
  have hpr : (fun t : ℕ => Squarefree t ∧ t.primeFactors.card = 1) = Nat.Prime := by
    funext t
    apply propext
    rw [← isPrimePow_iff_card_primeFactors_eq_one, Nat.squarefree_and_prime_pow_iff_prime]
  simpa only [hpr, Nat.sub_self, Nat.factorial_zero, Nat.cast_one, one_pow, mul_zero,
    pow_zero, one_mul, mul_one] using
    (sum_squarefreeKPrime_pow_mul_alternatingHyperharmonic_typeIII_isEquivalent
      (k := 1) le_rfl hp hy hq)


end

end MetaMathlibExt
