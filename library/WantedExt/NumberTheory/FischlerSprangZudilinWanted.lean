/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.NumberTheory.Chebyshev
public import MathlibExt.NumberTheory.LSeries.FischlerSprangZudilin

/-!
# Denominators of the Fischler–Sprang–Zudilin linear forms

Target statements for the denominators of the coefficients $\rho_i$ and $\rho_{0,j}$ of the
Fischler–Sprang–Zudilin linear forms in Hurwitz zeta values: with
$d_n = \operatorname{lcm}(1, \dots, n)$, the numbers $d_n^{s+1-i}\rho_i$ and
$d_{n+1}^{s+1}\rho_{0,j}$ are integers.

## References

* [S. Fischler, J. Sprang and W. Zudilin, *Many odd zeta values are irrational*
  (§2)][fischler2018oddzeta]
-/

@[expose] public section

namespace FischlerSprangZudilin

/-- **Denominators of the Fischler–Sprang–Zudilin coefficients $\rho_i$.** Let $s$, $D$ be
positive integers with $s \ge 3D$ and $s$ odd, let $n$ be a positive integer with $Dn$ even, and let
$d_n = \operatorname{lcm}(1, \dots, n)$. Then $d_n^{s+1-i}\rho_i$ is an integer for every odd $i$
with $3 \le i \le s$. Here, for real $t$,

$$R_n(t) = D^{3Dn}\, n!^{\,s+1-3D}\,
  \frac{\prod_{j=0}^{3Dn} (t - n + j/D)}{\prod_{k=0}^{n} (t + k)^{s+1}},$$

read as $0$ at its poles, $a_{i,k}$ ($1 \le i \le s$, $0 \le k \le n$) are the rational numbers
with $R_n(t) = \sum_{i=1}^{s} \sum_{k=0}^{n} a_{i,k} (t + k)^{-i}$ for every real
$t \notin \{0, -1, \dots, -n\}$, and $\rho_i = \sum_{k=0}^{n} a_{i,k}$.

Source: [Fischler, Sprang and Zudilin, *Many odd zeta values are irrational* (Lemma 2, (2.1),
p. 5)][fischler2018oddzeta]. -/
public theorem_wanted exists_int_lcmUpto_pow_mul_rho {s D n : ℕ} (hs : 0 < s) (hD : 0 < D)
    (hsD : 3 * D ≤ s) (hodd : Odd s) (hn : 0 < n) (hDn : Even (D * n)) {i : ℕ} (hi : 3 ≤ i)
    (his : i ≤ s) (hiodd : Odd i) :
    ∃ z : ℤ, (Nat.lcmUpto n : ℚ) ^ (s + 1 - i) * rho s D n i = z

/-- **Denominators of the Fischler–Sprang–Zudilin constant terms $\rho_{0,j}$.** Let $s$, $D$ be
positive integers with $s \ge 3D$ and $s$ odd, let $n$ be a positive integer with $Dn$ even, and let
$d_{n+1} = \operatorname{lcm}(1, \dots, n + 1)$. Then $d_{n+1}^{s+1}\rho_{0,j}$ is an integer for
every $j \in \{1, \dots, D\}$. Here, for real $t$,

$$R_n(t) = D^{3Dn}\, n!^{\,s+1-3D}\,
  \frac{\prod_{j'=0}^{3Dn} (t - n + j'/D)}{\prod_{k=0}^{n} (t + k)^{s+1}},$$

read as $0$ at its poles, $a_{i,k}$ ($1 \le i \le s$, $0 \le k \le n$) are the rational numbers
with $R_n(t) = \sum_{i=1}^{s} \sum_{k=0}^{n} a_{i,k} (t + k)^{-i}$ for every real
$t \notin \{0, -1, \dots, -n\}$, and
$\rho_{0,j} = -\sum_{k=0}^{n} \sum_{\ell=0}^{k} \sum_{i=1}^{s} a_{i,k} (\ell + j/D)^{-i}$.

Source: [Fischler, Sprang and Zudilin, *Many odd zeta values are irrational* (Lemma 2, (2.2),
p. 5)][fischler2018oddzeta]. -/
public theorem_wanted exists_int_lcmUpto_pow_mul_rhoZero {s D n : ℕ} (hs : 0 < s) (hD : 0 < D)
    (hsD : 3 * D ≤ s) (hodd : Odd s) (hn : 0 < n) (hDn : Even (D * n)) {j : ℕ} (hj : 1 ≤ j)
    (hjD : j ≤ D) :
    ∃ z : ℤ, (Nat.lcmUpto (n + 1) : ℚ) ^ (s + 1) * rhoZero s D n j = z

end FischlerSprangZudilin
