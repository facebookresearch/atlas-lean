/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LucasProductQuotient

/-!
# $k$-divisible Lucas super Catalan numbers

For natural numbers $k$, $m$ and $n$ with $k \ge 1$, the $k$-divisible Lucas super Catalan
quotient at $(m,n)$ is a polynomial with non-negative integer coefficients.
-/

namespace MathlibExt.NumberTheory.SuperFibocatalanWanted

/-- **$k$-divisible Lucas factorial.** For natural numbers $k$ and $n$, the $k$-divisible Lucas
factorial $\{n : k\}!$ is the product $\{n : k\}! = \{k\}\{2k\} \cdots \{nk\}$ of the Lucas
polynomials $\{ki\}$ in $s$ and $t$ for $1 \le i \le n$; in particular $\{0 : k\}! = 1$,
the empty product. -/
@[expose] public noncomputable def lucasKDivFactorial (k n : ℕ) :
    MvPolynomial (Fin 2) ℤ :=
  ∏ i ∈ Finset.Icc 1 n, lucasPoly (k * i)

/-- **$k$-divisible Lucas super Catalan numbers have non-negative coefficients.** Let $\{j\}$ be
the Lucas polynomials in $s$ and $t$ ($\{0\} = 0$, $\{1\} = 1$, $\{j+2\} = s\{j+1\} + t\{j\}$)
and let $\{n : k\}! = \{k\}\{2k\} \cdots \{nk\}$ be the $k$-divisible Lucas factorial. For all
natural numbers $k$, $m$ and $n$ with $k \ge 1$ there is a polynomial $p \in \mathbb{Z}[s, t]$
with non-negative coefficients such that
$$p \, \{m : k\}! \, \{n : k\}! \, \{m+n : k\}! = \{2m : k\}! \, \{2n : k\}!;$$
that is, the $k$-divisible lucanomial analogue
$S\{m, n : k\} = \{2m : k\}! \, \{2n : k\}!/(\{m : k\}! \, \{n : k\}! \, \{m+n : k\}!)$ of the
super Catalan numbers is a polynomial in $s$ and $t$ with non-negative integer coefficients.

Source: Kendra Killpatrick, "Super FiboCatalan Numbers and
Their Lucas Analogues", Theorem 13. -/
public theorem exists_nonneg_poly_kDivLucasCatalan
    (k m n : ℕ) (hk : 1 ≤ k) :
    ∃ p : MvPolynomial (Fin 2) ℤ,
      (∀ σ : Fin 2 →₀ ℕ, 0 ≤ p.coeff σ) ∧
      p * (lucasKDivFactorial k m * lucasKDivFactorial k n *
          lucasKDivFactorial k (m + n)) =
        lucasKDivFactorial k (2 * m) * lucasKDivFactorial k (2 * n) :=
  exists_lucasFactorialQuotient_of_floor k m n (m + n) (2 * m) (2 * n) hk
    (superFibonacciCatalan_floor_le m n)

end MathlibExt.NumberTheory.SuperFibocatalanWanted
