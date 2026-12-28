/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import MathlibExt.NumberTheory.CentralBinomProductEquationLeTen
public import MathlibExt.NumberTheory.CentralBinomProductEquationOne
public import MathlibExt.NumberTheory.CentralBinomProductEquationSmall
public import MathlibExt.NumberTheory.CentralBinomProductEquationSubOne
public import MathlibExt.NumberTheory.CentralBinomProductEquationSubTwo
public import MathlibExt.NumberTheory.CentralBinomProductInequality
public import MathlibExt.NumberTheory.CentralBinomProductEquationCentralBinomAddNeCentralBinomMulChooseSubThree
public import MathlibExt.NumberTheory.CentralBinomProductEquationCentralBinomAddNeOfLargeA
public import MathlibExt.NumberTheory.CentralBinomProductEquationCentralBinomAddNeOfTwoLeOfLarge
public import MathlibExt.NumberTheory.CentralBinomProductEquationCentralBinomAddEqCentralBinomMulChooseIff

/-!
# Solvability of `C(2k, k) = C(2a, a) C(x + 2b, b)`

Statements from Meaghan Allen, *Solvability of
$\binom{2k}{k} = \binom{2a}{a}\binom{x+2b}{b}$*, INTEGERS 26 (2026), Article A26
(arXiv 2406.10404). Throughout, `k = a + b` is substituted, `C(2k, k)` is
`Nat.centralBinom`, and the prime-factor lemmas quoted from Hanson, Shanta-Shorey and
Nair-Shorey are stated for `∏_{i<m} (n + i) = n (n+1) ⋯ (n+m-1)`.

Proved targets (`centralBinom_add_ne_of_large_a`) are re-exported via the module header
above.

Proved targets (`centralBinom_add_ne_of_two_le_of_large`) are re-exported via the module
header above.
-/

namespace MetaMathlibExt

@[expose] public section

open Finset

/-- **Hanson's theorem on a prime factor above $3m/2$ in consecutive integers.** Let $m$ and $n$
be natural numbers with $0 < m < n$. The product $n(n+1)\cdots(n+m-1)$ has a prime divisor $p$
with $p > 3m/2$ if and only if $(n, m)$ is none of the pairs $(3, 2)$, $(8, 2)$ and $(6, 5)$
(the products $3 \cdot 4$, $8 \cdot 9$ and $6 \cdot 7 \cdot 8 \cdot 9 \cdot 10$).

Source: Meaghan Allen, *Solvability of $\binom{2k}{k} = \binom{2a}{a}\binom{x+2b}{b}$*,
INTEGERS 26 (2026), Article A26, Lemma 5 (`integers-2026-A26-lem-5`), quoting Hanson. -/
public theorem_wanted exists_prime_dvd_prod_consecutive_gt_three_halves_iff (n m : ℕ)
    (hm : 0 < m) (hmn : m < n) :
    (∃ p, p.Prime ∧ p ∣ ∏ i ∈ range m, (n + i) ∧ 3 * m < 2 * p) ↔
      (n, m) ≠ (3, 2) ∧ (n, m) ≠ (8, 2) ∧ (n, m) ≠ (6, 5)

/-- **A prime factor above $4.42m$ in a product of consecutive integers.** Let $m$ and $n$ be
natural numbers with $m > 3$, $n > 4m$ and $n + m \ge 150$. Then the product
$n(n+1)\cdots(n+m-1)$ has a prime divisor $p$ with $p > 4.42\,m$.

Source: Meaghan Allen, *Solvability of $\binom{2k}{k} = \binom{2a}{a}\binom{x+2b}{b}$*,
INTEGERS 26 (2026), Article A26, Lemma 10 (`integers-2026-A26-lem-10`), quoting Nair and
Shorey. -/
public theorem_wanted exists_prime_dvd_prod_consecutive_gt_four_point_four_two (n m : ℕ)
    (hm : 3 < m) (hmn : 4 * m < n) (h150 : 150 ≤ n + m) :
    ∃ p, p.Prime ∧ p ∣ ∏ i ∈ range m, (n + i) ∧ 442 * m < 100 * p

end

end MetaMathlibExt
