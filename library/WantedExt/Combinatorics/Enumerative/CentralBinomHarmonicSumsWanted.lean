/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.RingTheory.Binomial
public import MathlibExt.Combinatorics.Enumerative.BinomialHarmonicStirling
public import MathlibExt.Combinatorics.Enumerative.OddHarmonicBinomialConvolution
public import MathlibExt.Combinatorics.Enumerative.OddHarmonicRStirlingSum
public import MathlibExt.Combinatorics.Enumerative.CentralBinomHarmonicRecurrence
public import MathlibExt.Combinatorics.Enumerative.CentralBinomHarmonicSums
public import MathlibExt.Combinatorics.Enumerative.RStirlingSecond
public import MathlibExt.Combinatorics.Enumerative.StirlingSecondExpDeriv
public import MathlibExt.NumberTheory.Harmonic.OddHarmonic
public import MathlibExt.Combinatorics.Enumerative.CentralBinomEvenHarmonicRecurrence

/-!
# Sums of central binomial coefficients with harmonic and odd harmonic numbers

Statements from Kunle Adegoke and Robert Frontczak, *Three Classes of Combinatorial Sums
Involving Central Binomial Coefficients and Harmonic Numbers*, INTEGERS 26 (2026), Article A109
(arXiv 2505.09636).

Conventions shared by the declarations below.

* `S_r(n)`, `S_r^O(n)`, `S_r^H(n)`, `S_r^{2H}(n)` are `centralBinomPowSum a r n` with
  `a = 1`, `oddHarmonic`, `harmonic`, `fun k => harmonic (2k)` (equations (1), (8)-(10)).
* For non-integer `t`, the paper's harmonic numbers `H_t` only occur in differences
  `H_x - H_y` with `x - y ∈ ℤ`; these are written `ψ(x+1) - ψ(y+1)` with
  `ψ = Complex.digamma` (`H_x = ψ(x+1) + γ`). The parameter `t` is taken complex and
  non-integer, and `binom(t, k)` is `Ring.choose t k`.
* `{r \brace k}` is `Nat.stirlingSecond r k`; the `v`-Stirling number
  `{m+v \brace k+v}_v` is `rStirlingSecond (m + v) (k + v) v` (Broder's `{n \brace m}_r`,
  `MathlibExt.Combinatorics.Enumerative.RStirlingSecond`); for `k ≤ n` the paper's
  `{r+n-k \brace n}_{n-k}` is `rStirlingSecond (r + (n - k)) n (n - k)`. `O_n` is
  `oddHarmonic n` (`MathlibExt.NumberTheory.Harmonic.OddHarmonic`).
-/

namespace MetaMathlibExt

@[expose] public section

open Finset

/-- **Recurrence for central binomial sums with odd harmonic numbers.** For a natural number $n$,
let $O_m = \sum_{i=1}^{m} 1/(2i-1)$ be the odd harmonic numbers, $c_n = \binom{2n}{n}/4^n$, and
for natural $r$ let $S_r(n) = \sum_{k=0}^{n} \binom{2k}{k} 4^{-k} k^r$ and
$S_r^O(n) = \sum_{k=0}^{n} \binom{2k}{k} 4^{-k} k^r O_k$, with $0^0 = 1$. Then
$$S_0^O(n) = c_n \big((2n+1) O_n - 2n\big),$$
and for every $r \ge 1$
$$(2r+1) S_r^O(n) = n^r c_n \big((2n+1) O_n + 1\big) - S_r(n) +
2 \sum_{j=1}^{r-1} \binom{r}{j+1} (-1)^{j+1} S_{r-j}^O(n).$$

Source: Kunle Adegoke and Robert Frontczak, *Three Classes of Combinatorial Sums Involving
Central Binomial Coefficients and Harmonic Numbers*, INTEGERS 26 (2026), Article A109,
Theorem 1 (`integers-2026-A109-thm-1`). -/
public theorem_wanted centralBinomPowSum_oddHarmonic_recursion (n : ℕ) :
    centralBinomPowSum oddHarmonic 0 n =
        (n.centralBinom : ℚ) / 4 ^ n * ((2 * n + 1) * oddHarmonic n - 2 * n) ∧
      ∀ r : ℕ, 1 ≤ r →
        (2 * r + 1) * centralBinomPowSum oddHarmonic r n =
          (n : ℚ) ^ r * ((n.centralBinom : ℚ) / 4 ^ n) * ((2 * n + 1) * oddHarmonic n + 1) -
            centralBinomPowSum 1 r n +
            2 * ∑ j ∈ Icc 1 (r - 1),
              ((r.choose (j + 1) : ℕ) : ℚ) * (-1) ^ (j + 1) *
                centralBinomPowSum oddHarmonic (r - j) n


end

end MetaMathlibExt
