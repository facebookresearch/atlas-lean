/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Series associated with Nörlund's digamma identity

Statements from Kunle Adegoke and Robert Frontczak, *Series Associated with a Forgotten Identity of
Nörlund*, INTEGERS 25 (2025), Article A18 (primary text: arXiv:2410.22343).
`tsum_odd_mul_catalan_mul_harmonic_div_four_pow_mul_binom` is proved in
`MathlibExt.Analysis.NorlundSeriesTsumOddMulCatalanMulHarmonicDivFourPowMulBinom`.

Harmonic numbers of complex argument enter through `H_α = ψ(α + 1) + γ` (the paper's relation
(4)), written with `Complex.digamma`. Where a statement uses only differences of harmonic
numbers, `γ` cancels; Lemma 1 and Theorems 4, 6 and 7 contain standalone `H_{k-1/2}`, `H_{n+z}`
or `H_z` terms, and there `γ` appears explicitly as `Real.eulerMascheroniConstant`. The
binomial coefficient `C(n + z, n)` of complex `z` is `∏_{j=1}^n (z + j)/j`.
Differences of second-order harmonic numbers of complex argument are written through
`H^{(2)}_α = Σ_{j≥1} (1/j² - 1/(j + α)²)` (the paper's relation `H^{(2)}_α = ζ(2) - ψ'(α + 1)`),
and the odd harmonic numbers `O^{(r)}_n = Σ_{j=1}^n 1/(2j - 1)^r` of natural index as finite sums.
-/
module

import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import MathlibExt.Analysis.CatalanDigammaSeries
public import MathlibExt.Analysis.CatalanDigammaNatSpecialization
public import MathlibExt.Analysis.CatalanSeriesSpecialValues
public import MathlibExt.Analysis.CentralBinomDigammaSeries
public import MathlibExt.Analysis.CentralBinomSeriesSpecialValues
public import MathlibExt.Analysis.HalfIntegerHarmonic
public import MathlibExt.Analysis.OddWeightedCatalanSeries
public import MathlibExt.Analysis.SpecialFunctions.Gamma.HalfIntegerShifts
public import MathlibExt.Analysis.NorlundSeriesTsumOddMulCatalanMulHarmonicSpecial
public import MathlibExt.Analysis.NorlundSeriesTsumCentralBinomDivChooseMulCentralBinomMulSq
public import MathlibExt.Analysis.NorlundSeriesTsumOddHarmonicDivAndCatalanMulHarmonicSpecial
public import MathlibExt.Analysis.NorlundSeriesTsumNatMulCatalanMulHarmonicSpecial
public import MathlibExt.Analysis.NorlundSeriesTsumOddMulCatalanMulHarmonicDivFourPowMulBinom
public import MathlibExt.Analysis.NorlundSeriesTsumNatMulCatalanMulHarmonicDivFourPowMulBinom
public import MathlibExt.Analysis.NorlundSeriesTsumCentralBinomMulOddHarmonicDivChooseMulCentralBinomMulSq
public import MathlibExt.Analysis.NorlundSeriesTsumTwoPowProdEqNegPiMulTan

namespace MetaMathlibExt

@[expose] public section

/-- **An odd harmonic series with binomial and central binomial denominators.** Let $\zeta$ be
the Riemann zeta function, let $O^{(r)}_k = \sum_{j=1}^{k} 1/(2j-1)^r$ be the $k$-th odd harmonic
number of order $r$, and write $O_k = O^{(1)}_k$. For every positive integer $m$,
$$\sum_{n=0}^{\infty} \frac{4^n O_{n+m}}{(n+1) \binom{n+m}{m} \binom{2(n+m)}{n+m}} =
\frac{m}{4 \binom{2(m-1)}{m-1}} \Bigl(7\zeta(3) - 8 O^{(3)}_{m-1} +
O_{m-1} \bigl(3\zeta(2) - 4 O^{(2)}_{m-1}\bigr)\Bigr).$$

Source: Kunle Adegoke and Robert Frontczak, *Series Associated with a Forgotten Identity of
Nörlund*, INTEGERS 25 (2025), Article A18, Theorem 11, identity (27)
(`integers-2025-A18-thm-11`). -/
public theorem_wanted tsum_four_pow_mul_odd_harmonic_div_succ_mul_choose_mul_centralBinom {m : ℕ}
    (hm : 0 < m) :
    ∑' n : ℕ, (4 : ℂ) ^ n * (∑ j ∈ Finset.range (n + m), 1 / (2 * (j : ℂ) + 1)) /
        (((n : ℂ) + 1) * ((n + m).choose m : ℂ) * ((n + m).centralBinom : ℂ)) =
      (m : ℂ) / 4 / ((m - 1).centralBinom : ℂ) *
        (7 * riemannZeta 3 - 8 * ∑ j ∈ Finset.range (m - 1), 1 / (2 * (j : ℂ) + 1) ^ 3 +
          (∑ j ∈ Finset.range (m - 1), 1 / (2 * (j : ℂ) + 1)) *
            (3 * riemannZeta 2 - 4 * ∑ j ∈ Finset.range (m - 1), 1 / (2 * (j : ℂ) + 1) ^ 2))

/-- **An odd harmonic Catalan series over central binomial coefficients.** Let $m$ be a positive
integer and $C_n$ the $n$th Catalan number, and write $H_n = \sum_{j=1}^{n} \frac{1}{j}$,
$H^{(2)}_n = \sum_{j=1}^{n} \frac{1}{j^2}$, $O_n = \sum_{j=1}^{n} \frac{1}{2j - 1}$ and
$O^{(2)}_n = \sum_{j=1}^{n} \frac{1}{(2j - 1)^2}$. Then
$$\sum_{n=0}^{\infty} \frac{C_n O_{n+m}}{\binom{n+m}{m} \binom{2(n+m)}{n+m}} =
\frac{m}{4 \binom{2(m-1)}{m-1}} \Bigl(H^{(2)}_{m-1} + \frac{\pi^2}{3} - 4 O^{(2)}_{m-1} +
2 O_{m-1} \bigl(H_{m-1} - 2 O_{m-1} + 2 \log 2\bigr)\Bigr).$$

Source: Kunle Adegoke and Robert Frontczak, *Series Associated with a Forgotten Identity of
Nörlund*, INTEGERS 25 (2025), Article A18, Theorem 13, identity (30)
(`integers-2025-A18-thm-13`). -/
public theorem_wanted tsum_catalan_mul_odd_harmonic_div_choose_mul_centralBinom {m : ℕ}
    (hm : 0 < m) :
    ∑' n : ℕ, (catalan n : ℝ) * (∑ j ∈ Finset.range (n + m), 1 / (2 * (j : ℝ) + 1)) /
        (((n + m).choose m : ℝ) * ((n + m).centralBinom : ℝ)) =
      (m : ℝ) / 4 / ((m - 1).centralBinom : ℝ) *
        (∑ j ∈ Finset.range (m - 1), 1 / ((j : ℝ) + 1) ^ 2 + 2 * (Real.pi ^ 2 / 6) -
          4 * ∑ j ∈ Finset.range (m - 1), 1 / (2 * (j : ℝ) + 1) ^ 2 +
          2 * (∑ j ∈ Finset.range (m - 1), 1 / (2 * (j : ℝ) + 1)) *
            ((harmonic (m - 1) : ℝ) - 2 * ∑ j ∈ Finset.range (m - 1), 1 / (2 * (j : ℝ) + 1) +
              2 * Real.log 2))

end

end MetaMathlibExt
