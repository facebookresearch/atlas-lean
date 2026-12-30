/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import MathlibExt.NumberTheory.HeightOneMultipleZetaHyperharmonicSeries
public import MathlibExt.NumberTheory.HeightOneMultipleZetaMulNat
public import MathlibExt.NumberTheory.HeightOneMultipleZetaMulNegNat
public import MathlibExt.NumberTheory.HeightOneMultipleZetaSeries
public import MathlibExt.NumberTheory.Bernoulli.EulerValueSumModPrime
public import MathlibExt.NumberTheory.Bernoulli.PolyBernoulliPoly
public import MathlibExt.NumberTheory.Bernoulli.StirlingHarmonic
public import MathlibExt.NumberTheory.Bernoulli.SumModPrime
public import MathlibExt.NumberTheory.Bernoulli.SumPolyBernoulli
public import MathlibExt.NumberTheory.Bernoulli.TruncatedSumModPrime
public import MathlibExt.NumberTheory.Bernoulli.WeightedSum
public import MathlibExt.NumberTheory.EulerPolynomialFormulasComplete
public import MathlibExt.NumberTheory.GobelSequenceComplete
public import Mathlib.NumberTheory.Harmonic.Defs
public import MathlibExt.NumberTheory.BernoulliStirlingHarmonicPrimeMulSumBernoulliDivModPrime
public import MathlibExt.NumberTheory.BernoulliStirlingHarmonicSumBernoulliHarmonicPowerIdentity
public import WantedExt.NumberTheory.HyperharmonicEulerSumsWanted

/-! # Series of height one multiple zeta functions

Statement-only requests from Paul Thomas Young, *Series of Height One Multiple Zeta
Functions*, INTEGERS 24 (2024), Article A43. The height one multiple zeta function
`ζ(s, {1}^j) = ∑_{n₁ > n₂ > ⋯ > n_{j+1} ≥ 1} n₁^{-s} (n₂ ⋯ n_{j+1})^{-1}` is
`heightOneMultipleZeta s j`: the largest index is `n + 1`, and the remaining `j` indices form a
`j`-element subset `T` of `{1, …, n}`, contributing `∏_{m ∈ T} 1/m`. The multiple Hurwitz zeta
function `ζ_r(s) = ζ_r(s, 1)` of (2.2) is `multipleHurwitzZeta r s`, with
`binom(m + r - 1, m) = r (r + 1) ⋯ (r + m - 1) / m!` written through `ascPochhammer`.
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Expansion of the multiple Hurwitz zeta function in height one multiple zeta values.** Let
$r$ and $s$ be complex numbers with $\operatorname{Re} s > 1$, $|r - 1| < |s - 1|$ and
$\operatorname{Re} r < \operatorname{Re} s$. Write $\zeta(s, \{1\}^j)$ for the height one multiple
zeta function and $\zeta_r(s)$ for the multiple Hurwitz zeta function of order $r$. Then the series
$\sum_{j \ge 0} \zeta(s, \{1\}^j) \, (r - 1)^j$ is summable with sum $\zeta_r(s)$.

Source: Paul Thomas Young, *Series of Height One Multiple Zeta Functions*, INTEGERS 24
(2024), Article A43, Theorem 1 (`integers-2024-A43-thm-1`). -/
public theorem_wanted hasSum_heightOneMultipleZeta_mul_pow {s r : ℂ} (hs : 1 < s.re)
    (hr : ‖r - 1‖ < ‖s - 1‖) (hrs : r.re < s.re) :
    HasSum (fun j : ℕ => heightOneMultipleZeta s j * (r - 1) ^ j) (multipleHurwitzZeta r s)

end

end MetaMathlibExt
