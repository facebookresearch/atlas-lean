/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Statistics of genus-filtered topological RNA structures

Li and Reidys (2016) count `r`-canonical topological RNA structures of genus `g` with minimum
arc-length `λ` by their bivariate generating function `𝐃_g(x, y) = ∑ d_g(n, l) xⁿ yˡ`
(`Domains.Biology.ComputationalBiology.TopologicalRNAStructures.genFun`). This file states:

* for `g ≥ 1`, the Huang–Reidys form of the shape series `𝐒_g` (Theorem 4);
* for `g, λ, r ≥ 1` with `λ ≤ r + 1`: the central
  limit theorem with speed `O(n^{-1/2})` for the number of arcs of a uniformly random genus-`g`
  structure (Theorem 9).

Encodings: power-series identities hold in `ℚ⟦x, y⟧` with `x = X 0` and `y = X 1`, with the
power-series inverse for division and `PowerSeries.subst` for substitution.
The speed of convergence in the central
limit theorem is a bound `K / √n` on `|P(Y*_{g,n} < t) - Φ(t)|` that holds for all real `t` and
all large `n`, where `Φ` is the distribution function of the standard Gaussian law.

The genus-`0` functional equation `(x²y)^r 𝐃_0² - 𝐁 𝐃_0 + 𝐀 = 0` for `λ ≥ 1` and `r ≥ 1`
(Theorem 5, equation (3)) is proved in
`Domains.Biology.ComputationalBiology.TopologicalRNAStructuresGenusZero`. The shape decomposition is
proved in `Domains.Biology.ComputationalBiology.TopologicalRNAStructuresShapeDecomposition`.
The singular expansion of `𝐃_g` and the asymptotics of its coefficients (Theorem 8) are proved in
`Domains.Biology.ComputationalBiology.TopologicalRNAStructuresSingularExpansion`.
The Harer–Zagier form of
`𝐂_g` and the integrality of the coefficients `κ_g(n)` (Theorems 2 and 3) are stated in
`WantedExt.Combinatorics.Enumerative.TopologicalChordDiagramsWanted`.

Sources: T. J. X. Li and C. M. Reidys, *Statistics of topological RNA structures*,
arXiv:1606.06956 (2016), Sections 2–4 and 9, Theorems 4, 5 and 7–9, Corollary 2, equations
(3), (7) and (9)–(13); C. Barrett, T. J. X. Li and C. M. Reidys, *RNA secondary structures
having a compatible sequence of certain nucleotide ratios*, J. Comput. Biol. (2016); F. Huang
and C. M. Reidys, *Shapes of topological RNA structures*, Math. Biosci. 270 (2015).
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.ComputationalBiology.TopologicalRNAStructures
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real

@[expose] public section

namespace WantedExt.Biology.ComputationalBiology.TopologicalRNAStructuresWanted

open Domains.Biology.ComputationalBiology.TopologicalRNAStructures MetaMathlibExt.HarerZagier
  Filter Topology

/-- **Shapes are counted by the Huang–Reidys polynomial** (Li–Reidys 2016, Theorem 4): for
`g ≥ 1`, the
generating function of shapes of genus `g` is
`𝐒_g(x) = ∑_{n=2g}^{3g-1} κ_g(n) xⁿ (1 + x)^{n+1}`, that is
`shapeSeries g = shapeFormula g`.

Source: T. J. X. Li and C. M. Reidys, *Statistics of topological RNA structures*,
arXiv:1606.06956 (2016), Theorem 4, attributed there to F. Huang and C. M. Reidys, *Shapes of
topological RNA structures*, Math. Biosci. 270 (2015). -/
public theorem_wanted shapeSeries_eq_shapeFormula {g : ℕ} (hg : 1 ≤ g) :
    shapeSeries g = (shapeFormula g : PowerSeries ℚ)

/-- **Central limit theorem for the number of arcs** (Li–Reidys 2016, Theorem 9, equations (12)
and (13)): let `g ≥ 1`, `λ ≥ 1`, `r ≥ 1` and `λ ≤ r + 1`, and let `𝕐_{g,n}` be the number of
arcs of a uniformly random genus-`g` structure on `n` nucleotides. With `θ(s) = ρ(eˢ)`,
`μ = -θ'(0) / θ(0)` and `σ² = (θ'(0) / θ(0))² - θ''(0) / θ(0)`, the normalized variable
`(𝕐_{g,n} - μ n) / √(n σ²)` converges in distribution to the standard Gaussian law with speed
`O(n^{-1/2})`: there is `K` such that, for all large `n` and all real `t`,
`|P((𝕐_{g,n} - μ n) / √(n σ²) < t) - Φ(t)| ≤ K / √n`, where `Φ` is the distribution function of
`gaussianReal 0 1`.

Source: T. J. X. Li and C. M. Reidys, *Statistics of topological RNA structures*,
arXiv:1606.06956 (2016), Section 4, Theorem 9, equations (12) and (13). -/
public theorem_wanted normalizedArcCDF_clt {g lam r : ℕ} (hg : 1 ≤ g) (hlam : 1 ≤ lam)
    (hr : 1 ≤ r) (hlr : lam ≤ r + 1) :
    ∃ K : ℝ, ∀ᶠ n in atTop, ∀ t : ℝ,
      |normalizedArcCDF g lam r n (arcMean lam r) (arcVariance lam r) t -
          ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) t| ≤ K / Real.sqrt n

end WantedExt.Biology.ComputationalBiology.TopologicalRNAStructuresWanted
