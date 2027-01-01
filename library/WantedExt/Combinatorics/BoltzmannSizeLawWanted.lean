/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Analytic.OfScalars
public import MathlibExt.Analysis.Complex.Wiman.CoefficientExponentialFamily
public import MathlibExt.Probability.ProbabilityGeneratingFunction

/-!
# The Boltzmann size law of a generating series
-/

@[expose] public section

namespace MathlibExt.Combinatorics

open MeasureTheory

/-- **Interior-radius masses and PGF of the coefficient tilt.** Let $(g_k)_{k\ge 0}$ be
nonnegative real coefficients, not all zero, and let $G(z)=\sum_{k\ge 0}g_k z^k$ have radius of
convergence $\rho$. Fix $0<r<\rho$; the radius can be infinite. The Wiman coefficient tilt of
$G$ at $\log r$ is a probability measure on $\mathbb N$, with mass $g_k r^k/G(r)$ at $k$.
The probability generating function of the identity random variable under this measure is
$G(rs)/G(r)$ for real $s$ with $|rs|<\rho$. On this interval the series converges absolutely, and
its values at real arguments are real; the statement takes their real parts.

Source: Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed.,
Cambridge University Press, 2009, §VIII.5.1, p. 566, the size law before Proposition VIII.5;
§IV.7.1, Note IV.46, Eq. (55), p. 280, for the PGF in the case of a nonconstant series with
zero constant term. The source does not prove the PGF identity for the broader coefficient class
used here, including nonzero constant series, or state the law in terms of the Wiman tilt.
<https://ac.cs.princeton.edu/home/AC.pdf> -/
public theorem_wanted boltzmann_size_law (g : ℕ → ℝ) (hg : ∀ k, 0 ≤ g k)
    (hne : ∃ k, g k ≠ 0) (r : ℝ) (hr : 0 < r)
    (hrρ : ENNReal.ofReal r < (FormalMultilinearSeries.ofScalars ℂ (fun k => (g k : ℂ))).radius) :
    let p := FormalMultilinearSeries.ofScalars ℂ (fun k => (g k : ℂ))
    let G := p.sum
    let ν := Complex.wimanTiltedMeasure G (Real.log r)
    IsProbabilityMeasure ν ∧
      (∀ k : ℕ, ν {k} = ENNReal.ofReal (g k * r ^ k / (G (r : ℂ)).re)) ∧
      (∀ s : ℝ, ENNReal.ofReal |r * s| < p.radius →
        MathlibExt.Probability.pgf id ν s = (G (↑(r * s) : ℂ)).re / (G (r : ℂ)).re)

end MathlibExt.Combinatorics
