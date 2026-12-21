/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import MathlibExt.Analysis.Complex.Wiman

/-! # Darboux's coefficient decay theorem -/

namespace WantedExt.Combinatorics.DarbouxBoundaryDecayWanted

open Filter
open scoped Asymptotics

/-- **Darboux's coefficient decay theorem.** Let `F` be holomorphic on the open unit disc and
continuous on the closed unit disc. For a natural number `k`, suppose the angular trace
`θ ↦ F (exp (θ i))` on `ℝ` is `C^k`. This is a real differentiability condition on the trace,
not complex differentiability on or across the boundary. If `a_n` is the ordinary Taylor
coefficient at zero (`Complex.wimanTaylorCoefficient F n`), then `a_n = o(1/n^k)` as
`n → ∞`. The sequence is indexed by `n + 1` to use only positive indices. For `k = 0`, the
comparison sequence is constant one, so the coefficients tend to zero.

Source: Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge
University Press, 2009, §VI.11, p. 436, Theorem VI.14, Eq. (77), and its proof following
Eq. (78), <https://ac.cs.princeton.edu/home/AC.pdf>. -/
public theorem_wanted darboux_taylor_coefficient_isLittleO (F : ℂ → ℂ) (k : ℕ)
    (hF : DifferentiableOn ℂ F (Metric.ball 0 1)) (hclosed : ContinuousOn F (Metric.closedBall 0 1))
    (htrace : ContDiff ℝ k (fun θ : ℝ => F (Complex.exp ((θ : ℂ) * Complex.I)))) :
    (fun n : ℕ => Complex.wimanTaylorCoefficient F (n + 1))
      =o[atTop] (fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ k)⁻¹)

end WantedExt.Combinatorics.DarbouxBoundaryDecayWanted
