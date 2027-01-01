/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.ComputationalBiology.TopologicalRNAStructuresArcCentralLimit
import MathlibExt.Probability.Distributions.GaussianCdf

/-!
# Tests for the central limit theorem for the number of arcs

The bound of the theorem gives convergence of the distribution functions at every point. The first
example takes `λ = r = 1`, where every partial chord diagram is a structure; the constants are then
`μ = 1 / 3` and `σ² = 1 / 18`, as
`DomainsTest.Biology.ComputationalBiology.TopologicalRNAStructures` checks. The second takes the
largest arc length allowed for stack length one, `λ = 2`.
-/

namespace DomainsTest.Biology.ComputationalBiology.TopologicalRNAStructuresArcCentralLimit

open Domains.Biology.ComputationalBiology.TopologicalRNAStructures Filter ProbabilityTheory Topology
open WantedExt.Biology.ComputationalBiology.TopologicalRNAStructuresWanted

/-- The distribution functions converge at every point. -/
private theorem tendsto_normalizedArcCDF {g lam r : ℕ} (hg : 1 ≤ g) (hlam : 1 ≤ lam) (hr : 1 ≤ r)
    (hlr : lam ≤ r + 1) (t : ℝ) :
    Tendsto (fun n : ℕ => normalizedArcCDF g lam r n (arcMean lam r) (arcVariance lam r) t) atTop
      (𝓝 (cdf (gaussianReal 0 1) t)) := by
  obtain ⟨K, hK⟩ := normalizedArcCDF_clt hg hlam hr hlr
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun n : ℕ => K / √(n : ℝ)) atTop (𝓝 0) :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop K
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (hK.mono fun n hn => hn t) hlim

/-- The number of arcs of a uniformly random genus-one diagram on `n` vertices is below `μ n` with
probability tending to `1 / 2`. -/
example : Tendsto (fun n : ℕ => normalizedArcCDF 1 1 1 n (arcMean 1 1) (arcVariance 1 1) 0) atTop
    (𝓝 (1 / 2)) := by
  rw [← cdf_gaussianReal_zero]
  exact tendsto_normalizedArcCDF le_rfl le_rfl le_rfl (by decide) 0

/-- At the arc-length threshold `λ = r + 1`, for `a ≤ b` the normalized number of arcs of a
uniformly random genus-two structure lies in `[a, b)` with the Gaussian probability in the limit. -/
example (a b : ℝ) : Tendsto (fun n : ℕ =>
    normalizedArcCDF 2 2 1 n (arcMean 2 1) (arcVariance 2 1) b -
      normalizedArcCDF 2 2 1 n (arcMean 2 1) (arcVariance 2 1) a) atTop
    (𝓝 (cdf (gaussianReal 0 1) b - cdf (gaussianReal 0 1) a)) :=
  (tendsto_normalizedArcCDF (by decide) (by decide) le_rfl (by decide) b).sub
    (tendsto_normalizedArcCDF (by decide) (by decide) le_rfl (by decide) a)

end DomainsTest.Biology.ComputationalBiology.TopologicalRNAStructuresArcCentralLimit
