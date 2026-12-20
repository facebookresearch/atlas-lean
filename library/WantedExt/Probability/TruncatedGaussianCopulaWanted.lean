/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Statistics.TruncatedGaussianCopula
public import MathlibExt.Probability.Statistics.KendallTau
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# The truncated–truncated Gaussian bridge

G. Yoon, I. Gaynanova and C. L. Müller, *Microbial Networks in SPRING*, Frontiers in Genetics
10:516 (2019), §2.1, Theorem 1 and Remark 1, doi:10.3389/fgene.2019.00516. See also
G. Yoon, R. J. Carroll and I. Gaynanova, *Sparse semiparametric canonical correlation analysis
for data of mixed types*, Biometrika 107 (2020), §2.2, Theorem 1, and §3.1, Theorems 4–5,
doi:10.1093/biomet/asaa007. The latter specifies `-1 < r < 1` for strict increase. The observed law
and its population tau-a are defined independently of the Gaussian CDF expression. Together
with `integral_sampleKendallTau`, the population statement gives the expected sample statistic
for every sample size at least two. Strict increase is on the correlation domain, so inversion
is on the image, not a map from every empirical tau to an exact solution.
-/

@[expose] public section

namespace ProbabilityTheory.TruncatedGaussianCopula

open MeasureTheory Set Filter Topology

/-- Theorem 1: the iid sign-product expectation for two distinct observed coordinates of a
truncated Gaussian copula is the difference of the two four-dimensional Gaussian orthants. -/
public theorem_wanted kendallTau_observedLaw_eq_bridge {p : ℕ} (P : Measure (Fin p → ℝ))
    [IsProbabilityMeasure P] {f S} (h : IsCopulaLaw P f S) {j k : Fin p} (hjk : j ≠ k)
    {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    kendallTau (observedLaw P j k c d) = bridge (f j c) (f k d) (S j k)

/-- Theorem 1, monotonicity: for fixed finite cutoffs the bridge is strictly increasing in
latent correlation. In particular the inverse is single-valued on its image. -/
public theorem_wanted strictMonoOn_bridge (a b : ℝ) : StrictMonoOn (bridge a b) (Ioo (-1) 1)

/-- The constrained least-squares fit on the closed interval is unique even when the empirical
target is not attainable. This endpoint version requires continuity up to the endpoints;
it is not the claim that the inverse on the open interval accepts every empirical tau. -/
public theorem_wanted existsUnique_bridge_leastSquares (a b t : ℝ) :
    ∃! r, r ∈ Icc (-1 : ℝ) 1 ∧ ∀ s ∈ Icc (-1 : ℝ) 1,
      (bridge a b r - t) ^ 2 ≤ (bridge a b s - t) ^ 2

/-- Removing both cutoffs recovers the continuous Gaussian Kendall bridge. The thresholds
may tend independently to minus infinity. This is a limiting statement, not the effect of
setting the cutoffs to zero. -/
public theorem_wanted tendsto_bridge_no_truncation {r : ℝ} (hr : r ∈ Icc (-1 : ℝ) 1) :
    Tendsto (fun d : ℝ × ℝ => bridge d.1 d.2 r) (atBot ×ˢ atBot)
      (𝓝 (2 / Real.pi * Real.arcsin r))

end ProbabilityTheory.TruncatedGaussianCopula
