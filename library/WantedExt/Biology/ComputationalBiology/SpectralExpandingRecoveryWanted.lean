/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.ComputationalBiology.SpectralExpandingRecovery
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Recovery by exact Spectral-Expanding on rings

The algorithmic achievability clause is stated for the actual three-stage exact estimator,
not an unspecified estimator. This file does not prove recovery and does not transfer that
clause to an integer power-method seed or finite-precision eigensolver.
-/

@[expose] public section

set_option autoImplicit false

namespace WantedExt.Biology.ComputationalBiology.CommunityRecoveryLocalityWanted

open Filter Topology
open Domains.Biology.ComputationalBiology.CommunityRecoveryLocality
open scoped NNReal

/-- **Spectral-Expanding achieves the ring threshold.** Fix `θ ∈ (0, 1/2)`, `ε > 0`, and `c > 0`.
On the rings with `n` vertices and locality radii `r n`, let `lam n` be the nonnegative Poisson
rate per edge. Suppose eventually `r n ≥ c (log n)^3` and the expected sample size is at least
`(1 + ε) · ringThreshold n θ`, where the threshold is
`n log n / (2 (1 - exp(-KL(1/2 ‖ θ))))`. Then there is a positive integer constant `C` such
that running the exact Spectral-Expanding estimator for `C · (1 + ⌊log₂ n⌋)` synchronous
majority rounds has error tending to zero, taking the maximum over all binary labellings.
A recovery counts as correct up to a global flip; probability is over the given noisy
Poisson samples, not over a prior on the labels. `Nat.log2 0 = 0` in the finite-size formula.

The exact initialization is noncomputable; the logarithmic round bound is not a runtime
bound for computing its eigenvector. Source: Chen, Kamath, Suh and Tse, *Community Recovery
in Graphs with Locality*, ICML 2016, [arXiv:1602.03828v3](https://arxiv.org/abs/1602.03828v3),
§3.1.1, Algorithms 1–2, §3.2.1, Theorem 1, equations (5)–(6) and the paragraph after Remark 3,
and Appendix B.3, Theorem 6 (contraction in successive refinement). -/
theorem_wanted spectralExpanding_worstCaseError_tendsto_zero {θ : unitInterval}
    (hθ₀ : 0 < (θ : ℝ)) (hθ₁ : (θ : ℝ) < 1 / 2) {ε : ℝ} (hε : 0 < ε) {c : ℝ} (hc : 0 < c)
    (r : ℕ → ℕ) (lam : ℕ → ℝ≥0) (hr : ∀ᶠ n : ℕ in atTop, c * Real.log n ^ 3 ≤ r n)
    (hm : ∀ᶠ n in atTop, (1 + ε) * ringThreshold n θ ≤ sampleSize (ringGraph n (r n)) (lam n)) :
    ∃ C : ℕ, 0 < C ∧
      Tendsto (fun n => worstCaseError (pairwiseLaw (ringGraph n (r n)) (lam n) θ)
        (spectralExpanding n (r n) (C * (1 + Nat.log2 n)))) atTop (𝓝 0)

end WantedExt.Biology.ComputationalBiology.CommunityRecoveryLocalityWanted
