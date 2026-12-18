/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.ComputationalBiology.RearrangementWalkLikelihood

/-!
# Maximum likelihood estimates against minimal distances

In the circular model of genome rearrangement with nine regions
(`Domains.Biology.ComputationalBiology.RearrangementWalkLikelihood`, generators the nine
adjacent-pair inversions `circularSwaps 9`), the maximum likelihood estimates of the expected
number of events can order two arrangements the other way round from their minimal distances:
`d_min((2,7,6,5,3)) = 6 < 7 = d_min((2,3)(4,6)(7,9))`, while every maximum likelihood estimate of
`(2,3)(4,6)(7,9)` is smaller than every one of `(2,7,6,5,3)`. The minimal distances are proved in
`maximum_likelihood_rearrangement_distance`; the order of the estimates, which the source reads
from truncated likelihood series (`λ̂ ≈ 12` and `λ̂ ≈ 16`), rests on walk counts in the
symmetric group on nine letters for walks of every length.

Source: S. Serdoz, A. Egri-Nagy, J. Sumner, B. R. Holland, P. D. Jarvis, M. M. Tanaka and
A. R. Francis, "Maximum likelihood estimates of pairwise rearrangement distances", Journal of
Theoretical Biology 423 (2017), 31–40, doi:10.1016/j.jtbi.2017.04.015; arXiv:1602.03962v3,
Section 4 and Figure 2, in the circular model that Sections 2.1, 5 and 9 use.
-/

@[expose] public section

namespace WantedExt.Biology.ComputationalBiology.RearrangementWalkLikelihoodWanted

open Equiv Domains.Biology.ComputationalBiology.RearrangementWalkLikelihood

/-- **Maximum likelihood estimates reverse a minimal-distance order of two arrangements.** In the
circular model with nine regions (positions `ZMod 9`, the source's `1, …, 9` with `9 = 0`, and as
generators the nine adjacent-pair inversions, `circularSwaps 9`), the arrangements
`g₁ = (2,3)(4,6)(7,9)` and `g₂ = (2,7,6,5,3)` satisfy `d_min(g₁) = 7 > 6 = d_min(g₂)`
(`minDistance`), both have maximum likelihood estimates (`mleSet`), and every maximum likelihood
estimate of `g₁` is smaller than every one of `g₂`: `λ̂_{g₁} < λ̂_{g₂}`. The source reads
`λ̂_{g₁} ≈ 12` and `λ̂_{g₂} ≈ 16` from truncated likelihood series.

Source: S. Serdoz, A. Egri-Nagy, J. Sumner, B. R. Holland, P. D. Jarvis, M. M. Tanaka and
A. R. Francis, "Maximum likelihood estimates of pairwise rearrangement distances", Journal of
Theoretical Biology 423 (2017), 31–40, doi:10.1016/j.jtbi.2017.04.015; arXiv:1602.03962v3,
Section 4 and Figure 2, in the circular model that Sections 2.1, 5 and 9 use. -/
theorem_wanted mle_order_reversed :
    minDistance (circularSwaps 9) (swap 2 3 * swap 4 6 * swap 7 9) = 7 ∧
      minDistance (circularSwaps 9) c[2, 7, 6, 5, 3] = 6 ∧
      (mleSet (circularSwaps 9) (swap 2 3 * swap 4 6 * swap 7 9)).Nonempty ∧
      (mleSet (circularSwaps 9) c[2, 7, 6, 5, 3]).Nonempty ∧
      ∀ μ₁ ∈ mleSet (circularSwaps 9) (swap 2 3 * swap 4 6 * swap 7 9),
        ∀ μ₂ ∈ mleSet (circularSwaps 9) c[2, 7, 6, 5, 3], μ₁ < μ₂

end WantedExt.Biology.ComputationalBiology.RearrangementWalkLikelihoodWanted
