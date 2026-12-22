/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
import MathlibExt.GameTheory.SocialChoice.MetricDistortion

/-!
# A lower bound on randomized metric distortion (wanted)

The target is a uniform lower bound strictly above $2.112$ on the worst-case distortion of
randomized voting rules over all positive finite electorate and candidate sizes.
-/

namespace MathlibExt.GameTheory.SocialChoice.MetricDistortionBounds

open MathlibExt.GameTheory.SocialChoice.ArrowWanted (Profile)
open MathlibExt.GameTheory.SocialChoice.MetricDistortion (randomizedDistortion)

/-- **Randomized voting rules cannot beat metric distortion 2.112.**
There is a real constant $\delta > 2.112$ such that for every family of randomized voting rules,
one for each positive number of voters and candidates, the supremum of their metric distortions
across all these sizes is at least $\delta$.

Each rule maps a profile of strict total rankings to a probability distribution on candidates.
Its distortion is the supremum over profiles and consistent pseudometrics on the disjoint union
of voters and candidates of the expected social cost divided by the least candidate cost.
A voter's ranking must put nearer candidates first, and a candidate's cost is the sum of its
distances to the voters. The ratio lies in $[0,\infty]$, with $0/0=1$ and $x/0=\infty$ for $x>0$.

Source: ATLAS, *Randomized voting rules cannot beat metric distortion 2.112*, citing
M. Charikar and P. Ramakrishnan, *Metric Distortion Bounds for Randomized Social Choice*,
SODA 2022, arXiv:2111.03694 (not read; unverified). -/
theorem_wanted exists_lowerBound_randomizedDistortion :
    ∃ δ : ℝ, 2.112 < δ ∧
      ∀ f : (n m : ℕ) → Profile (Fin (m + 1)) (Fin (n + 1)) → PMF (Fin (m + 1)),
        ENNReal.ofReal δ ≤ ⨆ (n : ℕ) (m : ℕ), randomizedDistortion (f n m)

end MathlibExt.GameTheory.SocialChoice.MetricDistortionBounds
