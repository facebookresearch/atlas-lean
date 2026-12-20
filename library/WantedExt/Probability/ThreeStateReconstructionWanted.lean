/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file (the statement signature) are adapted from:

`lean/ComparatorChallenges/ThreeStateTreeClauses.lean` (`openai/math`, lines 92–95 at
`3344da59991ed94f9ba711217b29c1d760badfa6`), project author: OpenAI.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
The cited source file carries no separate copyright notice.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.BranchingProcess.ThreeStateBroadcast

open Filter ProbabilityTheory.ThreeStateBroadcast
open scoped Topology

namespace WantedExt.Probability

/-- For the three-state symmetric broadcast with a uniform root, admissible correlation
`lam`, and exactly `b` children at each vertex, `b * lam ^ 2 > 1` implies that the expected
posterior total variation from the uniform prior converges to a strictly positive real limit.
The observation is the recursive multiset of child observations, retaining the truncated
unordered tree shape and boundary spins; observations of zero mass contribute zero.

Source: [ThreeStateTreeClauses.lean, lines 92–95][source], whose `Observation` and
`observationLaw` definitions give the recursive multiset observation convention; the
[scope document][scope] gives the threshold scope.

[source]: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/ThreeStateTreeClauses.lean#L92-L95
[scope]: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/229.md -/
public theorem_wanted threeStateReconstruction_regularTree_aboveKestenStigum
    (b : ℕ) (lam : ℝ) (hlam : Admissible lam) (hKS : 1 < (b : ℝ) * lam ^ 2) :
    ∃ a : ℝ, 0 < a ∧
      Tendsto (fun ℓ : ℕ => advantage lam hlam (PMF.pure b) ℓ) atTop (𝓝 a)

end WantedExt.Probability
