/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`lean/ComparatorChallenges/SecondKahnKalai.lean`, lines 58–69
(`openai/math` at `3344da59991ed94f9ba711217b29c1d760badfa6`).
Original copyright notice: none stated in the source file.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: OpenAI (project attribution in `lean/formalization.yaml`).
Adapted portion: the statement of the two threshold bounds.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import MathlibExt.Combinatorics.SimpleGraph.ContainmentThreshold

/-!
# The second Kahn–Kalai bound for graph containment

The constants are those of [The second Kahn–Kalai conjecture, Theorem 1.1][paper]
(OpenAI, September 24, 2026). The [comparator statement at lines 58–69][comparator]
uses a product measure on edge sets; this statement uses Mathlib's binomial random graph law.

[paper]: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-second-Kahn-Kalai-conjecture-September-24-2026/paper.pdf
[comparator]: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/SecondKahnKalai.lean#L58-L69
-/

namespace SimpleGraph

/-- **Second Kahn–Kalai bound for graph containment.** Let `n ≥ 2` and let `H` be a finite
simple graph with at most `n` vertices and `m ≥ 1` edges. Write $p_c$ for its containment
threshold and $p_E$ for its subgraph expectation threshold in `G(n, p)`. Then

$$p_c \le \min(1, 2048 e^{50} p_E (1 + \log_2 m)),\qquad
p_c \le 6144 e^{50} p_E \log_2 n.$$

Source: OpenAI, *The second Kahn–Kalai conjecture* (September 24, 2026), Theorem 1.1. -/
public theorem_wanted secondKahnKalaiBounds (n : ℕ) {V : Type*} [Fintype V] (H : SimpleGraph V)
    (hn : 2 ≤ n) (hcard : Fintype.card V ≤ n) (hedge : 1 ≤ Nat.card H.edgeSet) :
    containmentThreshold n H ≤
      min 1 (2048 * Real.exp 50 * subgraphExpectationThreshold n H *
        (1 + Real.logb 2 (Nat.card H.edgeSet : ℝ))) ∧
    containmentThreshold n H ≤
      6144 * Real.exp 50 * subgraphExpectationThreshold n H * Real.logb 2 (n : ℝ)

end SimpleGraph
