/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`lean/ComparatorChallenges/SharpLogRamsey.lean` (openai/math,
https://github.com/openai/math), revision `3344da59991ed94f9ba711217b29c1d760badfa6`.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: OpenAI (project attribution in `lean/formalization.yaml`).
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import MathlibExt.Combinatorics.SimpleGraph.Ramsey

/-!
# Sharp logarithmic bounds for fixed off-diagonal Ramsey numbers

The bounds below are the two inequalities for fixed $s \ge 6$. The logarithmic exponent limit
is a consequence of the bounds, not a separate declaration here.
-/

namespace SimpleGraph

/-- The September 2026 preprint cited below claims the following bounds for fixed $s \ge 6$.
There is one constant $C > 0$ such that for each $\varepsilon > 0$ and all sufficiently large
natural $t$, the classical Ramsey number $R(s,t)$ lies between $t^{s-1}/(\log t)^{s-2+\varepsilon}$
and $C t^{s-1}/(\log t)^{s-2}$. The logarithms are natural.
The lower bound has coefficient one; only its logarithmic exponent involves $\varepsilon$.
This declaration states the two inequalities without a Lean proof.

Source: OpenAI, *Sharp Logarithmic Exponents for Fixed Off-Diagonal Ramsey Numbers*,
September 24, 2026, [Theorem 1.1, p. 2][paper] (the two inequalities). The [pinned comparator's
`MainBounds` clause][comparator] is adapted to the existing `graphRamsey` definition.

[paper]: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Sharp-Logarithmic-Exponents-for-Fixed-Off-Diagonal-Ramsey-Numbers-September-24-2026/paper.pdf
[comparator]: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/SharpLogRamsey.lean#L16-L22 -/
public theorem_wanted graphRamsey_sharp_logarithmic_bounds (s : ℕ) (hs : 6 ≤ s) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t →
      (t : ℝ) ^ (s - 1) / Real.rpow (Real.log (t : ℝ)) (((s - 2 : ℕ) : ℝ) + ε) ≤
        (graphRamsey s t : ℝ) ∧
      (graphRamsey s t : ℝ) ≤ C * (t : ℝ) ^ (s - 1) / (Real.log (t : ℝ)) ^ (s - 2)

end SimpleGraph
