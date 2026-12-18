/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`lean/ComparatorChallenges/Sunflower.lean` (`openai/math`, lines 13–17 at
`3344da59991ed94f9ba711217b29c1d760badfa6`).
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.SetFamily.SunflowerLemma

/-!
# A fixed-base exponential bound for uniform sunflowers

The fixed-petal sunflower bound replaces the factorial dependence on the uniformity in
`exists_isDeltaSystem` with an exponential whose base depends only on the number of petals.
We use the finite-family predicate `IsDeltaSystem` for common pairwise intersections.

## References

* OpenAI, *An exponential bound for sunflowers* (November 24, 2026), Theorem 1.1, p. 1.
* `openai/math`, `lean/OAI/Combinatorics/Sunflower/FixedBase.lean`, lines 41–48 at
  `3344da59991ed94f9ba711217b29c1d760badfa6`, gives the uniform finite-family formulation.
-/

namespace MathlibExt.Combinatorics.SetFamily.SunflowerLemma

universe u

/-- **Fixed-base exponential bound for uniform sunflowers.** For each `r ≥ 3` there is a positive
natural base `C` that works for every uniformity `k` and ground type. A finite family of distinct
`k`-element sets of cardinality strictly greater than `C ^ k` contains a delta system with exactly
`r` members. This is the uniform case of Theorem 1.1 of *An exponential bound for sunflowers*.
Uniformity zero is included: such a family has at most one member, so the strict premise fails. -/
public theorem_wanted exists_isDeltaSystem_of_exponential_bound (r : ℕ) (hr : 3 ≤ r) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ (k : ℕ) (α : Type u) [DecidableEq α] (F : Finset (Finset α)),
      (∀ A ∈ F, A.card = k) → C ^ k < F.card →
      ∃ G ⊆ F, G.card = r ∧ IsDeltaSystem G

end MathlibExt.Combinatorics.SetFamily.SunflowerLemma
