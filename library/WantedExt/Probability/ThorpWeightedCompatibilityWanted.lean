/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`lean/ComparatorChallenges/ThorpWeightedCompatibility.lean` (OpenAI math repository,
https://github.com/openai/math), revision `3344da59991ed94f9ba711217b29c1d760badfa6`.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
The comparator has no separate copyright or author notice.
Authors: OpenAI (project attribution in `lean/formalization.yaml`).
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Perm

/-!
# Weighted compatibility on balanced rectangles

A row permutation sends each original column to its new column. The column permutation
at that new column then sends the original row to its new row. A pair of row and column
families is compatible if these new rows are all distinct within each original column.
-/

namespace WantedExt.Probability.ThorpWeightedCompatibilityWanted

open scoped BigOperators

open Classical in
/-- The balanced-rectangle form of the weighted compatibility estimate from Theorem 1.1,
equation (1), p. 4 of OpenAI's preprint
[*Compatibility entropy and the spectrum of a Thorp sweep*](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Compatibility-entropy-and-the-spectrum-of-a-Thorp-sweep-September-26-2026/paper.pdf).
For sufficiently large balanced rectangles, the normalized joint average of the product
of nonnegative weights, set to zero on incompatible pairs, is bounded by the product of
separate linewise power means times `exp (C₀ * n ^ (54 / 100))`. The joint uniform average
is over the Cartesian product of all row and column permutation families, so the line
choices are independent. Constants are uniform in the dimensions and the weights.

The paper states Theorem 1.1 for a deck of size `2 ^ d`, with both side lengths powers
of two. Proposition 3.2 and the proof of Theorem 1.1 (pp. 13–15) use the balance bounds
rather than the dyadic side lengths for this estimate. The
[pinned Lean comparator](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/ThorpWeightedCompatibility.lean#L9-L44)
states the estimate for arbitrary balanced rectangles, as here, with uniform averages
written explicitly as sums divided by cardinalities. No Lean proof is supplied here. -/
public theorem_wanted thorp_weighted_compatibility :
    ∃ L C₀ m₀ : ℝ, 0 < L ∧ 0 < C₀ ∧ 0 < m₀ ∧
      ∀ A D : ℕ,
        let n : ℝ := (A : ℝ) * (D : ℝ)
        let m := Real.sqrt n
        let θ := 1 - L / Real.log m
        m₀ ≤ m → 0 < θ →
        m / 2 ≤ (A : ℝ) → (A : ℝ) ≤ 2 * m → m / 2 ≤ (D : ℝ) → (D : ℝ) ≤ 2 * m →
        ∀ (w : Fin A → Equiv.Perm (Fin D) → ℝ) (v : Fin D → Equiv.Perm (Fin A) → ℝ),
          (∀ i σ, 0 ≤ w i σ) → (∀ k σ, 0 ≤ v k σ) →
          let weightedMean : ℝ :=
            𝔼 rc : (Fin A → Equiv.Perm (Fin D)) × (Fin D → Equiv.Perm (Fin A)),
              if ∀ j : Fin D, Function.Injective (fun i : Fin A => rc.2 (rc.1 i j) i) then
                (∏ i, w i (rc.1 i)) * (∏ k, v k (rc.2 k))
              else 0
          let normalization : ℝ :=
            (Nat.factorial (A * D) : ℝ) / ((Nat.factorial D : ℝ) ^ A * (Nat.factorial A : ℝ) ^ D)
          normalization * weightedMean ≤ Real.exp (C₀ * n ^ (54 / 100 : ℝ)) *
            (∏ i, (𝔼 σ : Equiv.Perm (Fin D), (w i σ) ^ (1 / θ)) ^ θ) *
            (∏ k, (𝔼 σ : Equiv.Perm (Fin A), (v k σ) ^ (1 / θ)) ^ θ)

end WantedExt.Probability.ThorpWeightedCompatibilityWanted
