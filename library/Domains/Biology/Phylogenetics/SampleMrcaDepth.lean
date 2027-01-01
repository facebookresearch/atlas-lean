/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Depth of a sample's most recent common ancestor

For a rooted binary tree on `n` labelled leaves, the sample is a uniform `k`-subset,
`2 ≤ k ≤ n`. Depth counts edges from the root. The split law uses `β > -2`, including
`β = -1` (critical) and `β = -3/2` (uniform labelled trees).

## References

[M. Fuchs and M. Steel, *Predicting the depth of the most recent common ancestor of a random
sample of k species: the impact of phylogenetic tree shape* (Theorems 1, 2, 9 and 12,
Corollaries 5 and 6 and Proposition 14)][fuchs2026depth] (not read; unverified).
-/

@[expose] public section

namespace Biology.Phylogenetics.SampleMrca

open Finset

-- Probability of the ordered split (i, n - i), with zero mass outside the proper splits.
-- This uses Γ(i + β + 1) / i!, not the shifted beta-binomial law for i - 1.
noncomputable def splitMass (β : ℝ) (n i : ℕ) : ℝ :=
  let weight (j : ℕ) := Real.Gamma (j + β + 1) * Real.Gamma (↑(n - j) + β + 1) /
    ((j.factorial : ℝ) * (n - j).factorial)
  if i ∈ Ioo 0 n then weight i / ∑ j ∈ Ioo 0 n, weight j else 0

-- Mass at depth r for k sampled leaves among n. At depth zero count subsets meeting
-- both children; at depth r + 1 count subsets in either child at depth r there.
noncomputable def depthMass (β : ℝ) (k : ℕ) : ℕ → ℕ → ℝ
  | n, 0 => ∑ i ∈ Ioo 0 n, splitMass β n i *
      (((n.choose k : ℝ) - i.choose k - (n - i).choose k) / n.choose k)
  | n, r + 1 => ∑ i ∈ Ioo 0 n, splitMass β n i *
      ((i.choose k * depthMass β k i r + (n - i).choose k * depthMass β k (n - i) r) /
        n.choose k)

end Biology.Phylogenetics.SampleMrca
