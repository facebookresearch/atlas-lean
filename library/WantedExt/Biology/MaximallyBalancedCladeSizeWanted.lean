/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Phylogenetics.CladeSizeMetaconcept
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Data.Nat.Dist
public import Mathlib.Order.Interval.Set.ProjIcc

/-!
# Maximally balanced trees uniquely minimize clade size sums

The sums are taken with a strictly increasing, strictly convex function.
-/

@[expose] public section

namespace WantedExt.Biology.MaximallyBalancedCladeSizeWanted

open WantedExt.Biology.CladeSizeMetaconceptWanted

def MaximallyBalanced {n : ℕ} (q : BinaryTreeShape n) : Prop :=
  ∃ T : RootedTree n, treeShape T = q.val ∧ IsBinary T ∧
    ∀ v ∈ internalVertices T, ∀ a ∈ children T.graph v, ∀ b ∈ children T.graph v,
      Nat.dist (cladeSize T a) (cladeSize T b) ≤ 1

/-- For every positive leaf count and every strictly increasing, strictly convex function
on the real interval `[2, ∞)`, a maximally balanced unlabelled, unordered rooted binary
shape attains the minimum of the clade size metaconcept, and every shape attaining that
value equals it. Maximally balanced means that every internal vertex has two children
whose descendant-leaf counts differ by at most one. Strict convexity is expressed on
`[2, ∞)` using `Set.IciExtend f`, which agrees with `f` throughout its domain. The leaf
count includes `n = 1`.

Source: M. Fischer, T. N. Hamann and K. Wicke, "Metaconcepts of rooted tree balance",
Bulletin of Mathematical Biology 87(9) (2025), 134, Theorem 3.17 and Lemmas 3.18–3.19,
https://doi.org/10.1007/s11538-025-01509-y. -/
public theorem_wanted maximallyBalanced_unique_minimizer (n : ℕ) (hn : 1 ≤ n)
    (f : RealGeTwo → ℝ) (hf_increasing : StrictMono f)
    (hf_convex : StrictConvexOn ℝ (Set.Ici (2 : ℝ)) (Set.IciExtend f)) :
    ∃ Tmb : BinaryTreeShape n, MaximallyBalanced Tmb ∧
      (∀ U : BinaryTreeShape n,
        binaryStatistic (cladeSizeMetaconcept n hn) f Tmb ≤
          binaryStatistic (cladeSizeMetaconcept n hn) f U) ∧
      (∀ U : BinaryTreeShape n,
        binaryStatistic (cladeSizeMetaconcept n hn) f U =
            binaryStatistic (cladeSizeMetaconcept n hn) f Tmb ↔ U = Tmb)

end WantedExt.Biology.MaximallyBalancedCladeSizeWanted
