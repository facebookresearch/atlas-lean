/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.IntermediateGrowthPcBelowOneAIMGeometricGroupTheoryProblem107
import MathlibExt.Probability.IntermediateGrowthPcBelowOneAIMGeometricGroupTheoryProblem107.Bonds

open MathlibExt.Probability.CayleyBonds

example {E : Type} (e : E) (p : ℝ) : chance {e} (fun _ => p) (fun A => e ∈ A) = p := by
  classical
  rw [← Finset.insert_empty, chance_insert (Finset.notMem_empty e)]
  simp [chance]

example {G : Type} [Group G] (Λ : Finset G) : exits Λ ∅ ↔ 1 ∉ Λ := by
  simp [exits, SimpleGraph.fromEdgeSet_empty, SimpleGraph.reachable_bot]

open Filter MathlibExt.Probability.ProductBondPercolation
open MathlibExt.Probability.IntermediateGrowthPcBelowOneAIMGeometricGroupTheoryProblem107Wanted

example (G : Type) [Group G] [Countable G] (ι : Type) [Finite ι] (P : Group.Generators G ι)
    (hn : ¬ P.HasPolynomialGrowth) (hs : ∀ b : ℝ, 1 < b → ∀ᶠ n in atTop, (P.growth n : ℝ) ≤ b ^ n) :
    criticalProb (SimpleGraph.mulCayley (Set.range P.val)) < 1 :=
  intermediateGrowthPercolationThreshold_holds G ι P hn hs
