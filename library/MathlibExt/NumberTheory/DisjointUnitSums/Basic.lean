/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Counting disjoint subsets with reciprocal sum one -/

@[expose] public section

namespace MathlibExt.NumberTheory.DisjointUnitSumsCountErdosProblem296Wanted

open Filter Topology Asymptotics

/-- There are `k` pairwise disjoint subsets of `{1, …, N}`, each with reciprocal sum `1`. -/
def HasDisjointUnitSums (N k : ℕ) : Prop :=
  ∃ A : Fin k → Finset ℕ, (∀ i, A i ⊆ Finset.Icc 1 N) ∧ (∀ i, ∑ n ∈ A i, (1 : ℚ) / n = 1) ∧
    Pairwise fun i j => Disjoint (A i) (A j)

/-- `k(N)`: the largest such `k`, as `sSup`. It is a maximum because every such `k` is at most
`∑_{n ≤ N} 1/n` (not proved here; the `A i` are disjoint and each has reciprocal sum `1`). -/
noncomputable def maxDisjointUnitSums (N : ℕ) : ℕ :=
  sSup {k | HasDisjointUnitSums N k}

/-- Erdős Problem 296, estimate: `k(N) = (1 + o(1)) log N`. -/
def maxDisjointUnitSumsAsymptotic : Prop :=
  Tendsto (fun N : ℕ => (maxDisjointUnitSums N : ℝ) / Real.log N) atTop (𝓝 1)

end MathlibExt.NumberTheory.DisjointUnitSumsCountErdosProblem296Wanted
