/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.PureWeightedSimplicialComplex
import Mathlib.Data.Finset.Powerset

open MathlibExt.Combinatorics.PureWeightedSimplicialComplexWanted
open MathlibExt.Combinatorics.RationalSimplicialHomologyShared (facesOfCard)
open scoped BigOperators

private def leftEdge : Finset ℕ := {0, 1}

private def rightEdge : Finset ℕ := {1, 2}

private def twoEdges : Finset (Finset ℕ) := leftEdge.powerset ∪ rightEdge.powerset

private theorem twoEdges_pure : IsPure twoEdges 1 := by
  have edge_subset {σ : Finset ℕ} (hσ : σ ∈ twoEdges) :
      σ ⊆ leftEdge ∨ σ ⊆ rightEdge := by
    simpa only [twoEdges, Finset.mem_union, Finset.mem_powerset] using hσ
  refine ⟨?_, ?_⟩
  · intro σ hσ τ hτ
    rcases edge_subset hσ with hleft | hright
    · exact Finset.mem_union_left _ (Finset.mem_powerset.mpr (hτ.trans hleft))
    · exact Finset.mem_union_right _ (Finset.mem_powerset.mpr (hτ.trans hright))
  · intro σ hσ
    rcases edge_subset hσ with hleft | hright
    · exact ⟨leftEdge, by decide, hleft⟩
    · exact ⟨rightEdge, by decide, hright⟩

private theorem twoEdges_distribution {k : ℕ} (hk : k ≤ 2) :
    IsWeighting twoEdges k (faceDistribution twoEdges 1 k (uniformWeighting twoEdges 1)) :=
  faceDistribution_isWeighting twoEdges 1 k (uniformWeighting twoEdges 1) twoEdges_pure
    (uniformWeighting_isWeighting twoEdges 1 ⟨leftEdge, by decide⟩) hk

example : faceDistribution twoEdges 1 1 (uniformWeighting twoEdges 1) {3} = 0 :=
  (twoEdges_distribution (k := 1) (by decide)).1 {3} (by decide)

example : 0 < faceDistribution twoEdges 1 1 (uniformWeighting twoEdges 1) {1} :=
  (twoEdges_distribution (k := 1) (by decide)).2.1 {1} (by decide)

example :
    ∑ τ ∈ facesOfCard twoEdges 1, faceDistribution twoEdges 1 1 (uniformWeighting twoEdges 1) τ =
      1 :=
  (twoEdges_distribution (k := 1) (by decide)).2.2

example : faceDistribution twoEdges 1 0 (uniformWeighting twoEdges 1) ∅ = 1 := by
  have h := (twoEdges_distribution (k := 0) (by decide)).2.2
  have hfaces : facesOfCard twoEdges 0 = {∅} := by decide
  simpa only [hfaces, Finset.sum_singleton] using h
