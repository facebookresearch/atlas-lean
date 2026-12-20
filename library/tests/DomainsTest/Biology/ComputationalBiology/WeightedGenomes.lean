/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.ComputationalBiology.WeightedGenomes

/-!
# Tests for weighted genomes and wDCJs

A wDCJ starts from a weighted genome, and the weighted graph of an empty adjacency list has no
adjacencies and gives every pair of extremities size `0`.
-/

namespace WeightedGenomesTest

open WantedExt.Biology.ComputationalBiology.WeightedDCJDistanceWanted

/-- A wDCJ starts and ends at weighted genomes. -/
example {N : ℕ} (g h : WeightedGraph N) (hgh : IsWDCJ g h) :
    IsWeightedGenome g ∧ IsWeightedGenome h :=
  ⟨hgh.1, hgh.2.1⟩

/-- The empty adjacency list describes the graph with every intergene size `0`. -/
example (x : WDCJInput) (e : Sym2 (Fin (2 * x.1.length))) : (weightedGenome x []).2 e = 0 := by
  simp [weightedGenome]

end WeightedGenomesTest
