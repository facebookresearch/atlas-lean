/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.PartitionOrdinalTriangleCliqueErdosProblem118

/-!
# Tests for the ordinal refutation of Erdős Problem 118

The refutation gives an ordinal with the triangle relation and a failed clique relation
at a size strictly larger than three.
-/

namespace MathlibExtTest.Combinatorics.PartitionOrdinalTriangleCliqueErdosProblem118

open MathlibExt.Combinatorics.PartitionOrdinalTriangleCliqueErdosProblem118Wanted

example : ∃ α : Ordinal.{0}, PartitionRel α 3 ∧ ∃ n : ℕ, 3 < n ∧ ¬ PartitionRel α n := by
  classical
  by_contra! h
  apply partitionOrdinalTriangleImpliesClique_refuted
  intro α hα n hn
  rcases hn.eq_or_lt with rfl | hlt
  · exact hα
  · exact h α hα n hlt

end MathlibExtTest.Combinatorics.PartitionOrdinalTriangleCliqueErdosProblem118
