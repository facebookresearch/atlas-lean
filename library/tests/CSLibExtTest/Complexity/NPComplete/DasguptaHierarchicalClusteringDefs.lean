/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.DasguptaHierarchicalClusteringDefs

/-!
# LCA costs and boundary cases for hierarchical clustering
-/

open Cslib.Bioinformatics.Clustering.OptimalLeafOrdering
open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.DasguptaHierarchicalClustering

example : cost (4, [(0, 1, 3), (2, 3, 5), (1, 2, 7)], 44)
    (.node (.node (.leaf 0) (.leaf 1)) (.node (.leaf 2) (.leaf 3))) = 44 := by decide

example : dasguptaHierarchicalClusteringDec [] = false := rfl

example : dasguptaHierarchicalClusteringDec
    (bitEncode ((0, [], 0) : DasguptaHierarchicalClusteringInstance)) = false := by
  simp [dasguptaHierarchicalClusteringDec, WellFormed]

example : dasguptaHierarchicalClusteringDec
    (bitEncode ((2, [(0, 1, 1), (1, 0, 2)], 6) : DasguptaHierarchicalClusteringInstance)) =
    false := by
  simp [dasguptaHierarchicalClusteringDec, WellFormed]

example : dasguptaHierarchicalClusteringDec
    (bitEncode ((1, [], 0) : DasguptaHierarchicalClusteringInstance)) = true := by
  simp only [dasguptaHierarchicalClusteringDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨by simp [WellFormed], .leaf 0, List.Perm.refl _, le_rfl⟩
