/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.DasguptaHierarchicalClusteringHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-! # Hierarchical clustering with Dasgupta's cost: small instances and SAT inputs -/

namespace CSLibExtTest.Complexity.NPComplete.DasguptaHierarchicalClustering

open Cslib.Bioinformatics.Clustering.OptimalLeafOrdering
open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.DasguptaHierarchicalClustering

-- Joining the heavy pair first reduces its contribution from nine to six.
example : cost (3, [(0, 1, 3), (0, 2, 1)], 9)
    (.node (.node (.leaf 0) (.leaf 1)) (.leaf 2)) = 9 := by decide

example : cost (3, [(0, 1, 3), (0, 2, 1)], 9)
    (.node (.leaf 0) (.node (.leaf 1) (.leaf 2))) = 12 := by decide

-- The same reduction handles an empty conjunction, an empty clause and malformed framing.
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    dasguptaHierarchicalClusteringDec (f (encodeCNF [])) = true ∧
    dasguptaHierarchicalClusteringDec (f (encodeCNF [[]])) = false ∧
    dasguptaHierarchicalClusteringDec (f [true]) = false := by
  obtain ⟨f, hf, he⟩ := satDec_polyManyOneRed_dasguptaHierarchicalClustering
  refine ⟨f, hf, ?_⟩
  rw [← he, ← he, ← he, satDec_encodeCNF]
  refine ⟨⟨fun _ => false, by simp⟩, Bool.eq_false_iff.mpr ?_,
    satDec_of_decodeCNF_eq_none (by decide)⟩
  intro h
  obtain ⟨_, hv⟩ := (satDec_encodeCNF _).mp h
  simpa using hv [] (by simp)

end CSLibExtTest.Complexity.NPComplete.DasguptaHierarchicalClustering
