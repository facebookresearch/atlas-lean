/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.DasguptaHierarchicalClusteringMemNP

/-!
# A bounded certificate for a graph with an isolated vertex
-/

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.DasguptaHierarchicalClustering

example :
    let x := bitEncode ((3, [(0, 1, 4)], 8) : DasguptaHierarchicalClusteringInstance)
    ∃ (p : Polynomial ℕ) (V : List Bool × List Bool → Bool), Cslib.Complexity.IsPolyTime V ∧
      (∀ y, dasguptaHierarchicalClusteringDec y ↔ ∃ w, List.length w ≤ p.eval y.length ∧ V (y, w)) ∧
      ∃ w, List.length w ≤ p.eval x.length ∧ V (x, w) := by
  intro x
  obtain ⟨p, V, hV, hv⟩ := dasguptaHierarchicalClustering_mem_NP
  refine ⟨p, V, hV, hv, (hv x).mp ?_⟩
  simp only [x, dasguptaHierarchicalClusteringDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨by simp [WellFormed], .node (.node (.leaf 0) (.leaf 1)) (.leaf 2),
    List.Perm.refl _, by decide⟩
