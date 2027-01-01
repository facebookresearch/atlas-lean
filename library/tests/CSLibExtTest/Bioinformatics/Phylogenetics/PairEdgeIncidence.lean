/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Bioinformatics.Phylogenetics.PairEdgeIncidence

open SimpleGraph Cslib.Bioinformatics.Phylogenetics.NeighborJoining

namespace CSLibExtTest.PairEdgeIncidence

private theorem degree_one : ∀ v, (pathGraph 2).degree v = 1 := by decide

private def labels : Fin 2 ≃ {v // (pathGraph 2).degree v = 1} where
  toFun v := ⟨v, degree_one v⟩
  invFun := Subtype.val
  left_inv _ := rfl
  right_inv _ := rfl

private theorem internal (v : Fin 2) (hv : (pathGraph 2).degree v ≠ 1) :
    3 ≤ (pathGraph 2).degree v := (hv (degree_one v)).elim

example : pairEdgeIncidence (isTree_pathGraph_add_one 1) labels (by decide) internal
    ⟨s(0, 1), by decide⟩ ⟨s(0, 1), by decide⟩ = 1 := by
  have h : (pathGraph 2).Adj (labels 0) (labels 1) := by decide
  let p : (pathGraph 2).Path (labels 0) (labels 1) := ⟨h.toWalk, by simp [h.ne]⟩
  rw [pairEdgeIncidence_apply _ _ _ _ (show (0 : Fin 2) ≠ 1 by decide)
    (show (pathGraph 2).Adj 0 1 by decide) p]
  exact ite_eq_left (List.mem_cons_self ..)

example : pairEdgeIncidence (isTree_pathGraph_add_one 1) labels (by decide) internal
    ⟨s(1, 0), by decide⟩ ⟨s(1, 0), by decide⟩ =
      WantedExt.Biology.ComputationalBiology.SplitDecompositionWanted.splitMetric
        (side (pathGraph 2) (fun z => (labels z).val) 1 0) 1 0 :=
  pairEdgeIncidence_eq_splitMetric _ _ _ _ (by decide) (by decide)

end CSLibExtTest.PairEdgeIncidence
