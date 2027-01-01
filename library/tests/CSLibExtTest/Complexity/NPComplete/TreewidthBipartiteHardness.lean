/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.TreewidthBipartiteHardness
import CSLibExt.Computability.Complexity.DenseToBinary

namespace MetaMathlibExt.Complexity.NPComplete.TreewidthBipartite

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary

-- Check that a positive instance actually decodes to a bipartite graph of the
-- required width. The same map rejects contradictory units and a missing header.
example : ∃ f : List Bool → List Bool, ComplexityTheory.IsPolyTime f ∧
    (∃ i : Treewidth.TreewidthInstance, BitstringEncoding.bitDecode (f (encodeCNF [])) = some i ∧
      BipartiteWellFormed i ∧ Treewidth.TreewidthFeasible i) ∧
    treewidthBipartiteDec (f (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
    treewidthBipartiteDec (f []) = false := by
  classical
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_treewidthBipartite
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · have yes : treewidthBipartiteDec (f (encodeCNF [])) = true :=
      (h _).symm.trans ((satDec_encodeCNF []).mpr ⟨fun _ => false, by simp⟩)
    unfold treewidthBipartiteDec at yes
    split at yes
    · rename_i i hi
      exact ⟨i, hi, of_decide_eq_true yes⟩
    · contradiction
  · rw [← h, ← Bool.not_eq_true, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    have pos := hv [(0, true)] (by simp)
    have neg := hv [(0, false)] (by simp)
    simp at pos neg
    simp [pos] at neg
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none rfl

end MetaMathlibExt.Complexity.NPComplete.TreewidthBipartite
