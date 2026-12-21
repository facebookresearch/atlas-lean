/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.CommonSubtreeMemNP

/-!
# COMMON SUBTREE verifier tests

A singleton tree has no edge endpoints. Two copies still admit the singleton as a common
subtree, whereas the empty collection is malformed.
-/

namespace CSLibExtTest.Complexity.NPComplete.CommonSubtreeMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.CommonSubtree

private abbrev single : ℕ × List (ℕ × ℕ) := (1, [])

private def yes := bitEncode (([single, single], 1) : CommonSubtreeInstance)
private def no := bitEncode (([], 1) : CommonSubtreeInstance)

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval yes.length ∧ R (yes, w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval no.length → R (no, w) = false) := by
  obtain ⟨p, R, hR, h⟩ := commonSubtree_mem_NP
  refine ⟨p, R, hR, (h yes).mp ?_, fun w hw => ?_⟩
  · have ht : (Graph single).IsTree := by
      have he : Graph single = SimpleGraph.pathGraph 1 := by
        ext u v
        rw [Subsingleton.elim u v]
        simp
      rw [he]
      exact SimpleGraph.isTree_pathGraph_add_one 0
    simp only [yes, commonSubtreeDec, bitDecode_bitEncode, decide_eq_true_eq]
    refine ⟨⟨by simp, ?_, by decide⟩, 1, le_rfl, Graph single, ht, ?_⟩
    · simpa [single] using ht
    · simpa using (show Nonempty (Graph single ↪g Graph single) from
        ⟨SimpleGraph.Embedding.refl⟩)
  · rw [Bool.eq_false_iff]
    intro ha
    have hno := (h no).mpr ⟨w, hw, ha⟩
    simp [no, commonSubtreeDec, WellFormed] at hno

end CSLibExtTest.Complexity.NPComplete.CommonSubtreeMemNP
