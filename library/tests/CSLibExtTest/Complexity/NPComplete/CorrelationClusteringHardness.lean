/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.CorrelationClusteringHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-! # Tests for CORRELATION CLUSTERING -/

namespace MetaMathlibExt.Complexity.NPComplete.CorrelationClustering

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary BitstringEncoding

example : Cslib.Complexity.PolyManyOneRed satDec correlationClusteringDec :=
  satDec_polyManyOneRed_correlationClustering

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    (∀ φ, correlationClusteringDec (f (encodeCNF φ)) = true ↔ CNFSat φ) ∧
    (∀ φ, correlationClusteringDec (f (encodeCNF ([] :: φ))) = false) ∧
    (∀ x, decodeCNF x = none → correlationClusteringDec (f x) = false) := by
  obtain ⟨f, hf, he⟩ := satDec_polyManyOneRed_correlationClustering
  refine ⟨f, hf, fun φ => ?_, fun φ => ?_, fun x hx => ?_⟩
  · rw [← he, satDec_encodeCNF]
  · rw [← he, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨_, h⟩
    obtain ⟨_, _, hm, _⟩ := h [] (List.mem_cons_self ..)
    exact List.not_mem_nil hm
  · rw [← he, satDec_of_decodeCNF_eq_none hx]

example : correlationClusteringDec
    (bitEncode (([[true, false], [true, false]], 1) : CorrelationClusteringInstance)) = false := by
  let i : CorrelationClusteringInstance := ([[true, false], [true, false]], 1)
  have h : ¬WellFormed i := fun hw => Bool.false_ne_true (hw.2 0 (by decide) 1 (by decide))
  change correlationClusteringDec (bitEncode i) = false
  simp [correlationClusteringDec, h]

example : disagreements ([[false, true], [true, false]], 0) id = 1 := by decide

example : disagreements ([[true, false], [false, true]], 0) (fun _ => ⟨0, by decide⟩) = 1 := by
  decide

end MetaMathlibExt.Complexity.NPComplete.CorrelationClustering
