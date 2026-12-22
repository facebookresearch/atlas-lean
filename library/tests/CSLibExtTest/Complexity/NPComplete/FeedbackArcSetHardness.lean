/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.FeedbackArcSetHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Boundary cases of the SAT reduction to FEEDBACK ARC SET

The empty conjunction is satisfiable, a single empty clause is not, and every failed parse
must be rejected by the same map.
-/

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.FeedbackArcSet

private theorem reduction_boundary_cases :
    ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    feedbackArcSetDec (f (encodeCNF [])) = true ∧
    feedbackArcSetDec (f (encodeCNF [[]])) = false ∧
    ∀ x, decodeCNF x = none → feedbackArcSetDec (f x) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_feedbackArcSet
  refine ⟨f, hf, ?_, ?_, fun x hx => (h x).symm.trans (satDec_of_decodeCNF_eq_none hx)⟩
  · rw [← h, satDec_encodeCNF]
    exact ⟨fun _ => false, by simp⟩
  · rw [← h, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    simpa using hv [] (by simp)
