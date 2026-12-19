/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.CoveringByCliquesHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-! # Boundary cases for the reduction from SAT to COVERING BY CLIQUES -/

namespace MetaMathlibExt.Complexity.NPComplete.CoveringByCliques

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary

example : Cslib.Complexity.PolyManyOneRed satDec coveringByCliquesDec :=
  satDec_polyManyOneRed_coveringByCliques

-- The same polynomial-time map must accept the empty conjunction, reject a single empty
-- clause, and reject every string that does not encode a formula.
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    coveringByCliquesDec (f (encodeCNF [])) = true ∧
    coveringByCliquesDec (f (encodeCNF [[]])) = false ∧
    ∀ x, decodeCNF x = none → coveringByCliquesDec (f x) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_coveringByCliques
  refine ⟨f, hf, ?_, ?_, fun x hx => (h x).symm.trans (satDec_of_decodeCNF_eq_none hx)⟩
  · rw [← h, satDec_encodeCNF]
    exact ⟨fun _ => false, fun _ hC => by simp at hC⟩
  · rw [← h, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨_, hs⟩
    obtain ⟨_, _, hl, -⟩ := hs [] (by simp)
    exact List.not_mem_nil hl

end MetaMathlibExt.Complexity.NPComplete.CoveringByCliques
