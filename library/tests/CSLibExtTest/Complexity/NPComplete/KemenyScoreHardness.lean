/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.KemenyScoreHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Boundary cases for the SAT reduction to KEMENY SCORE
-/

open MetaMathlibExt.Complexity.NPComplete.KemenyScore
open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary

-- Distinguish the empty conjunction from a single empty clause, and reject every
-- undecodable word using the same polynomial-time map.
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    kemenyScoreDec (f (encodeCNF [])) = true ∧
    kemenyScoreDec (f (encodeCNF [[]])) = false ∧
    ∀ x, decodeCNF x = none → kemenyScoreDec (f x) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_kemenyScore
  refine ⟨f, hf, ?_, ?_, fun x hx => ?_⟩
  · rw [← h, satDec_encodeCNF]
    exact ⟨fun _ => false, by simp⟩
  · rw [← h, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨_, hs⟩
    simpa using hs [] (by simp)
  · exact (h x).symm.trans (satDec_of_decodeCNF_eq_none hx)
