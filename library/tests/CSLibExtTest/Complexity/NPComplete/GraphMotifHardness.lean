/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.GraphMotifHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for the SAT reduction to GRAPH MOTIF

The reduction preserves acceptance on the empty conjunction, a single positive unit clause, a
contradictory pair of unit clauses, a single empty clause, and every undecodable bitstring.
-/

namespace CSLibExtTest.Complexity.NPComplete.GraphMotifHardness

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.GraphMotif

/-- One polynomial-time reduction accepts the empty conjunction and a positive unit clause, and
rejects a contradictory pair of unit clauses, a single empty clause, and every undecodable
bitstring. -/
example :
    ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    graphMotifDec (f (encodeCNF [])) = true ∧
    graphMotifDec (f (encodeCNF [[(0, true)]])) = true ∧
    graphMotifDec (f (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
    graphMotifDec (f (encodeCNF [[]])) = false ∧
    ∀ x, decodeCNF x = none → graphMotifDec (f x) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_graphMotif
  refine ⟨f, hf, ?_, ?_, ?_, ?_, fun x hx => (h x).symm.trans (satDec_of_decodeCNF_eq_none hx)⟩
  · rw [← h, satDec_encodeCNF]
    exact ⟨fun _ => false, by simp⟩
  · rw [← h, satDec_encodeCNF]
    exact ⟨fun _ => true, by simp⟩
  · rw [← h, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    have h1 := hv [(0, true)] (by simp)
    have h2 := hv [(0, false)] (by simp)
    simp at h1 h2
    exact Bool.noConfusion (h1.symm.trans h2)
  · rw [← h, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    simpa using hv [] (by simp)

end CSLibExtTest.Complexity.NPComplete.GraphMotifHardness
