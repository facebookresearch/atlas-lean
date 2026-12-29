/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.ExactCoverBy3SetsSatDecPolyManyOneRedExactCoverBy3Sets
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Decision preservation on three SAT inputs

The same polynomial-time map handles a satisfiable formula, contradictory unit clauses,
and a truncated input.
-/

namespace CSLibExtTest.Complexity.NPComplete.ExactCoverBy3SetsSatDecPolyManyOneRedExactCoverBy3Sets

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.ExactCoverBy3Sets

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    exactCoverBy3SetsDec (f (encodeCNF [[(2, true), (3, false)], [(2, false)]])) = true ∧
    exactCoverBy3SetsDec (f (encodeCNF [[(2, true)], [(2, false)]])) = false ∧
    exactCoverBy3SetsDec (f [true, false, true]) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_exactCoverBy3Sets
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    refine ⟨fun _ => false, ?_⟩
    simp
  · rw [← h, ← Bool.not_eq_true, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    simp at hv
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none (by decide)

end CSLibExtTest.Complexity.NPComplete.ExactCoverBy3SetsSatDecPolyManyOneRedExactCoverBy3Sets
