/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.InducedConnectedSubgraphWithPropertyPiHardness
import CSLibExt.Computability.Complexity.DenseToBinary

namespace MetaMathlibExt.Complexity.NPComplete.InducedConnectedSubgraphWithPropertyPi

open MetaMathlibExt.Complexity.NPComplete.InducedSubgraphWithPropertyPi
open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary

-- A single polynomial map handles the empty conjunction, an empty clause, and a bad word.
example (Φ : GraphProperty) (her : IsHereditary Φ) (nt : IsConnectedNontrivial Φ)
    (poly : propertyDec Φ ∈ ComplexityTheory.P) :
    ∃ f : List Bool → List Bool, ComplexityTheory.IsPolyTime f ∧
      inducedConnectedSubgraphWithPropertyPiDec Φ (f (encodeCNF [])) = true ∧
      inducedConnectedSubgraphWithPropertyPiDec Φ (f (encodeCNF [[]])) = false ∧
      inducedConnectedSubgraphWithPropertyPiDec Φ (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_inducedConnectedSubgraphWithPropertyPi Φ her nt poly
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    exact ⟨fun _ => false, by simp⟩
  · rw [← h, ← Bool.not_eq_true, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    simpa using hv [] (by simp)
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none rfl

end MetaMathlibExt.Complexity.NPComplete.InducedConnectedSubgraphWithPropertyPi
