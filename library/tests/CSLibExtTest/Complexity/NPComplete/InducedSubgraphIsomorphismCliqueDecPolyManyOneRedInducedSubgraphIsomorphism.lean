/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.InducedSubgraphIsomorphismCliqueDecPolyManyOneRedInducedSubgraphIsomorphism
import CSLibExt.Computability.Complexity.Karp.CliqueCorrect

/-! # Tests for the reduction from CLIQUE to induced subgraph isomorphism -/

namespace MetaMathlibExt.Complexity.NPComplete.InducedSubgraphIsomorphism

open Cslib.Complexity.Karp

-- The same polynomial-time map preserves acceptance and all three sources of rejection.
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    inducedSubgraphIsomorphismDec (f (encodeKG 2 2 [true])) = true ∧
    inducedSubgraphIsomorphismDec (f (encodeKG 3 2 [true])) = false ∧
    inducedSubgraphIsomorphismDec (f (encodeKG 2 2 [])) = false ∧
    inducedSubgraphIsomorphismDec (f (encodeKG 2 2 [true, true])) = false ∧
    inducedSubgraphIsomorphismDec (f [true, false, true]) = false := by
  obtain ⟨f, hp, hf⟩ := cliqueDec_polyManyOneRed_inducedSubgraphIsomorphism
  refine ⟨f, hp, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hf, cliqueDec, kgDec_encodeKG_eq_true]
    refine ⟨by decide, Finset.univ, ?_⟩
    rw [SimpleGraph.isNClique_iff]
    refine ⟨?_, by decide⟩
    intro a _ b _ hab
    refine ⟨hab, ?_⟩
    fin_cases a <;> fin_cases b <;> first | contradiction | decide
  · rw [← hf, Bool.eq_false_iff, ne_eq, cliqueDec, kgDec_encodeKG_eq_true]
    rintro ⟨_, s, hs⟩
    have h := Finset.card_le_univ s
    rw [hs.card_eq, Fintype.card_fin] at h
    omega
  · rw [← hf, Bool.eq_false_iff, ne_eq, cliqueDec, kgDec_encodeKG_eq_true]
    exact fun h => (by decide : ([] : List Bool).length ≠ (pairs 2).length) h.1
  · rw [← hf, Bool.eq_false_iff, ne_eq, cliqueDec, kgDec_encodeKG_eq_true]
    exact fun h => (by decide : [true, true].length ≠ (pairs 2).length) h.1
  · rw [← hf, cliqueDec]
    exact kgDec_of_decodeKG_eq_none (by decide)

end MetaMathlibExt.Complexity.NPComplete.InducedSubgraphIsomorphism
