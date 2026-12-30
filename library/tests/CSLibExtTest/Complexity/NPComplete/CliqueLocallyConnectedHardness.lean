/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.CliqueLocallyConnectedHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for the reduction of SAT to CLIQUE on locally connected graphs
-/

namespace MetaMathlibExt.Complexity.NPComplete.CliqueLocallyConnected

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open Cslib.Complexity.Karp (encodeKG)

-- Two isolated vertices become four vertices with every edge except the one between the old two.
example : extend (encodeKG 1 2 [false]) = encodeKG 3 4 [true, true, true, true, true, false] := by
  decide

example : newEdges 2 (fun _ => false) = [(0, 3), (0, 2), (0, 1), (1, 3), (1, 2)] := by
  decide

-- The graph with no vertices becomes a single edge.
example : extend (encodeKG 0 0 []) = encodeKG 2 2 [true] := by
  decide

-- One polynomial-time map accepts the empty formula and rejects an empty clause (Karp's graph has
-- no vertices for either), two contradictory unit clauses (Karp's graph has no edges) and an
-- input that encodes no formula.
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    cliqueLocallyConnectedDec (f (encodeCNF [])) = true ∧
    cliqueLocallyConnectedDec (f (encodeCNF [[]])) = false ∧
    cliqueLocallyConnectedDec (f (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
    cliqueLocallyConnectedDec (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_cliqueLocallyConnected
  refine ⟨f, hf, ?_⟩
  simp only [← h, ← Bool.not_eq_true, satDec_encodeCNF]
  refine ⟨⟨fun _ => false, by simp⟩, ?_, ?_, by simp [satDec_of_decodeCNF_eq_none (x := []) rfl]⟩
  · exact fun ⟨v, hv⟩ => by simpa using hv [] (by simp)
  · exact fun ⟨v, hv⟩ => by simp at hv

end MetaMathlibExt.Complexity.NPComplete.CliqueLocallyConnected
