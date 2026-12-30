/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.PathwidthBipartiteHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for the reduction from SAT to PATHWIDTH on bipartite graphs
-/

namespace CSLibExtTest.Complexity.NPComplete.PathwidthBipartiteHardness

open Cslib.CookLevin
open Cslib.Complexity.DenseSAT.ToBinary (satDec_encodeCNF satDec_of_decodeCNF_eq_none)
open MetaMathlibExt.Complexity.NPComplete.PathwidthBipartite

/-- One polynomial-time map accepts a satisfiable formula and rejects an unsatisfiable formula and
a bit string that encodes no formula. -/
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    pathwidthBipartiteDec (f (encodeCNF [[(0, true), (1, false)], [(1, true)]])) = true ∧
    pathwidthBipartiteDec (f (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
    pathwidthBipartiteDec (f [true]) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_pathwidthBipartite
  refine ⟨f, hf, ?_, ?_, ?_⟩ <;> rw [← h]
  · exact (satDec_encodeCNF _).mpr ⟨fun _ => true, by simp⟩
  · rw [← Bool.not_eq_true, satDec_encodeCNF]
    rintro ⟨a, ha⟩
    simp at ha
  · exact satDec_of_decodeCNF_eq_none (by decide)

end CSLibExtTest.Complexity.NPComplete.PathwidthBipartiteHardness
