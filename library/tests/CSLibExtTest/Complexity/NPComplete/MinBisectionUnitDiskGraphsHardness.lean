/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MinBisectionUnitDiskGraphsHardness

namespace CSLibExtTest.Complexity.NPComplete.MinBisectionUnitDiskGraphsHardness

open MetaMathlibExt.Complexity.NPComplete.MinBisectionUnitDiskGraphs
open Cslib.CookLevin

-- The same map must distinguish a satisfiable unit clause from contradictory clauses
-- and reject the empty bit string, which has no clause count.
example : ∃ f : List Bool → List Bool, MetaMathlibExt.ComplexityTheory.IsPolyTime f ∧
    minBisectionUnitDiskGraphsDec (f (encodeCNF [[(0, true)]])) = true ∧
    minBisectionUnitDiskGraphsDec (f (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
    minBisectionUnitDiskGraphsDec (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_minBisectionUnitDiskGraphs
  refine ⟨f, hf, ?_, ?_, ?_⟩ <;> rw [← h]
  · have ha : encodeCNF [[(0, true)]] ∈ SATLang :=
      ⟨_, rfl, fun _ => true, by simp⟩
    simp [satDec, ha]
  · have hn : encodeCNF [[(0, true)], [(0, false)]] ∉ SATLang := by
      rintro ⟨φ, he, v, hv⟩
      rw [encodeCNF_injective he] at hv
      simp at hv
    simp [satDec, hn]
  · have hn : [] ∉ SATLang := by
      rintro ⟨φ, he, -⟩
      have hd := decodeCNF_encodeCNF φ
      rw [he] at hd
      contradiction
    simp [satDec, hn]

end CSLibExtTest.Complexity.NPComplete.MinBisectionUnitDiskGraphsHardness
