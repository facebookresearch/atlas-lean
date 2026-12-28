/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.DominatingSetChordalBipartiteSatDecPolyManyOneRedDominatingSetChordalBipartite
import CSLibExt.Computability.Complexity.DenseToBinary

/-! # Acceptance and rejection under the reduction to chordal bipartite domination -/

namespace CSLibExtTest.Complexity.NPComplete
namespace DominatingSetChordalBipartiteSatDecPolyManyOneRedDominatingSetChordalBipartite

open Cslib.CookLevin
open MetaMathlibExt.Complexity.NPComplete.DominatingSetChordalBipartite
open Cslib.Complexity.DenseSAT.ToBinary

private def satisfiable : CNF := [[(0, true), (1, false)], [(1, true)]]

private def contradictory : CNF := [[(0, true)], [(0, false)]]

example : ∃ f : List Bool → List Bool, MetaMathlibExt.ComplexityTheory.IsPolyTime f ∧
    dominatingSetChordalBipartiteDec (f (encodeCNF satisfiable)) = true ∧
    dominatingSetChordalBipartiteDec (f (encodeCNF contradictory)) = false := by
  obtain ⟨f, hf, hr⟩ := satDec_polyManyOneRed_dominatingSetChordalBipartite
  refine ⟨f, hf, ?_, ?_⟩
  · rw [← hr (encodeCNF satisfiable), satDec_encodeCNF]
    refine ⟨fun _ => true, ?_⟩
    intro clause h
    simp only [satisfiable, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact ⟨0, true, by simp, rfl⟩
    · exact ⟨1, true, by simp, rfl⟩
  · rw [← hr (encodeCNF contradictory), Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨σ, hσ⟩
    obtain ⟨u, b, hu, hbu⟩ := hσ [(0, true)] (by simp [contradictory])
    obtain ⟨v, c, hv, hcv⟩ := hσ [(0, false)] (by simp [contradictory])
    have hu' : u = 0 ∧ b = true := by simpa using hu
    have hv' : v = 0 ∧ c = false := by simpa using hv
    obtain ⟨rfl, rfl⟩ := hu'
    obtain ⟨rfl, rfl⟩ := hv'
    exact Bool.noConfusion (hbu.symm.trans hcv)

end DominatingSetChordalBipartiteSatDecPolyManyOneRedDominatingSetChordalBipartite
end CSLibExtTest.Complexity.NPComplete
