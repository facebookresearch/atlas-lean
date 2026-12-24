/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.PrecoloringExtensionIntervalGraphsSatDecPolyManyOneRedPrecoloringExtensionIntervalGraphs
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for the reduction to interval-graph precoloring extension

The reduction preserves acceptance, rejection of a contradictory formula, and rejection of
a truncated encoding.
-/

namespace CSLibExtTest.Complexity.NPComplete
namespace PrecoloringExtensionIntervalGraphsSatDecPolyManyOneRedPrecoloringExtensionIntervalGraphs

open MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete.PrecoloringExtensionIntervalGraphs
open Cslib.CookLevin
open Cslib.Complexity.DenseSAT.ToBinary (satDec_encodeCNF satDec_of_decodeCNF_eq_none)

private def satisfiable : CNF := [[(0, true), (1, false)], [(0, false)]]

private def contradictory : CNF := [[(0, true), (1, true)], [(0, false)], [(1, false)]]

private theorem accepts : satDec (encodeCNF satisfiable) = true := by
  apply (satDec_encodeCNF _).mpr
  refine ⟨fun _ => false, ?_⟩
  intro c hc
  simp only [satisfiable, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact ⟨1, false, by decide, rfl⟩
  · exact ⟨0, false, by decide, rfl⟩

private theorem rejects : satDec (encodeCNF contradictory) = false := by
  rw [← Bool.not_eq_true, satDec_encodeCNF]
  rintro ⟨a, ha⟩
  obtain ⟨x, b, h, hval⟩ := ha [(0, false)] (by decide)
  simp at h
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨y, q, h, hval'⟩ := ha [(1, false)] (by decide)
  simp at h
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨z, r, h, hval''⟩ := ha [(0, true), (1, true)] (by decide)
  simp at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all

example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    precoloringExtensionIntervalGraphsDec (f (encodeCNF satisfiable)) = true ∧
    precoloringExtensionIntervalGraphsDec (f (encodeCNF contradictory)) = false ∧
    precoloringExtensionIntervalGraphsDec (f [true, false]) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_precoloringExtensionIntervalGraphs
  exact ⟨f, hf, (h _).symm.trans accepts, (h _).symm.trans rejects,
    (h _).symm.trans (satDec_of_decodeCNF_eq_none (by decide))⟩

end PrecoloringExtensionIntervalGraphsSatDecPolyManyOneRedPrecoloringExtensionIntervalGraphs
end CSLibExtTest.Complexity.NPComplete
