/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.PathwidthChordalBipartite
import CSLibExt.Computability.Complexity.DenseToBinary
import CSLibExt.Logics.Propositional.CNF.Semantics

/-!
# Tests for the SAT reduction to pathwidth on chordal bipartite graphs
-/

namespace CSLibExtTest.Complexity.NPComplete.PathwidthChordalBipartite

open Cslib.CookLevin
open Cslib.Complexity.DenseSAT.ToBinary (satDec_encodeCNF satDec_of_decodeCNF_eq_none)
open Cslib.Logic.LegacyPL
open MetaMathlibExt.Complexity.NPComplete.PathwidthChordalBipartite

/-- One polynomial-time map handles satisfiable, unsatisfiable, and malformed SAT inputs. -/
example :
    ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
      pathwidthChordalBipartiteDec
        (f (encodeCNF [[(0, true), (1, true)], [(0, false)]])) = true ∧
      pathwidthChordalBipartiteDec
        (f (encodeCNF [[(0, true), (1, true)], [(0, false)], [(1, false)]])) = false ∧
      pathwidthChordalBipartiteDec (f [true]) = false := by
  obtain ⟨f, hf, preserves⟩ := satDec_polyManyOneRed_pathwidthChordalBipartite
  refine ⟨f, hf, ?_, ?_, ?_⟩ <;> rw [← preserves]
  · apply (satDec_encodeCNF _).mpr
    refine cnfSat_iff_exists_satisfies.mpr ⟨fun v => v == 1, ?_⟩
    simp
  · apply Bool.eq_false_iff.mpr
    intro h
    obtain ⟨a, ha⟩ := cnfSat_iff_exists_satisfies.mp ((satDec_encodeCNF _).mp h)
    have h₀ : a 0 = false := by simpa using ha [(0, false)] (by simp)
    have h₁ : a 1 = false := by simpa using ha [(1, false)] (by simp)
    have hpos := ha [(0, true), (1, true)] (by simp)
    simp [h₀, h₁] at hpos
  · exact satDec_of_decodeCNF_eq_none (by decide)

end CSLibExtTest.Complexity.NPComplete.PathwidthChordalBipartite
