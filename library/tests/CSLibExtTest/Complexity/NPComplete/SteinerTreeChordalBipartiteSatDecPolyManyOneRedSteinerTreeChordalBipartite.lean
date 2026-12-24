/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.SteinerTreeChordalBipartiteSatDecPolyManyOneRedSteinerTreeChordalBipartite
import CSLibExt.Computability.Complexity.DenseToBinary
import CSLibExt.Logics.Propositional.CNF.Semantics

/-!
# Reduction examples

The same polynomial-time function preserves satisfiable, unsatisfiable, and malformed inputs.
-/

namespace CSLibExtTest.Complexity.NPComplete
namespace SteinerTreeChordalBipartiteSatDecPolyManyOneRedSteinerTreeChordalBipartite

open Cslib.CookLevin
open Cslib.Logic.LegacyPL
open Cslib.Complexity.DenseSAT.ToBinary (satDec_encodeCNF satDec_of_decodeCNF_eq_none)
open MetaMathlibExt.Complexity.NPComplete.SteinerTreeChordalBipartite

private def yesFormula : CNF := [[(0, true), (1, false)], [(0, false)]]
private def noFormula : CNF := [[(0, true), (1, false)], [(0, false)], [(1, true)]]

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    steinerTreeChordalBipartiteDec (f (encodeCNF yesFormula)) = true ∧
    steinerTreeChordalBipartiteDec (f (encodeCNF noFormula)) = false ∧
    steinerTreeChordalBipartiteDec (f [true]) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_steinerTreeChordalBipartite
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF, cnfSat_iff_exists_satisfies]
    exact ⟨fun _ => false, by simp [yesFormula]⟩
  · rw [← h, Bool.eq_false_iff, ne_eq, satDec_encodeCNF, cnfSat_iff_exists_satisfies]
    rintro ⟨a, ha⟩
    have h₀ : a 0 = false := by simpa using ha [(0, false)] (by simp [noFormula])
    have h₁ : a 1 = true := by simpa using ha [(1, true)] (by simp [noFormula])
    have hc := ha [(0, true), (1, false)] (by simp [noFormula])
    simp [h₀, h₁] at hc
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none (x := [true]) (by decide)

end SteinerTreeChordalBipartiteSatDecPolyManyOneRedSteinerTreeChordalBipartite
end CSLibExtTest.Complexity.NPComplete
