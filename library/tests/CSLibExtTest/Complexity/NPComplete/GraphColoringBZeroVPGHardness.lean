/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.GraphColoringBZeroVPGHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.DenseToBinary
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# Tests for the SAT reduction to GRAPH K-COLORABILITY ON B₀-VPG GRAPHS

Checks the exact theorem type, NP-hardness transfer from SAT via Cook-Levin, and behavior of the
reduction on satisfiable, empty, unsatisfiable, empty-clause, and undecodable inputs.
-/

namespace CSLibExtTest.Complexity.NPComplete.GraphColoringBZeroVPGHardness

open MetaMathlibExt.Complexity.NPComplete.GraphColoringBZeroVPG
open Cslib.CookLevin
open Cslib.Complexity.DenseSAT.ToBinary (satDec_encodeCNF satDec_of_decodeCNF_eq_none)

/-- The exact wanted statement type is proved. -/
example :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec graphColoringBZeroVPGDec :=
  satDec_polyManyOneRed_graphColoringBZeroVPG

/-- Composing with Cook-Levin establishes NP-hardness of `graphColoringBZeroVPGDec`. -/
example : Cslib.Complexity.NPHard graphColoringBZeroVPGDec :=
  Cslib.Complexity.NPHard.of_polyManyOneRed
    Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
    satDec_polyManyOneRed_graphColoringBZeroVPG

private def satFormula : CNF := [[(3, true), (4, false)], [(3, false), (4, true)]]

private def emptyFormula : CNF := []

private def emptyClauseFormula : CNF := [[]]

private def unsatFormula : CNF := [[(3, true)], [(3, false)]]

private theorem satFormula_satisfiable : CNFSat satFormula := by
  refine ⟨fun _ => true, fun c hc => ?_⟩
  simp only [satFormula, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact ⟨3, true, by simp, rfl⟩
  · exact ⟨4, true, by simp, rfl⟩

private theorem emptyFormula_satisfiable : CNFSat emptyFormula :=
  ⟨fun _ => false, fun _ hc => by simp [emptyFormula] at hc⟩

private theorem emptyClauseFormula_unsatisfiable : ¬ CNFSat emptyClauseFormula := by
  rintro ⟨v, hv⟩
  obtain ⟨_, _, hm, _⟩ := hv [] (by simp [emptyClauseFormula])
  simp at hm

private theorem unsatFormula_unsatisfiable : ¬ CNFSat unsatFormula := by
  rintro ⟨v, hv⟩
  have ht := hv [(3, true)] (by simp [unsatFormula])
  have hf := hv [(3, false)] (by simp [unsatFormula])
  simp only [List.mem_singleton, Prod.mk.injEq] at ht hf
  obtain ⟨_, _, ⟨rfl, rfl⟩, ht⟩ := ht
  obtain ⟨_, _, ⟨rfl, rfl⟩, hf⟩ := hf
  simp_all

private theorem satDec_nil : satDec [] = false :=
  satDec_of_decodeCNF_eq_none rfl

private theorem satDec_lone_true : satDec [true] = false :=
  satDec_of_decodeCNF_eq_none rfl

/-- The reduction distinguishes satisfiable, empty, empty-clause, unsatisfiable, and malformed
SAT inputs. -/
example :
    ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
      graphColoringBZeroVPGDec (f (encodeCNF satFormula)) = true ∧
      graphColoringBZeroVPGDec (f (encodeCNF emptyFormula)) = true ∧
      graphColoringBZeroVPGDec (f (encodeCNF emptyClauseFormula)) = false ∧
      graphColoringBZeroVPGDec (f (encodeCNF unsatFormula)) = false ∧
      graphColoringBZeroVPGDec (f []) = false ∧
      graphColoringBZeroVPGDec (f [true]) = false := by
  obtain ⟨f, hf, hcorrect⟩ := satDec_polyManyOneRed_graphColoringBZeroVPG
  refine ⟨f, hf, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hcorrect]; exact (satDec_encodeCNF _).mpr satFormula_satisfiable
  · rw [← hcorrect]; exact (satDec_encodeCNF _).mpr emptyFormula_satisfiable
  · rw [← hcorrect]
    exact Bool.eq_false_iff.mpr (mt (satDec_encodeCNF _).mp emptyClauseFormula_unsatisfiable)
  · rw [← hcorrect]
    exact Bool.eq_false_iff.mpr (mt (satDec_encodeCNF _).mp unsatFormula_unsatisfiable)
  · rw [← hcorrect]; exact satDec_nil
  · rw [← hcorrect]; exact satDec_lone_true

end CSLibExtTest.Complexity.NPComplete.GraphColoringBZeroVPGHardness
