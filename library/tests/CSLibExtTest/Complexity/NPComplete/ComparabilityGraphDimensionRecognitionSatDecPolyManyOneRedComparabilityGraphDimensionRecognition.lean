/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ComparabilityGraphDimensionRecognitionSatDecPolyManyOneRedComparabilityGraphDimensionRecognition
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for the comparability graph dimension reduction

The reduction preserves acceptance of a satisfiable formula and rejection of a contradiction
and of an undecodable input, for both dimension three and dimension four.
-/

namespace CSLibExtTest.Complexity.NPComplete
namespace
  ComparabilityGraphDimensionRecognitionSatDecPolyManyOneRedComparabilityGraphDimensionRecognition

open MetaMathlibExt.Complexity.NPComplete.ComparabilityGraphDimensionRecognition

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary

private def satisfiableFormula : CNF := [[(0, true), (1, false)], [(1, true)]]

private def contradictoryFormula : CNF := [[(0, true)], [(0, false)]]

private theorem accepts_formula : satDec (encodeCNF satisfiableFormula) = true := by
  apply (satDec_encodeCNF _).mpr
  refine ⟨fun _ => true, fun C hC => ?_⟩
  simp only [satisfiableFormula, List.mem_cons, List.not_mem_nil, or_false] at hC
  rcases hC with rfl | rfl
  · exact ⟨0, true, by simp, rfl⟩
  · exact ⟨1, true, by simp, rfl⟩

private theorem rejects_formula : satDec (encodeCNF contradictoryFormula) = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨v, hv⟩ := (satDec_encodeCNF _).mp h
  have value (p : Bool) (hmem : [(0, p)] ∈ contradictoryFormula) : v 0 = p := by
    obtain ⟨x, b, hx, he⟩ := hv _ hmem
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp hx)
    exact he
  have hp := value true (by simp [contradictoryFormula])
  have hn := value false (by simp [contradictoryFormula])
  exact Bool.noConfusion (hp.symm.trans hn)

private theorem distinguishes_inputs (d : ℕ) (hd : 3 ≤ d) :
    ∃ f : List Bool → List Bool,
      comparabilityGraphDimensionRecognitionDec d (f (encodeCNF satisfiableFormula)) = true ∧
      comparabilityGraphDimensionRecognitionDec d (f (encodeCNF contradictoryFormula)) = false ∧
      comparabilityGraphDimensionRecognitionDec d (f [true]) = false := by
  obtain ⟨f, _, hf⟩ := satDec_polyManyOneRed_comparabilityGraphDimensionRecognition d hd
  exact ⟨f, (hf _).symm.trans accepts_formula, (hf _).symm.trans rejects_formula,
    (hf _).symm.trans (satDec_of_decodeCNF_eq_none rfl)⟩

example : ∃ f : List Bool → List Bool,
    comparabilityGraphDimensionRecognitionDec 3 (f (encodeCNF satisfiableFormula)) = true ∧
    comparabilityGraphDimensionRecognitionDec 3 (f (encodeCNF contradictoryFormula)) = false ∧
    comparabilityGraphDimensionRecognitionDec 3 (f [true]) = false :=
  distinguishes_inputs 3 (by decide)

example : ∃ f : List Bool → List Bool,
    comparabilityGraphDimensionRecognitionDec 4 (f (encodeCNF satisfiableFormula)) = true ∧
    comparabilityGraphDimensionRecognitionDec 4 (f (encodeCNF contradictoryFormula)) = false ∧
    comparabilityGraphDimensionRecognitionDec 4 (f [true]) = false :=
  distinguishes_inputs 4 (by decide)

end ComparabilityGraphDimensionRecognitionSatDecPolyManyOneRedComparabilityGraphDimensionRecognition
end CSLibExtTest.Complexity.NPComplete
