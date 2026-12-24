/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Computability.Circuit.LocalOracleCircuits

/-!
# Tests for oracle circuits and local circuit classes

Gate counts, adaptivity along paths from the inputs, oracle formulas, and the membership of every
language in the class with one oracle gate per input length.
-/

namespace CSLibExtTest.Computability.Circuit.LocalOracleCircuits

open Cslib.Circuits Cslib.OracleCircuits

-- One oracle gate reading both inputs.
private def queryPair : Circuit signature 2 1 :=
  ⟨.gate .empty ⟨.inr 2, fun k => .input k⟩, fun _ => .gate 0⟩

example : queryPair.size = 1 := rfl

example : oracleGateCount queryPair = 1 := by
  rw [oracleGateCount_def]
  decide

example : adaptivity queryPair = 1 := by
  simp only [adaptivity_def, queryPair, oracleDepths_gate, oracleDepths_empty]
  decide

example : IsFormula queryPair := by
  simp only [isFormula_iff, uses_def]
  decide

-- The circuit asks the oracle about the input string.
example (O : List Bool → Bool) :
    queryPair.Computes (interpretation O) (single fun x => O (List.ofFn x)) := by
  intro x
  funext
  exact interpretation_inr O 2 _

-- An oracle gate without arguments feeds an oracle gate that also reads the input: the first gate
-- lies on no path from the input, so the adaptivity is one, not two.
private def constantQuery : Circuit signature 1 1 :=
  ⟨.gate (.gate .empty ⟨.inr 0, Fin.elim0⟩)
    ⟨.inr 2, fun k => if k = 0 then .gate 0 else .input 0⟩, fun _ => .gate 1⟩

example : oracleGateCount constantQuery = 2 := by
  rw [oracleGateCount_def]
  decide

example : adaptivity constantQuery = 1 := by
  simp only [adaptivity_def, constantQuery, oracleDepths_gate, oracleDepths_empty]
  decide

-- Two oracle gates in a row on the path from the input.
private def twoRounds : Circuit signature 1 1 :=
  ⟨.gate (.gate .empty ⟨.inr 1, fun _ => .input 0⟩) ⟨.inr 1, fun _ => .gate 0⟩, fun _ => .gate 1⟩

example : adaptivity twoRounds = 2 := by
  simp only [adaptivity_def, twoRounds, oracleDepths_gate, oracleDepths_empty]
  decide

-- A negation of a gate is not allowed in an oracle formula.
private def negatedQuery : Circuit signature 1 1 :=
  ⟨.gate (.gate .empty ⟨.inr 1, fun _ => .input 0⟩) ⟨.inl .not, fun _ => .gate 0⟩,
    fun _ => .gate 1⟩

example : ¬ IsFormula negatedQuery := by
  simp only [isFormula_iff, uses_def]
  decide

-- A gate used twice is not allowed in an oracle formula.
private def sharedQuery : Circuit signature 1 1 :=
  ⟨.gate (.gate .empty ⟨.inr 1, fun _ => .input 0⟩) ⟨.inl .and, fun _ => .gate 0⟩,
    fun _ => .gate 1⟩

example : ¬ IsFormula sharedQuery := by
  simp only [isFormula_iff, uses_def]
  decide

-- A constant gate is not allowed in an oracle formula: `x ∧ 1` is not one.
private def andTrue : Circuit signature 1 1 :=
  ⟨.gate (.gate .empty ⟨.inl (.const true), Fin.elim0⟩)
    ⟨.inl .and, fun k => if k = 0 then .input 0 else .gate 0⟩, fun _ => .gate 1⟩

example : ¬ IsFormula andTrue := by
  simp only [isFormula_iff, uses_def]
  decide

-- Nor is the constant `1` alone.
private def constantTrue : Circuit signature 0 1 :=
  ⟨.gate .empty ⟨.inl (.const true), Fin.elim0⟩, fun _ => .gate 0⟩

example : constantTrue ∉ oracleCircuitClasses.2 0 := by
  simp only [mem_oracleCircuitClasses_snd_iff, isFormula_iff, uses_def]
  decide

-- Inputs may be read several times, and a negated input may feed an oracle gate.
private def negatedInputQuery : Circuit signature 1 1 :=
  ⟨.gate (.gate .empty ⟨.inl .not, fun _ => .input 0⟩)
    ⟨.inr 2, fun k => if k = 0 then .gate 0 else .input 0⟩, fun _ => .gate 1⟩

example : negatedInputQuery ∈ oracleCircuitClasses.2 1 := by
  simp only [mem_oracleCircuitClasses_snd_iff, isFormula_iff, uses_def]
  decide

-- Every language lies in the class with one gate, one oracle gate of fan-in `N` and adaptivity one:
-- take the language itself as the oracle.
example (L : List Bool → Bool) :
    L ∈ oracleCircuitClasses.1 (fun _ => 1) id (fun _ => 1) (fun _ => 1) := by
  refine (mem_oracleCircuitClasses_fst_iff _ _ _ _ L).2
    ⟨L, fun N => ⟨⟨.gate .empty ⟨.inr N, fun k => .input k⟩, fun _ => .gate 0⟩, le_rfl, ?_, ?_, ?_,
      fun x => funext fun _ => interpretation_inr L N _⟩⟩
  · rw [oracleGateCount_def]
    exact (Finset.card_filter_le _ _).trans (by simp)
  · rw [oracleFanInAtMost_iff]
    intro j m h
    rw [Fin.fin_one_eq_zero j] at h
    simp only [Program.lines] at h
    cases h
    exact le_rfl
  · simp only [adaptivity_def, oracleDepths_gate, oracleDepths_empty]
    show (Finset.univ.sup fun _ => (0 : WithBot ℕ)) + 1 ≤ 1
    calc (Finset.univ.sup fun _ => (0 : WithBot ℕ)) + 1 ≤ 0 + 1 := by
          gcongr
          exact Finset.sup_le fun _ _ => le_rfl
      _ = 1 := zero_add 1

end CSLibExtTest.Computability.Circuit.LocalOracleCircuits
