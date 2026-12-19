/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.DominatingSetCoTrapezoidGraphs
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for domination on co-trapezoid graphs

Check the boundary of the size restriction and the reduction on the empty formula, a formula
with an empty clause, and a malformed SAT word.
-/

open MetaMathlibExt.Complexity.NPComplete
open MetaMathlibExt.Complexity.NPComplete.DominatingSetCoTrapezoidGraphs
open MetaMathlibExt.BitstringEncoding Cslib.CookLevin

example : dominatingSetCoTrapezoidGraphsDec [] = false := rfl

example : dominatingSetCoTrapezoidGraphsDec
    (bitEncode ((1, [], 0) : DominatingSet.DominatingSetInstance)) = false := by
  classical
  simp [dominatingSetCoTrapezoidGraphsDec, WellFormed]

example : dominatingSetCoTrapezoidGraphsDec
    (bitEncode ((1, [], 1) : DominatingSet.DominatingSetInstance)) = true := by
  classical
  simp only [dominatingSetCoTrapezoidGraphsDec, bitDecode_bitEncode, decide_eq_true_eq]
  constructor
  · refine ⟨by simp [DominatingSet.WellFormed], ?_, by decide, by decide⟩
    refine ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, by simp, ?_⟩
    exact fun u v h => (h (Subsingleton.elim u v)).elim
  · exact ⟨Finset.univ, by simp, fun v => Or.inl (Finset.mem_univ v)⟩

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    dominatingSetCoTrapezoidGraphsDec (f (encodeCNF [])) = true ∧
    dominatingSetCoTrapezoidGraphsDec (f (encodeCNF [[]])) = false ∧
    dominatingSetCoTrapezoidGraphsDec (f []) = false := by
  obtain ⟨f, hf, he⟩ := satDec_polyManyOneRed_dominatingSetCoTrapezoidGraphs
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← he, Cslib.Complexity.DenseSAT.ToBinary.satDec_encodeCNF]
    exact ⟨fun _ => false, by simp⟩
  · rw [← he, ← Bool.not_eq_true, Cslib.Complexity.DenseSAT.ToBinary.satDec_encodeCNF]
    rintro ⟨v, hv⟩
    simpa using hv [] (by simp)
  · rw [← he]
    exact Cslib.Complexity.DenseSAT.ToBinary.satDec_of_decodeCNF_eq_none rfl
