/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.SequencingWithDeadlinesAndEqualSetUpTimesHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests of the reduction from SAT to sequencing with deadlines and equal set-up times
-/

namespace MetaMathlibExt.Complexity.NPComplete.SequencingWithDeadlinesAndEqualSetUpTimes

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary

-- The reduction transfers the NP-hardness of SAT.
example : Cslib.Complexity.NPHard sequencingWithDeadlinesAndEqualSetUpTimesDec :=
  .of_polyManyOneRed Cslib.Complexity.CookLevin.Hardness.satDec_npHard
    satDec_polyManyOneRed_sequencingWithDeadlinesAndEqualSetUpTimes

-- One polynomial-time map gives yes-instances for the empty formula and for a unit clause, and
-- no-instances for the empty clause, for two opposing unit clauses and for a bit string that
-- encodes no formula.
example : ∃ f : List Bool → List Bool, ComplexityTheory.IsPolyTime f ∧
    sequencingWithDeadlinesAndEqualSetUpTimesDec (f (encodeCNF [])) = true ∧
    sequencingWithDeadlinesAndEqualSetUpTimesDec (f (encodeCNF [[(0, true)]])) = true ∧
    sequencingWithDeadlinesAndEqualSetUpTimesDec (f (encodeCNF [[]])) = false ∧
    sequencingWithDeadlinesAndEqualSetUpTimesDec
      (f (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
    sequencingWithDeadlinesAndEqualSetUpTimesDec (f [true]) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_sequencingWithDeadlinesAndEqualSetUpTimes
  refine ⟨f, hf, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [← h]
  · exact (satDec_encodeCNF _).mpr ⟨fun _ => true, by simp⟩
  · exact (satDec_encodeCNF _).mpr ⟨fun _ => true, by simp⟩
  · rw [Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    simpa using hv [] (by simp)
  · rw [Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    have h₁ := hv [(0, true)] (by simp)
    have h₂ := hv [(0, false)] (by simp)
    simp_all
  · have hbad : [true] ∉ SATLang := by
      rintro ⟨φ, he, -⟩
      have hd := decodeCNF_encodeCNF φ
      rw [he, show decodeCNF [true] = none from rfl] at hd
      contradiction
    simp [satDec, hbad]

end MetaMathlibExt.Complexity.NPComplete.SequencingWithDeadlinesAndEqualSetUpTimes
