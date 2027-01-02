/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.PositionalSequencingByHybridization
import CSLibExt.Computability.Complexity.Consequences

/-!
# Tests for positional sequencing by hybridization

The examples distinguish a feasible spectrum with repeated reads from the same spectrum
with incompatible allowed positions. The final example derives a criterion for `P = NP`.
-/

namespace CSLibExtTest.Complexity.NPComplete.PositionalSequencingByHybridization

open MetaMathlibExt.Complexity.NPComplete.PositionalSequencingByHybridization
open MetaMathlibExt.BitstringEncoding (bitEncode bitDecode_bitEncode)
open Cslib.Bioinformatics.Assembly.DeBruijn (kmers)

private abbrev repeatedReads : PositionalSequencingByHybridizationInstance :=
  (2, [([0, 1], [0, 2]), ([1, 0], [1]), ([0, 1], [0, 2])])

private abbrev conflictingPositions : PositionalSequencingByHybridizationInstance :=
  (2, [([0, 1], [0, 1]), ([1, 0], [1]), ([0, 1], [0, 1])])

example : positionalSequencingByHybridizationDec (bitEncode repeatedReads) = true := by
  have hw : WellFormed repeatedReads := by
    unfold WellFormed
    decide
  have hf : PositionalSequencingByHybridizationFeasible repeatedReads :=
    ⟨[0, 1, 0, 1], by decide, by decide, by decide⟩
  simp [positionalSequencingByHybridizationDec, bitDecode_bitEncode, hw, hf]

example : WellFormed conflictingPositions ∧
    positionalSequencingByHybridizationDec (bitEncode conflictingPositions) = false := by
  have hw : WellFormed conflictingPositions := by
    unfold WellFormed
    decide
  have hf : ¬ PositionalSequencingByHybridizationFeasible conflictingPositions := by
    rintro ⟨s, _, hs, hpos⟩
    have hn := hs.length_eq
    change (kmers 2 s).length = 3 at hn
    simp only [kmers, List.length_map, List.length_range] at hn
    have hm : (s.drop 2).take 2 ∈ kmers 2 s := by
      exact List.mem_map.mpr ⟨2, List.mem_range.mpr (by omega), rfl⟩
    have h := hs.mem_iff.mp hm
    have he : (s.drop 2).take 2 = [0, 1] ∨ (s.drop 2).take 2 = [1, 0] := by
      simp at h
      rcases h with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact Or.inl h
    rcases he with he | he
    · have := hpos 2 (by change 2 < s.length + 1 - 2; omega) ([0, 1], [0, 1])
        (by decide) he.symm
      simp at this
    · have := hpos 2 (by change 2 < s.length + 1 - 2; omega) ([1, 0], [1])
        (by decide) he.symm
      simp at this
  exact ⟨hw, by simp [positionalSequencingByHybridizationDec, bitDecode_bitEncode, hf]⟩

example :
    positionalSequencingByHybridizationDec ∈ MetaMathlibExt.ComplexityTheory.P ↔
      MetaMathlibExt.ComplexityTheory.P = MetaMathlibExt.ComplexityTheory.NP :=
  Cslib.Complexity.NPComplete.mem_P_iff_P_eq_NP positionalSequencingByHybridization_npComplete

end CSLibExtTest.Complexity.NPComplete.PositionalSequencingByHybridization
