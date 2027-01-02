/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ThreeColorabilityDiameterThreeHardness
import CSLibExt.Complexity.NPComplete.ThreeColorabilityDiameterThreeMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for the reduction to 3-COLORABILITY OF GRAPHS OF DIAMETER AT MOST 3

Together with membership in NP, the reduction gives NP-completeness. A satisfiable formula goes to
the encoding of a 3-colorable graph of diameter at most 3. Unsatisfiable formulas and bit strings
that encode no formula go to no-instances.
-/

namespace CSLibExtTest.Complexity.NPComplete.ThreeColorabilityDiameterThreeHardness

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete
open MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityDiameterThree

example : Cslib.Complexity.NPComplete threeColorabilityDiameterThreeDec :=
  ⟨threeColorabilityDiameterThree_mem_NP,
    Cslib.Complexity.NPHard.of_polyManyOneRed Cslib.Complexity.CookLevin.Hardness.satDec_npHard
      satDec_polyManyOneRed_threeColorabilityDiameterThree⟩

-- A formula that holds only when the second variable is true, and the formula with no clauses.
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    ∀ φ ∈ ([[[(0, true), (1, true)], [(0, false), (1, true)], [(1, true)]], []] : List CNF),
      ∃ i : ThreeColorabilityDiameterThreeInstance, bitDecode (f (encodeCNF φ)) = some i ∧ 0 < i.1 ∧
        (GraphColoring.Graph (withThreeColors i)).ediam ≤ 3 ∧
        (GraphColoring.Graph (withThreeColors i)).Colorable 3 := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_threeColorabilityDiameterThree
  refine ⟨f, hf, fun φ hφ => ?_⟩
  have hs : satDec (encodeCNF φ) = true :=
    (satDec_encodeCNF φ).mpr ⟨fun _ => true, by simp at hφ; rcases hφ with rfl | rfl <;> simp⟩
  rw [h, threeColorabilityDiameterThreeDec] at hs
  split at hs
  · rename_i i hi
    simp only [decide_eq_true_eq] at hs
    exact ⟨i, hi, hs.1.2.1, hs.1.2.2, hs.2⟩
  · exact absurd hs Bool.false_ne_true

-- Two opposite unit clauses, an empty clause, the empty string and a truncated clause count.
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    ∀ x ∈ [encodeCNF [[(0, true)], [(0, false)]], encodeCNF [[(0, true)], []], [], [true]],
      threeColorabilityDiameterThreeDec (f x) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_threeColorabilityDiameterThree
  refine ⟨f, hf, fun x hx => (h x).symm.trans ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · refine Bool.eq_false_iff.mpr fun hs => ?_
    obtain ⟨v, hv⟩ := (satDec_encodeCNF _).mp hs
    cases hv₀ : v 0 <;> simp [hv₀] at hv
  · refine Bool.eq_false_iff.mpr fun hs => ?_
    obtain ⟨v, hv⟩ := (satDec_encodeCNF _).mp hs
    simp at hv
  · exact satDec_of_decodeCNF_eq_none (by decide)
  · exact satDec_of_decodeCNF_eq_none (by decide)

end CSLibExtTest.Complexity.NPComplete.ThreeColorabilityDiameterThreeHardness
