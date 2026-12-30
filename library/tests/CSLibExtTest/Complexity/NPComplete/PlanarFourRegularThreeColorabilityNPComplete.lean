/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PlanarFourRegularThreeColorabilityNPComplete
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness
import CSLibExt.Computability.Complexity.DenseToBinary
import CSLibExt.Computability.Complexity.Karp.ColorComplete
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# PLANAR 4-REGULAR GRAPH 3-COLORABILITY is NP-complete: tests

The tests use the two parts of the theorem on the same language of bit strings, and run its
reductions from SAT and from 3-colorability on accepted and rejected inputs.
-/

namespace CSLibExtTest.Complexity.NPComplete.PlanarFourRegularThreeColorability

open MetaMathlibExt.Complexity.NPComplete.PlanarFourRegularThreeColorability
open Cslib.CookLevin Cslib.Complexity Cslib.Complexity.Karp Cslib.Complexity.DenseSAT.ToBinary

-- Membership in NP and NP-hardness hold for the same decision problem.
example : NPComplete planarFourRegularThreeColorabilityDec :=
  planarFourRegularThreeColorability_npComplete

-- One polynomial-time map accepts the empty conjunction, rejects a single empty clause and rejects
-- a truncated length prefix.
example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    planarFourRegularThreeColorabilityDec (f (encodeCNF [])) = true ∧
    planarFourRegularThreeColorabilityDec (f (encodeCNF [[]])) = false ∧
    planarFourRegularThreeColorabilityDec (f [true]) = false := by
  obtain ⟨f, hp, hf⟩ := planarFourRegularThreeColorability_npComplete.2 _
    SatVerifier.Machine.satDec_mem_NP
  refine ⟨f, hp, ?_⟩
  rw [← hf, ← hf, ← hf, satDec_encodeCNF, Bool.eq_false_iff]
  refine ⟨⟨fun _ => false, by simp⟩, fun h => ?_, satDec_of_decodeCNF_eq_none rfl⟩
  have := (satDec_encodeCNF [[]]).mp h
  simp [CNFSat] at this

-- One polynomial-time map from 3-colorability accepts the triangle and rejects the complete graph
-- on four vertices, although neither of the two graphs is 4-regular.
example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    planarFourRegularThreeColorabilityDec (f (encodeE 3 [(0, 1), (1, 2), (0, 2)])) = true ∧
    planarFourRegularThreeColorabilityDec
      (f (encodeE 4 [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)])) = false := by
  obtain ⟨f, hp, hf⟩ := planarFourRegularThreeColorability_npComplete.2 _ col3Dec_mem_NP
  refine ⟨f, hp, ?_⟩
  rw [← hf, ← hf, col3Dec_encodeE_eq_true, Bool.eq_false_iff, ne_eq, col3Dec_encodeE_eq_true,
    colorable_iff_exists_colProper (by decide), colorable_iff_exists_colProper (by decide)]
  refine ⟨⟨by decide, fun v => if v = 0 then 0 else if v = 1 then 1 else 2, ?_⟩, ?_⟩
  · unfold ColProper
    decide
  · rintro ⟨-, c, hc⟩
    have key : ∀ x y z t : Fin 3, x ≠ y → x ≠ z → x ≠ t → y ≠ z → y ≠ t → z = t := by decide
    exact hc (2, 3) (by decide) (key _ _ _ _ (hc (0, 1) (by decide)) (hc (0, 2) (by decide))
      (hc (0, 3) (by decide)) (hc (1, 2) (by decide)) (hc (1, 3) (by decide)))

end CSLibExtTest.Complexity.NPComplete.PlanarFourRegularThreeColorability
