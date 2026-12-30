/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.ThreeColorabilityLinearDominoMaxDegreeFourHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for SAT to 3-COLORABILITY OF LINEAR DOMINO GRAPHS OF MAXIMUM DEGREE 4

One polynomial-time map sends a satisfiable formula to a 3-colorable graph in the class, and both
an unsatisfiable formula and an input that encodes no formula to no-instances.
-/

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityLinearDominoMaxDegreeFour

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    threeColorabilityLinearDominoMaxDegreeFourDec (f (encodeCNF [[(0, true), (1, false)]])) = true ∧
    threeColorabilityLinearDominoMaxDegreeFourDec
      (f (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
    threeColorabilityLinearDominoMaxDegreeFourDec (f [true]) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_threeColorabilityLinearDominoMaxDegreeFour
  refine ⟨f, hf, ?_⟩
  simp only [← h]
  refine ⟨(satDec_encodeCNF _).mpr ⟨fun _ => true, by simp⟩, ?_,
    satDec_of_decodeCNF_eq_none (by decide)⟩
  apply Bool.eq_false_iff.mpr
  intro he
  obtain ⟨v, hv⟩ := (satDec_encodeCNF _).mp he
  simp at hv
