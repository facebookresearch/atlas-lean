/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.AnotherThreeColoringCol3DecPolyManyOneRedAnotherThreeColoring
import CSLibExt.Computability.Complexity.Karp.ColorComplete
import CSLibExt.Computability.Complexity.Basic

open Cslib.Complexity Cslib.Complexity.Karp
open MetaMathlibExt.Complexity.NPComplete.AnotherThreeColoring

example : NPHard anotherThreeColoringDec :=
  NPHard.of_polyManyOneRed col3Dec_npHard col3Dec_polyManyOneRed_anotherThreeColoring

example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    anotherThreeColoringDec (f (encodeE 3 [(0, 1), (1, 2), (2, 0)])) = true ∧
    anotherThreeColoringDec (f noCol) = false ∧
    anotherThreeColoringDec (f (encodeE 2 [(0, 2)])) = false := by
  obtain ⟨f, hf, h⟩ := col3Dec_polyManyOneRed_anotherThreeColoring
  refine ⟨f, hf, ?_, (h _).symm.trans col3Dec_noCol, ?_⟩
  · rw [← h, col3Dec_encodeE_eq_true, colorable_iff_exists_colProper (by decide)]
    exact ⟨by decide, fun i => Fin.ofNat 3 i, by unfold ColProper; decide⟩
  · rw [← h, Bool.eq_false_iff, ne_eq, col3Dec_encodeE_eq_true]
    exact fun hc => (by decide : ¬ (2 < (2 : ℕ))) (hc.1 (0, 2) (by simp)).2
