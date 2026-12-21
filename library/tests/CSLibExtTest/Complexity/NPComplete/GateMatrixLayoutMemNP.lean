/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.GateMatrixLayoutMemNP
import Mathlib.Logic.Equiv.Basic

/-!
# Gate matrix layout certificate tests

With rows `101` and `010` only one track is available. The middle gate must move out of
the first net's interval. The verifier from NP membership accepts some short witness for
this layout and none for a truncated input.
-/

namespace CSLibExtTest.Complexity.NPComplete.GateMatrixLayoutMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.GateMatrixLayout

private def sample : GateMatrixLayoutInstance :=
  ([[true, false, true], [false, true, false]], 1)

example : (Finset.univ.filter fun r =>
    Covers sample (Equiv.refl _) r ⟨1, by decide⟩).card = 2 := by decide

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w, List.length w ≤ p.eval (bitEncode sample).length ∧ R (bitEncode sample, w) = true) ∧
    ¬ ∃ w, List.length w ≤ p.eval 1 ∧ R ([true], w) = true := by
  obtain ⟨p, R, hp, h⟩ := gateMatrixLayout_mem_NP
  refine ⟨p, R, hp, (h _).mp ?_, fun bad => ?_⟩
  · simp only [gateMatrixLayoutDec, bitDecode_bitEncode, decide_eq_true_eq]
    exact ⟨by unfold WellFormed; decide,
      Equiv.swap ⟨1, by decide⟩ ⟨2, by decide⟩, by decide⟩
  · have ha := (h [true]).mpr bad
    have hd : bitDecode (α := GateMatrixLayoutInstance) [true] = none := rfl
    simp [gateMatrixLayoutDec, hd] at ha

end CSLibExtTest.Complexity.NPComplete.GateMatrixLayoutMemNP
