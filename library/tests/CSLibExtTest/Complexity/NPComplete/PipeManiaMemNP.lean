/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.PipeManiaMemNP
import Mathlib.Tactic.IntervalCases

namespace MetaMathlibExt.Complexity.NPComplete.PipeMania

/-- Membership concerns the decision problem on raw bit strings. -/
example : pipeManiaDec ∈ ComplexityTheory.NP := pipeMania_mem_NP

/-- Looking up a tile at a binary index, with a default outside the board, is polynomial. -/
example : Cslib.Complexity.PolynomialEncoding.PolyRaw
    (fun p : List (ℕ × ℕ) × ℕ => p.1.getD p.2 (0, 0)) :=
  polyRaw_getD .fst .snd _

/-- A perpendicular second visit may be the last tile, even with no fourth neighbor. -/
example : Route ([[true, false, true], [true, false, false], [true, false, false]], (0, 1, 2), 5)
    [(1, 1), (2, 1), (2, 2), (1, 2), (1, 1)] := by
  unfold Route
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold IsFree rows cols source
    decide
  · intro _
    unfold Toward tile source outlet
    decide
  · intro k hk
    change k < 5 at hk
    interval_cases k
    · exact ⟨2, by decide, by unfold Toward tile source; decide⟩
    · exact ⟨2, by decide, by unfold Toward tile source; decide⟩
    · exact ⟨1, by decide, by unfold Toward tile source; decide⟩
    · exact ⟨0, by decide, by unfold Toward tile source; decide⟩
    · exact ⟨3, by decide, by unfold Toward tile source; decide⟩
  · intro k hk
    change k < 4 at hk
    interval_cases k <;> unfold tile source <;> decide
  · decide
  · intro k hk j hj h1
    change k ≤ 5 at hk
    interval_cases k <;> interval_cases j <;> unfold Straight tile source target <;> decide

end MetaMathlibExt.Complexity.NPComplete.PipeMania
