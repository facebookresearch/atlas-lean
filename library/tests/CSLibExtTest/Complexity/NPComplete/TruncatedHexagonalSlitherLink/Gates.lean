/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.TruncatedHexagonalSlitherLink.Gates

/-!
# Tests of the crossing tile
-/

namespace MetaMathlibExt.Complexity.NPComplete.TruncatedHexagonalSlitherLink

/-- Two ones can cross at a non-incidence. -/
example : ∃ d : BitsAt, Fits d (crossing false) ∧ d 2 8 = 1 ∧ d 14 8 = 1 := by
  obtain ⟨d, h, _, _, hl, hr⟩ := crossing_complete false true true true rfl
  exact ⟨d, h, Fin.ext hl, Fin.ext hr⟩

/-- A second hit is impossible, not an addition modulo two. -/
example (d : BitsAt) (hl : d 6 0 = 1) (hr : d 10 0 = 1) : ¬Fits d (crossing true) := by
  intro h
  have he := (crossing_sound h).2
  simp [hl, hr] at he
  omega

end MetaMathlibExt.Complexity.NPComplete.TruncatedHexagonalSlitherLink
