/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PartitionCongruences.ElevenCurve

/-!
# The reversed Fourier pivots of poles five and six
-/

open MathlibExt.PartitionCongruences MathlibExt.PartitionCongruences.Eleven PowerSeries

example (S : Subring ℂ) (hs : (3000 : ℂ)⁻¹ ∈ S) :
    Pivot S 4 sixthSeries ∧ Pivot S 5 (X ^ 5 * etaUnit 11 ^ 12) := by
  obtain ⟨_, _, _, _, _, _, _, h⟩ := Eleven.basis S hs
  exact ⟨h.pivot, (parameter S).pivot⟩

example : ∃ x y : ℂ⟦X⟧, equation x y = 0 ∧ Pivot ⊤ 1 x ∧ Pivot ⊤ 2 y := by
  obtain ⟨x, y, _, h, hx, hy, _, _⟩ := Eleven.basis ⊤ (by simp)
  exact ⟨x, y, h, hx.pivot, hy.pivot⟩
