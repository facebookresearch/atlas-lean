/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Coding.CycleShannonBoundsIttyRosinCarstensenReichman2026LowerBound
import Mathlib.Tactic.NormNum

/-!
# A strict improvement over the Polak–Schrijver rate

The tenth-root bound strictly exceeds the earlier fifth-root bound from 367 words, and the
tenth-power code has more than `367 ^ 2` words.

Source: Itty--Rosin--Carstensen--Reichman, arXiv:2607.21517, exact tenth-root rate.
-/

namespace MathlibExtTest.Combinatorics.Coding
namespace CycleShannonBoundsIttyRosinCarstensenReichman2026LowerBound

open MathlibExt.Combinatorics.Coding.CycleGraphCode
open MathlibExt.Combinatorics.Coding.CycleShannonBoundsWanted

example : ENNReal.rpow 367 ((5 : ℝ)⁻¹) < shannonCapacityCycle 7 := by
  refine lt_of_lt_of_le ?_ ittyRosinCarstensenReichman2026LowerBound
  apply (ENNReal.rpow_lt_rpow_iff (by norm_num : (0 : ℝ) < 10)).mp
  change ((367 : ENNReal) ^ ((5 : ℝ)⁻¹)) ^ (10 : ℝ) <
    ((134753 : ENNReal) ^ ((10 : ℝ)⁻¹)) ^ (10 : ℝ)
  rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
  norm_num

example : ∃ A : Finset (Fin 10 → ZMod 7), IsCycleCode 7 A ∧ 367 ^ 2 < A.card := by
  obtain ⟨A, hA, hcard⟩ := ittyRosinCarstensenReichman2026Construction
  exact ⟨A, hA, by rw [hcard]; decide⟩

end CycleShannonBoundsIttyRosinCarstensenReichman2026LowerBound
end MathlibExtTest.Combinatorics.Coding
