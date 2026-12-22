/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Coding.ListSizeBiasedCenters
import Mathlib.Data.Fin.VecNotation

/-! # Nonuniform received centers for a two-word code -/

namespace MathlibExt.Combinatorics.Coding.ListSizeBiasedCentersTests

open ListDecoding Finset
open scoped ENNReal

private abbrev Word := Fin 2 → Bool
private def zero : Word := ![false, false]
private def one : Word := ![false, true]
private def far : Word := ![true, true]
private def C : Finset Word := {zero, one}
private lemma hC : C.Nonempty := ⟨zero, by simp [C]⟩
private abbrev L (y : Word) (r : ℕ) := #{x ∈ C | hammingDist y x ≤ r}

-- At radius one there are six equally likely transmitted/received pairs. A uniform center
-- would have mass 1/4, but center 00 occurs in two pairs and center 11 in one.
example : L zero 1 = 2 ∧ L far 1 = 1 ∧
    (receivedCenter C hC 1 zero).toReal = 1 / 3 ∧ (receivedCenter C hC 1 far).toReal = 1 / 6 := by
  have h (y : Word) : (receivedCenter C hC 1 y).toReal = L y 1 / (6 : ℝ) := by
    rw [(receivedCenter_mass C hC 1).2, ENNReal.toReal_div, ENNReal.toReal_mul]
    simp only [ENNReal.toReal_natCast]
    have hv : (∑ j ∈ range (1 + 1), (2 : ℕ).choose j * (Fintype.card Bool - 1) ^ j) = 3 := by
      decide
    rw [hv, show C.card = 2 by decide]
    norm_num
  refine ⟨by decide, by decide, ?_, ?_⟩
  · rw [h, show L zero 1 = 2 by decide]; norm_num
  · rw [h, show L far 1 = 1 by decide]; norm_num

-- The zero-budget statement is false for uniform centers: at radius zero, two of the four
-- possible centers have empty lists, but the received word never has an empty list.
example : #{y : Word | L y 0 = 0} = 2 ∧
    ((receivedCenter C hC 0).toOuterMeasure {y | L y 0 = 0}).toReal = 0 := by
  refine ⟨by decide, le_antisymm ?_ ENNReal.toReal_nonneg⟩
  simpa only [zero_mul, Nat.cast_nonpos] using receivedCenter_small_list C hC 0 0 le_rfl

end MathlibExt.Combinatorics.Coding.ListSizeBiasedCentersTests
