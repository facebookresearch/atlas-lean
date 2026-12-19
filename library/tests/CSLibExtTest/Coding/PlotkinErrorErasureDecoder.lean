/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.PlotkinErrorErasureDecoder
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.VecNotation

/-! # Mixed errors, erasures, and a tie at the Plotkin radius -/

namespace Cslib.CodingTheory.PlotkinDecoderTests

open PlotkinDecoder Finset

private abbrev F := ZMod 2
private abbrev Word := Fin 8 → F
private abbrev Obs := Fin 8 → Option F
private def C : Set Word := {0, 1}

-- Both constituents are binary repetition codes of length eight. Ties go to zero.
private def U (z : Obs) : Word := if charge z (1 : Word) < 8 then 1 else 0
private def V (y : Word) : Word := U (fun i ↦ some (y i))

private lemma complementary (z : Obs) : charge z (0 : Word) + charge z (1 : Word) = 16 := by
  calc _ = ∑ _ : Fin 8, 2 := by
         simp only [charge, card_filter, mul_sum, ← sum_add_distrib, Pi.zero_apply, Pi.one_apply]
         apply sum_congr rfl
         intro i _
         exact (show ∀ b : Option F,
           (2 * (if b.isSome ∧ b ≠ some 0 then 1 else 0) + (if b = none then 1 else 0)) +
           (2 * (if b.isSome ∧ b ≠ some 1 then 1 else 0) + (if b = none then 1 else 0)) = 2
           by decide) (z i)
       _ = 16 := by simp

private lemma U_correct (u : Word) (hu : u ∈ C) (z : Obs) (h : charge z u < 8) : U z = u := by
  obtain rfl | rfl : u = 0 ∨ u = 1 := by simpa [C] using hu
  · have := complementary z
    simp [U, show ¬charge z (1 : Word) < 8 by omega]
  · simp [U, h]

private lemma V_correct (v : Word) (hv : v ∈ C) (y : Word) (h : 2 * hammingDist y v < 8) :
    V y = v := U_correct v hv _ (by simpa [charge, hammingDist] using h)

private def y₁ : Word := ![0, 0, 1, 1, 1, 1, 1, 1]
private def y₂ : Word := ![1, 0, 0, 0, 0, 0, 0, 0]

-- Transmit (1,1), hence halves (1,0). The two errors in the first column agree after correction
-- but are wrong; the one error in the next column gives an erasure. The charge is exactly three.
example : let z := agreement y₁ (y₂ - (1 : Word))
    z 0 = some 0 ∧ z 1 = none ∧ charge z (1 : Word) = 3 ∧ decode U V y₁ y₂ = (1, 1) := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  exact decode_correct C C (d₁ := 8) (d₂ := 8) U V U_correct V_correct (by simp [C])
    (by simp [C]) (by decide)

-- Both (0,0) and (0,1) are four errors away from this received pair. At 2E=8 no choice can
-- recover both: our valid constituent decoder breaks the difference-word tie in favor of zero.
private def tie : Word := ![1, 1, 1, 1, 0, 0, 0, 0]

example : 2 * (hammingDist (0 : Word) 0 + hammingDist tie (0 + (1 : Word))) = min (2 * 8) 8 ∧
    hammingDist tie (0 : Word) = 4 ∧ decode U V 0 tie = (0, 0) ∧ decode U V 0 tie ≠ (0, 1) := by
  decide

end Cslib.CodingTheory.PlotkinDecoderTests
