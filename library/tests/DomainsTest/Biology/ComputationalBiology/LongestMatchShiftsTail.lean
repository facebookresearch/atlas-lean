/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.ComputationalBiology.LongestMatchShiftsTail

/-! # Tests for exact matches with shifts -/

open MeasureTheory
open WantedExt.Biology.ComputationalBiology.LongestMatchShiftsWanted
open WantedExt.Biology.ComputationalBiology.SequenceComparisonShared (IIDLetters)

-- The words (1, 2) and (2, 3) share one letter, at different positions.
example : longestMatch id Nat.succ 2 = 1 := by
  let S := {m | ∃ i j, i + m ≤ 2 ∧ j + m ≤ 2 ∧ MatchAt id Nat.succ i j m}
  have h : 1 ∈ S := ⟨1, 0, by decide, by decide, fun k _ _ => by simp [Nat.add_comm]⟩
  have hb : 1 ∈ upperBounds S := by
    rintro m ⟨i, j, hi, hj, heq⟩
    by_contra! hm
    have hfirst : i + 1 = j + 1 + 1 := heq 1 le_rfl (by omega)
    omega
  exact le_antisymm (csSup_le ⟨1, h⟩ hb) (le_csSup ⟨1, hb⟩ h)

-- The centring term vanishes at n = 1.
example {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [Countable α]
    [MeasurableSingletonClass α] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : ℕ ⊕ ℕ → Ω → α) (hZ : IIDLetters P Z)
    (hp₀ : 0 < matchProb P Z) (hp₁ : matchProb P Z < 1) :
    P.real {ω | 1 ≤ M Z 1 ω} ≤ matchProb P Z := by
  simpa using prob_longestMatch_sub_ge_le P Z hZ hp₀ hp₁ 1 1 le_rfl
