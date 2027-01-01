/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.SimultaneousDivisibilityOfLinearPolynomialsFixedNSimultaneousDivisibilityFixedNMemNP

/-! # Tests for fixed simultaneous divisibility -/

open MetaMathlibExt.Complexity.NPComplete.SimultaneousDivisibilityOfLinearPolynomialsFixedN

open MetaMathlibExt BitstringEncoding ComplexityTheory

private def sample (b : ℕ) : SimultaneousDivisibilityInstance :=
  (1, List.replicate 5 ([1, 1], [b, 1]))

-- The assignment x = 1 gives 2 ∣ 4 in each row.
private lemma yes : simultaneousDivisibilityFixedNDec 5 (bitEncode (sample 3)) := by
  classical
  simp only [simultaneousDivisibilityFixedNDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨?_, fun _ => 1, fun _ => Nat.zero_lt_one, ?_⟩
  · simp [WellFormed, sample]
  · simp [sample, linearValue]
    decide

-- With the smaller constant the two values are consecutive.
private lemma no : ¬ simultaneousDivisibilityFixedNDec 5 (bitEncode (sample 2)) := by
  classical
  simp only [simultaneousDivisibilityFixedNDec, bitDecode_bitEncode, decide_eq_true_eq, sample]
  rintro ⟨_, x, hx, hd⟩
  have h := hd ([1, 1], [2, 1]) (by simp)
  simp [linearValue] at h
  have hp := hx (0 : Fin 1)
  have ht : 1 + x 0 ∣ 1 := by
    rw [← Nat.dvd_add_right (dvd_refl (1 + x 0))]
    rwa [show 1 + x 0 + 1 = 2 + x 0 by omega]
  have := Nat.le_of_dvd Nat.zero_lt_one ht
  omega

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool), IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode (sample 3)).length ∧
      R (bitEncode (sample 3), w)) ∧
    ∀ w : List Bool, w.length ≤ p.eval (bitEncode (sample 2)).length →
      ¬ R (bitEncode (sample 2), w) := by
  obtain ⟨p, R, ht, h⟩ := simultaneousDivisibilityFixedN_mem_NP 5 le_rfl
  exact ⟨p, R, ht, (h _).mp yes, fun w hw hr => no ((h _).mpr ⟨w, hw, hr⟩)⟩

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool), IsPolyTime R ∧
    ∀ w : List Bool, w.length ≤ p.eval (bitEncode (sample 3)).length →
      ¬ R (bitEncode (sample 3), w) := by
  obtain ⟨p, R, ht, h⟩ := simultaneousDivisibilityFixedN_mem_NP 6 (by decide)
  refine ⟨p, R, ht, fun w hw hr => ?_⟩
  have ha := (h _).mpr ⟨w, hw, hr⟩
  simp [simultaneousDivisibilityFixedNDec, bitDecode_bitEncode, WellFormed, sample] at ha
