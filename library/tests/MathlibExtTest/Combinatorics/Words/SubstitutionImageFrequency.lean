/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Tactic.NormNum
import MathlibExt.Combinatorics.Words.SubstitutionImageFrequency

/-! # Tests for letter frequencies of a substitution image -/

namespace MetaMathlibExt.SubstitutionImageFrequencyTest

open Filter Topology

-- `ab` repeated for `d = 2`, and `aab` repeated for `d = 3`.
private def blockWord (d n : ℕ) : Bool := decide ((n + 1) % d ≠ 0)

private theorem block_counts (d n : ℕ) :
    letterCount (blockWord d) false n = n / d ∧
      letterCount (blockWord d) true n + n / d = n := by
  induction n with
  | zero => simp [letterCount_zero]
  | succ n ih =>
    rw [letterCount_succ, letterCount_succ, ih.1, Nat.succ_div]
    by_cases h : d ∣ n + 1
    · have hletter : blockWord d n = false := by simp [blockWord, Nat.dvd_iff_mod_eq_zero.mp h]
      simp [h, hletter]
      omega
    · have hletter : blockWord d n = true := by simpa [blockWord, Nat.dvd_iff_mod_eq_zero] using h
      simp [h, hletter, ← Nat.add_right_comm _ (n / d) 1, ih.2]

private theorem block_frequencies (d : ℕ) :
    Tendsto (fun n : ℕ => (letterCount (blockWord d) true n : ℝ) / n) atTop
        (𝓝 (1 - (d : ℝ)⁻¹)) ∧
      Tendsto (fun n : ℕ => (letterCount (blockWord d) false n : ℝ) / n) atTop
        (𝓝 (d : ℝ)⁻¹) := by
  have hb : Tendsto (fun n : ℕ => (letterCount (blockWord d) false n : ℝ) / n) atTop
      (𝓝 (d : ℝ)⁻¹) := by
    have h := (tendsto_nat_floor_mul_div_atTop (inv_nonneg.mpr (Nat.cast_nonneg d))).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    change Tendsto (fun n : ℕ => (⌊(d : ℝ)⁻¹ * n⌋₊ : ℝ) / n) atTop (𝓝 ((d : ℝ)⁻¹)) at h
    simpa only [← div_eq_inv_mul, Nat.floor_div_eq_div, (block_counts d _).1] using h
  refine ⟨(tendsto_const_nhds.sub hb).congr' ?_, hb⟩
  filter_upwards [eventually_ne_atTop (0 : ℕ)] with n hn
  have h : (letterCount (blockWord d) true n : ℝ) + letterCount (blockWord d) false n = n := by
    exact_mod_cast ((block_counts d n).1 ▸ (block_counts d n).2)
  rw [eq_sub_of_add_eq h, sub_div, div_self (Nat.cast_ne_zero.mpr hn)]

-- Independent check for the whole output sequence, including prefixes ending inside `aa`.
example :
    Tendsto (fun n : ℕ => (letterCount (blockWord 3) true n : ℝ) / n) atTop (𝓝 (2 / 3)) ∧
      Tendsto (fun n : ℕ => (letterCount (blockWord 3) false n : ℝ) / n) atTop (𝓝 (1 / 3)) := by
  convert block_frequencies 3 using 2 <;> norm_num

-- The substitution a ↦ aa, b ↦ b takes the alternating source to `aab` repeated.
private def doubleA (a : Bool) : List Bool := if a then [true, true] else [false]

-- Compute the same two limits via the public theorem, using the source frequency 1/2.
example (hw : BothLettersInfinite (blockWord 2))
    (hv : IsSubstitutionImage doubleA (blockWord 2) (blockWord 3)) :
    Tendsto (fun n : ℕ => (letterCount (blockWord 3) true n : ℝ) / n) atTop (𝓝 (2 / 3)) ∧
      Tendsto (fun n : ℕ => (letterCount (blockWord 3) false n : ℝ) / n) atTop (𝓝 (1 / 3)) := by
  have hf : Tendsto (fun n : ℕ => (letterCount (blockWord 2) true n : ℝ) / n) atTop
      (𝓝 (1 / 2)) := by
    convert (block_frequencies 2).1 using 2
    norm_num
  have h := frequency_substitution_image doubleA (by decide) (by decide) (by decide) hw hv hf
  convert h using 2 <;> norm_num [doubleA, List.count_cons]

end MetaMathlibExt.SubstitutionImageFrequencyTest
