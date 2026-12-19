/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Distributions.CurtateTailSum
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Tactic.NormNum

/-!
# Tests for the curtate lifetime as a tail sum

On the one-point space with the Dirac measure:
* for the constant lifetime `5/2`, the integer part is the sum of the indicators of `5/2 ≥ k`
  over `k ≥ 1`, the tail sum `∑_{k ≥ 1} P(T ≥ k)` is `⌊5/2⌋ = 2`, and the strict tail sum
  `∑_{k ≥ 1} P(T > k)` is `2` as well, since `5/2` is no integer;
* for the constant lifetime `∞`, the tail sum is `∞`;
* for the constant lifetime `1`, an atom at an integer, the expected integer part is `1` while the
  strict tail sum `∑_{k ≥ 1} P(T > k)` is `0`, so the hypothesis that `T` has no atoms at the
  integers cannot be dropped from the strict form.
-/

open MeasureTheory MathlibExt.Probability.Finance.CurtateTruncation
open scoped ENNReal NNReal

theorem floor_five_halves : ⌊(5 / 2 : ℝ≥0)⌋₊ = 2 := by
  rw [Nat.floor_eq_iff (by positivity)]
  constructor
  · rw [← NNReal.coe_le_coe]
    norm_num
  · rw [← NNReal.coe_lt_coe]
    norm_num

example : ∑' k : ℕ, (Measure.dirac ()) {_ω : Unit | (k : ℝ≥0∞) + 1 ≤ ((5 / 2 : ℝ≥0) : ℝ≥0∞)} =
    2 := by
  rw [← (lintegral_curtate_eq_tsum (Measure.dirac ())
    (measurable_const (a := ((5 / 2 : ℝ≥0) : ℝ≥0∞)))).2.1, lintegral_dirac]
  simp only [ENNReal.coe_ne_top, ↓reduceIte, ENNReal.toNNReal_coe, floor_five_halves]
  rfl

example : ∑' k : ℕ, (if (k : ℝ≥0∞) + 1 ≤ ((5 / 2 : ℝ≥0) : ℝ≥0∞) then (1 : ℝ≥0∞) else 0) = 2 := by
  rw [← (lintegral_curtate_eq_tsum (Measure.dirac ())
    (measurable_const (a := ((5 / 2 : ℝ≥0) : ℝ≥0∞)))).1 ()]
  simp only [ENNReal.coe_ne_top, ↓reduceIte, ENNReal.toNNReal_coe, floor_five_halves]
  rfl

example : ∑' k : ℕ, (Measure.dirac ()) {_ω : Unit | (k : ℝ≥0∞) + 1 < ((5 / 2 : ℝ≥0) : ℝ≥0∞)} =
    2 := by
  have hatom : ∀ k : ℕ, (Measure.dirac ()) {_ω : Unit | ((5 / 2 : ℝ≥0) : ℝ≥0∞) = k} = 0 := by
    intro k
    have : {_ω : Unit | ((5 / 2 : ℝ≥0) : ℝ≥0∞) = k} = ∅ := by
      ext
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro h
      have h' : (5 / 2 : ℝ≥0) = k := by exact_mod_cast h
      have h'' := congrArg (fun x : ℝ≥0 => ⌊x⌋₊) h'
      simp only [floor_five_halves, Nat.floor_natCast] at h''
      subst h''
      rw [← NNReal.coe_inj] at h'
      norm_num at h'
    rw [this, measure_empty]
  rw [← (lintegral_curtate_eq_tsum (Measure.dirac ())
    (measurable_const (a := ((5 / 2 : ℝ≥0) : ℝ≥0∞)))).2.2 hatom, lintegral_dirac]
  simp only [ENNReal.coe_ne_top, ↓reduceIte, ENNReal.toNNReal_coe, floor_five_halves]
  rfl

example : ∑' k : ℕ, (Measure.dirac ()) {_ω : Unit | (k : ℝ≥0∞) + 1 ≤ ∞} = ∞ := by
  rw [← (lintegral_curtate_eq_tsum (Measure.dirac ()) (measurable_const (a := ∞))).2.1,
    lintegral_dirac]
  simp

example :
    ∫⁻ ω, (if (fun _ : Unit => (1 : ℝ≥0∞)) ω = ∞ then ∞
      else (⌊((fun _ : Unit => (1 : ℝ≥0∞)) ω).toNNReal⌋₊ : ℝ≥0∞)) ∂(Measure.dirac ()) = 1 ∧
    ∑' k : ℕ, (Measure.dirac ()) {_ω : Unit | (k : ℝ≥0∞) + 1 < 1} = 0 := by
  refine ⟨by simp, tsum_eq_zero_iff.mpr fun k => ?_⟩
  have : {_ω : Unit | (k : ℝ≥0∞) + 1 < 1} = ∅ := by
    ext
    simp
  simp [this]
