/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.GapCover.GapScale
import Mathlib.Tactic

/-!
# Rounding the interval length

For fixed positive `C`, round up `C R¹⁰⁰ stretch(log R)`. This length
eventually dominates any fixed multiple of `R¹⁰⁰` and stays below the
product of `R¹⁰⁰` and the start of the random prime interval.
-/

open Real Filter

namespace MathlibExt.NumberTheory.GapCover

noncomputable section

/-- Rounded length of the interval at parameter `R` and coefficient `C`. -/
@[expose] public def coverLength (C : ℝ) (R : ℕ) : ℕ :=
  ⌈C * (R : ℝ) ^ 100 * stretch (log R)⌉₊

/-- Write `X = R¹⁰⁰`. Require `LargeScale (log R)`, `10000 X ≤ R²⁰⁰`, `100 H X ≤ y`,
`A H X ≤ y`, and `y ≤ R²⁰⁰`. Also require that `y` be at most each of `X siftStart (log R)`,
`X (log R)²`, and `(C + 1) X stretch (log R)`. -/
public structure LengthBounds (C A : ℝ) (H R y : ℕ) : Prop where
  large : LargeScale (log R)
  lower : 100 * (H * R ^ 100) ≤ y
  extra : A * (↑(H * R ^ 100) : ℝ) ≤ y
  reserve : 10000 * R ^ 100 ≤ R ^ 200
  upper : y ≤ R ^ 200
  prod : y ≤ R ^ 100 * siftStart (log R)
  smooth : (y : ℝ) ≤ (R : ℝ) ^ 100 * log R ^ 2
  rounded : (y : ℝ) ≤ (C + 1) * (R : ℝ) ^ 100 * stretch (log R)

/-- For fixed positive coefficient `C`, real `A`, and natural `H`,
`coverLength C R` eventually satisfies all the `LengthBounds`. -/
public theorem eventually_lengthBounds {C : ℝ} (hC : 0 < C) (A : ℝ) (H : ℕ) :
    ∀ᶠ R : ℕ in atTop, LengthBounds C A H R (coverLength C R) := by
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually eventually_largeScale, ht.eventually_ge_atTop (C + 1),
    (tendsto_stretch.comp ht).eventually_ge_atTop (max 100 A * H / C),
    eventually_ge_atTop 10000] with R hl hc hf hr
  change LargeScale (log R) at hl
  change C + 1 ≤ log R at hc
  change max 100 A * H / C ≤ stretch (log R) at hf
  have hr₁ : 1 ≤ R := by omega
  have hr₂ : 1 ≤ (R : ℝ) := by exact_mod_cast hr₁
  have hs : 1 ≤ stretch (log R) := by linarith [hl.length]
  have hlower (B : ℝ) (hb : B ≤ max 100 A) :
      B * (↑(H * R ^ 100) : ℝ) ≤ coverLength C R := by
    refine le_trans ?_ (Nat.le_ceil _)
    push_cast
    rw [← mul_assoc, mul_right_comm C]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hb
      (Nat.cast_nonneg H)).trans
        ((div_le_iff₀ hC).mp hf |>.trans_eq (mul_comm _ _))) (by positivity)
  have hround : (coverLength C R : ℝ) ≤ (C + 1) * (R : ℝ) ^ 100 * stretch (log R) := by
    refine (Nat.ceil_lt_add_one
      (by positivity : 0 ≤ C * (R : ℝ) ^ 100 * stretch (log R))).le.trans ?_
    linarith [one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n := 100) hr₂) hs]
  have hu : (coverLength C R : ℝ) ≤ (R : ℝ) ^ 100 * log R ^ 2 := by
    refine hround.trans ?_
    rw [mul_right_comm, mul_comm (_ * _), sq]
    gcongr
    exact hl.stretch_le
  refine ⟨hl, by exact_mod_cast hlower 100 (le_max_left ..), hlower A (le_max_right ..),
    ?_, ?_, ?_, hu, hround⟩
  · rw [show 200 = 100 + 100 from rfl, pow_add]
    exact Nat.mul_le_mul_right _ (hr.trans (Nat.le_self_pow (by decide) _))
  · have h : log R ^ 2 ≤ (R : ℝ) ^ 100 :=
      (pow_le_pow_left₀ (log_natCast_nonneg R) (log_le_self (by positivity)) 2).trans
        (pow_le_pow_right₀ hr₂ (by decide))
    have hh := hu.trans (mul_le_mul_of_nonneg_left h (by positivity))
    rw [← pow_add] at hh
    exact_mod_cast hh
  · exact_mod_cast hu.trans (mul_le_mul_of_nonneg_left hl.start_bounds.1 (by positivity))

end

end MathlibExt.NumberTheory.GapCover
