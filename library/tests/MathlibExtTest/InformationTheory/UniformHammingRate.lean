/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.UniformHammingRate

open InformationTheory Real Finset
open scoped NNReal

-- A uniform ternary source has zero rate at distortion two thirds, not at one half.
example := (uniform_hamming_rate (X := Fin 3) (by decide) (2 / 3) (by norm_num)).2 (by norm_num)

-- A uniform ternary source at distortion one half: the value is `log (3 / (2√2))` nats, which is
-- positive, and the rate–distortion function in bits is that value divided by `log 2`.
private lemma ternary_value :
    log 3 + (1 - min (1/2 : ℝ) (1 - 1/3)) * log (1 - min (1/2 : ℝ) (1 - 1/3)) +
      min (1/2 : ℝ) (1 - 1/3) * log (min (1/2 : ℝ) (1 - 1/3) / (3 - 1)) = log (3 / (2 * √2)) ∧
    log (3 / (2 * √2)) = log 3 - 3/2 * log 2 ∧ 0 < log (3 / (2 * √2)) := by
  have s : min (1/2 : ℝ) (1 - 1/3) = 1/2 := by norm_num
  have hs : 0 < √2 := by positivity
  have key : log (3 / (2 * √2)) = log 3 - 3/2 * log 2 := by
    rw [log_div (by norm_num) (by positivity), log_mul (by norm_num) hs.ne',
      Real.log_sqrt (by norm_num)]; ring
  have q : (2:ℝ) * √2 < 3 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  refine ⟨?_, key, log_pos ((one_lt_div (by positivity)).mpr q)⟩
  rw [s, key, show (1 : ℝ) - 1/2 = 2⁻¹ by norm_num,
    show (1 / 2 : ℝ) / (3 - 1) = (2^2)⁻¹ by norm_num, log_inv, log_inv, log_pow]
  push_cast; ring

example : finiteRateDistortion (PMF.uniformFintype (Fin 3))
      (fun x y : Fin 3 => if x = y then (0 : ℝ≥0) else 1) (1/2) =
    ENNReal.ofReal (log (3 / (2 * √2)) / log 2) ∧ 0 < log (3 / (2 * √2)) := by
  refine ⟨?_, ternary_value.2.2⟩
  rw [uniform_hamming_finiteRateDistortion (by decide) (1/2) (by norm_num)]
  simp only [Fintype.card_fin, Nat.cast_ofNat]
  rw [ternary_value.1]

-- The symmetric posterior used in the proof, with diagonal weight `1/2` and off-diagonal weights
-- `1/4` under uniform reconstruction weights: it has the source as mixture, error exactly `1/2`
-- and information `log (3 / (2√2))` nats.
example :
    let r := fun y x : Fin 3 => if x = y then (1/2 : ℝ) else 1/4
    (∀ x, ∑ y, (1/3 : ℝ) * r y x = 1/3) ∧ (∑ y, (1/3 : ℝ) * (1 - r y y)) = 1/2 ∧
      log 3 - ∑ y, (1/3 : ℝ) * ∑ x, negMulLog (r y x) = log (3 / (2 * √2)) := by
  intro r
  refine ⟨fun x ↦ ?_, by simp [r]; norm_num, ?_⟩
  · fin_cases x <;> simp [r, Fin.sum_univ_three] <;> norm_num
  · rw [ternary_value.2.1]
    simp [r, Fin.sum_univ_three, negMulLog]
    rw [show (4 : ℝ) = 2^2 by norm_num, log_pow]
    ring
