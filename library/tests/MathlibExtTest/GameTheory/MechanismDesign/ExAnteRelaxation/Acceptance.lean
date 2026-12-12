/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation.Acceptance
import Mathlib.Tactic.NormNum

/-! # Acceptance probabilities of value laws with a density

* The uniform law on `[0, 1]` accepts each price `v ∈ [0, 1]` with probability `1 - v`.
* For the uniform law on `[1, 2]` and `q = 1`, the price with acceptance probability `q` is not
  unique: the prices `0` and `1` are both accepted surely, while every price above `1` is
  accepted with probability below `1`, as `exists_acceptProb_eq_of_isDensityRevenueCurve`
  states.
* Negative control: without normalization the acceptance probability is not the survival
  function. For the weight `2` on `[0, 1]` and `v = 1/2` they are `1` and `0`.
-/

open MeasureTheory Set
open MathlibExt.GameTheory.MechanismDesign.SingleParameter
open MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation

/-- One bidder, uniform on `[0, 1]`. -/
private def unif : Fin 1 → ℝ → ℝ := fun _ _ => 1
private def lo : Fin 1 → ℝ := fun _ => 0
private def hi : Fin 1 → ℝ := fun _ => 1

example {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    (valueLaw unif lo hi 0).real (Ici v) = 1 - v := by
  rw [valueLaw_real_Ici unif lo hi 0 hv continuousOn_const (fun _ _ => zero_lt_one)
    (by simp [unif, lo, hi])]
  exact uniform_survival

example : valueLaw unif lo hi 0 (Iio 0) = 0 := valueLaw_Iio_zero unif lo hi 0 le_rfl

/-! ### The uniform law on `[1, 2]`: a highest price, not a unique one -/

private def lo1 : Fin 1 → ℝ := fun _ => 1
private def hi2 : Fin 1 → ℝ := fun _ => 2

private lemma unif12_mass : ∫ t in lo1 0..hi2 0, unif 0 t = 1 := by
  simp [unif, lo1, hi2]; norm_num

-- The prices `0` and `1` are both accepted with probability `1`.
example : (valueLaw unif lo1 hi2 0).real (Ici 0) = 1 ∧
    (valueLaw unif lo1 hi2 0).real (Ici 1) = 1 :=
  ⟨valueLaw_apply_Ici_of_le_left unif lo1 hi2 0 (by norm_num [lo1]) (by norm_num [lo1, hi2])
      continuousOn_const (fun _ _ => zero_lt_one) unif12_mass,
    valueLaw_apply_Ici_of_le_left unif lo1 hi2 0 (by norm_num [lo1]) (by norm_num [lo1, hi2])
      continuousOn_const (fun _ _ => zero_lt_one) unif12_mass⟩

-- Every price above `1` is accepted with probability below `1`.
example {w : ℝ} (hw : 1 < w) : (valueLaw unif lo1 hi2 0).real (Ici w) < 1 := by
  by_cases hw2 : w ≤ 2
  · rw [valueLaw_real_Ici unif lo1 hi2 0 ⟨hw.le, hw2⟩ continuousOn_const
      (fun _ _ => zero_lt_one) unif12_mass]
    simp only [survival, unif, lo1, intervalIntegral.integral_const, smul_eq_mul, mul_one]
    linarith
  · rw [valueLaw_real_Ici_of_lt unif lo1 hi2 0 (by simpa [hi2] using hw2)]
    norm_num

-- The theorem applies at `q = 1` and gives a price accepted surely.
example : ∃ v, (valueLaw unif lo1 hi2 0).real (Ici v) = 1 ∧
    ∀ w, v < w → (valueLaw unif lo1 hi2 0).real (Ici w) < 1 := by
  have hR : IsDensityRevenueCurve (unif 0) (lo1 0) (hi2 0)
      (fun q => (2 - q) * q) := by
    intro v hv
    have hs : survival (unif 0) (lo1 0) v = 2 - v := by
      simp only [survival, unif, lo1, intervalIntegral.integral_const, smul_eq_mul, mul_one]
      ring
    rw [hs]; ring
  obtain ⟨v, hv, hgt, -⟩ := exists_acceptProb_eq_of_isDensityRevenueCurve unif lo1 hi2 0
    (by norm_num [lo1, hi2]) continuousOn_const (fun _ _ => zero_lt_one) unif12_mass hR
    (q := 1) ⟨one_pos, le_rfl⟩
  exact ⟨v, hv, hgt⟩

/-! ### Negative control: the normalization in `valueLaw_real_Ici` -/

/-- The weight `2` on `[0, 1]`, which has total mass `2`. -/
private def two : Fin 1 → ℝ → ℝ := fun _ _ => 2

example : (valueLaw two lo hi 0).real (Ici (1 / 2)) = 1 ∧
    survival (two 0) (lo 0) (1 / 2) = 0 := by
  constructor
  · simp only [valueLaw, two, lo, hi]
    rw [measureReal_def, withDensity_apply _ measurableSet_Ici, setLIntegral_const,
      Measure.restrict_apply measurableSet_Ici]
    have : Ici (1 / 2 : ℝ) ∩ Icc 0 1 = Icc (1 / 2) 1 := by
      ext t; simp only [mem_inter_iff, mem_Ici, mem_Icc]
      constructor
      · rintro ⟨h1, _, h3⟩; exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩; exact ⟨h1, by linarith, h3⟩
    rw [this, Real.volume_Icc, ← ENNReal.ofReal_mul (by norm_num), ENNReal.toReal_ofReal
      (by norm_num)]
    norm_num
  · simp only [survival, two, lo, intervalIntegral.integral_const, smul_eq_mul]
    norm_num
