/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.StarkHeegner.BakerReduction
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import MathlibExt.NumberTheory.StarkHeegner.UnitIndependence
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Reduction from the twisted estimates at conductors 21 and 33

The two approximations have proportional leading terms. After their elimination, the
coefficients are controlled by the original estimates, and the numerical separation applies.
-/

namespace MetaMathlibExt.StarkHeegner

open Real

private theorem remainder_le {s k : ℝ} (hs : 600 ≤ s) (hk : 0 < k) (hk' : k ≤ 33) :
    let r := exp (-π * s / k)
    2 * k * r / (1 - r) ^ 2 ≤ (2 * k * (1000 / 999) ^ 2) * exp (-s / 11) := by
  let r := exp (-π * s / k)
  let t := exp (-s / 11)
  have hs0 : 0 ≤ s := by linarith
  have hrt : r ≤ t := by
    apply exp_le_exp.mpr
    apply (div_le_iff₀ hk).mpr
    nlinarith only [mul_le_mul_of_nonneg_right pi_gt_three.le hs0,
      mul_le_mul_of_nonneg_right hk' hs0]
  have ht : t ≤ 1 / 1000 := by
    have hg := log_le_log (by norm_num : (0 : ℝ) < 1000) (by norm_num : (1000 : ℝ) ≤ 2 ^ 10)
    rw [log_pow] at hg
    norm_num only [Nat.cast_ofNat] at hg
    change exp (-s / 11) ≤ _
    rw [neg_div, exp_neg, ← one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    exact (log_le_iff_le_exp (by norm_num)).mp (by linarith only [hs, hg, log_two_lt_d9])
  have hden : 999 / 1000 ≤ 1 - r := by linarith only [hrt, ht]
  have hpos : 0 < 1 - r := by linarith only [hden]
  have hsq : (999 / 1000 : ℝ) ^ 2 ≤ (1 - r) ^ 2 := pow_le_pow_left₀ (by norm_num) hden 2
  apply (div_le_iff₀ (pow_pos hpos 2)).mpr
  calc
    2 * k * r ≤ 2 * k * t := mul_le_mul_of_nonneg_left hrt (by positivity)
    _ = (2 * k * (1000 / 999) ^ 2 * t) * (999 / 1000) ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hsq (by dsimp only [t]; positivity)

/-- **Cutoff from the two twisted estimates.** Let $d$ be natural, $s=\sqrt d$, $h,h'>0$ be
integers, $E=\log((5+\sqrt{21})/2)$, $H=\log(23+4\sqrt{33})$, and $L=|35hE-22h'H|$.
Suppose the errors in $hE\approx(32/21)\pi s$ and $h'H\approx(80/33)\pi s$ are at most
$2k r_k/(1-r_k)^2$, where $r_k=e^{-\pi s/k}$, for $k=21$ and $33$ respectively. If
$\log L\ge-11059200\max(10,\log(35h/8+22h'/4))^2$, then $d<360000$.

Source: [OpenMaths, *Class numbers II: class number one (and two)*
(§§2–4, (18.4)–(18.17))][openmaths2026classnumbersii]. -/
public theorem cutoff_of_twisted_estimates (d h h' : ℕ) (hh : 0 < h) (hh' : 0 < h') :
    let s := sqrt d
    let E := log ((5 + sqrt 21) / 2)
    let H := log (23 + 4 * sqrt 33)
    let r := fun k : ℝ ↦ exp (-π * s / k)
    let L := |35 * h * E - 22 * h' * H|
    |h * E - (32 / 21) * π * s| ≤ 42 * r 21 / (1 - r 21) ^ 2 →
    |h' * H - (80 / 33) * π * s| ≤ 66 * r 33 / (1 - r 33) ^ 2 →
    -(11059200 * (max 10 (log (35 * h / 8 + 22 * h' / 4))) ^ 2) ≤ log L → d < 360000 := by
  intro s E H r L h21 h33 hlog
  by_contra! hd
  have hs : 600 ≤ s := le_sqrt_of_sq_le (by exact_mod_cast hd : (600 : ℝ) ^ 2 ≤ d)
  have ht := exp_pos (-s / 11)
  have ht1 : exp (-s / 11) ≤ 1 := exp_le_one_iff.mpr (by linarith only [hs])
  have h21r := remainder_le hs (by norm_num : (0 : ℝ) < 21) (by norm_num)
  have h33r := remainder_le hs (by norm_num : (0 : ℝ) < 33) (by norm_num)
  dsimp only at h21r h33r
  rw [show (2 : ℝ) * 21 = 42 by norm_num] at h21r
  rw [show (2 : ℝ) * 33 = 66 by norm_num] at h33r
  have h21' := h21.trans h21r
  have h33' := h33.trans h33r
  obtain ⟨h21lo, h21hi⟩ := abs_le.mp h21'
  obtain ⟨h33lo, h33hi⟩ := abs_le.mp h33'
  have hsmall : L < 3000 * exp (-s / 11) := by
    apply abs_lt.mpr
    constructor <;> linarith only [ht, h21lo, h21hi, h33lo, h33hi]
  have hpos : 0 < L := by
    apply abs_pos.mpr
    apply sub_ne_zero.mpr
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using positive_unit_logs_ne (35 * h) (22 * h')
      (by positivity) (by positivity)
  have hH : 2 < H := by
    apply (lt_log_iff_exp_lt (by positivity : (0 : ℝ) < 23 + 4 * sqrt 33)).mpr
    have he : exp 2 = (exp 1) ^ 2 := by rw [← exp_nat_mul]; norm_num
    rw [he]
    nlinarith only [pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_three.le 2, sqrt_nonneg 33]
  have hE : 1 < E := unit_log_certificate.1
  have hpi : π * s ≤ 3.15 * s := mul_le_mul_of_nonneg_right pi_lt_d2.le (by linarith)
  have hq : 22 * (h' : ℝ) ≤ 140 * s := by
    linarith only [h33hi, ht1, hs, hpi,
      mul_le_mul_of_nonneg_left hH.le (Nat.cast_nonneg h' : 0 ≤ (h' : ℝ))]
  have hB : (35 * (h : ℝ) / 8 + 22 * (h' : ℝ) / 4) ≤ 52.5 * s := by
    linarith only [h21hi, h33hi, ht1, hs, hpi,
      mul_le_mul_of_nonneg_left hH.le (Nat.cast_nonneg h' : 0 ≤ (h' : ℝ)),
      mul_le_mul_of_nonneg_left hE.le (Nat.cast_nonneg h : 0 ≤ (h : ℝ))]
  have hBpos : 0 < 35 * (h : ℝ) / 8 + 22 * (h' : ℝ) / 4 := by positivity
  have hm := max_le_max_left (10 : ℝ) (log_le_log hBpos hB)
  have hsq := pow_le_pow_left₀ ((by norm_num : (0 : ℝ) ≤ 10).trans (le_max_left _ _)) hm 2
  have hclose := lt_six_hundred_of_log_bounds (35 * (h : ℤ)) (22 * (h' : ℤ)) (by positivity)
    (by simpa using hq) L (by dsimp only [L, E, H]; push_cast; rfl) hpos hsmall
    (by linarith only [hsq, hlog])
  exact (not_lt_of_ge hs) hclose

end MetaMathlibExt.StarkHeegner
