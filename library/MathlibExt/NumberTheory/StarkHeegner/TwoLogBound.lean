/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.StarkHeegner.MinorParameters
import MathlibExt.NumberTheory.StarkHeegner.InterpolationMinor
import MathlibExt.NumberTheory.StarkHeegner.UnitIndependence
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# An effective lower bound for the two fixed logarithms

The additive collision, bounded denominator, and noncolliding large-denominator alternatives are
kept separate. In the last case the two estimates for a selected minor violate the certified
rectangle inequality.
-/

namespace MetaMathlibExt.StarkHeegner

open Real Matrix

private lemma unit_data :
    let u := (5 + sqrt 21) / 2
    let v := 23 + 4 * sqrt 33
    1 ≤ u ∧ 1 ≤ v ∧ u + u⁻¹ = (5 : ℤ) ∧ v + v⁻¹ = (46 : ℤ) ∧ log u ≤ 2 ∧ log v ≤ 4 := by
  intro u v
  have hu : 1 ≤ u := by dsimp [u]; linarith [sqrt_nonneg 21]
  have hv : 1 ≤ v := by dsimp [v]; linarith [sqrt_nonneg 33]
  refine ⟨hu, hv, ?_, ?_, ?_, ?_⟩
  · field_simp [show u ≠ 0 from (zero_lt_one.trans_le hu).ne']
    dsimp [u]; push_cast
    linear_combination 1 / 4 * sq_sqrt (by norm_num : (0 : ℝ) ≤ 21)
  · field_simp [show v ≠ 0 from (zero_lt_one.trans_le hv).ne']
    dsimp [v]; push_cast
    linear_combination 16 * sq_sqrt (by norm_num : (0 : ℝ) ≤ 33)
  · apply (log_le_iff_le_exp (zero_lt_one.trans_le hu)).mpr
    have he : exp 2 = exp 1 ^ 2 := by simpa using exp_nat_mul (1 : ℝ) 2
    rw [he]
    dsimp only [u]
    nlinarith only [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.7)
      (by linarith only [exp_one_gt_d9] : 2.7 ≤ exp 1) 2,
      show sqrt 21 ≤ 5 by rw [sqrt_le_iff]; norm_num]
  · apply (log_le_iff_le_exp (zero_lt_one.trans_le hv)).mpr
    have he : exp 4 = exp 1 ^ 4 := by simpa using exp_nat_mul (1 : ℝ) 4
    rw [he]
    dsimp only [v]
    nlinarith only [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.7)
      (by linarith only [exp_one_gt_d9] : 2.7 ≤ exp 1) 4,
      show sqrt 33 ≤ 6 by rw [sqrt_le_iff]; norm_num]

private lemma log_height_window {a q : ℕ} (hq : 140000000000000 < q) :
    let B := max 10 (log ((a : ℝ) / 8 + q / 4))
    let b := ⌊B⌋₊
    let W := (3600 * b + 16 * b) * q + 2000 * b * a
    20 ≤ b ∧ log W ≤ 2.5 * b := by
  intro B b W
  let X := (a : ℝ) / 8 + q / 4
  have hqr : (140000000000000 : ℝ) < q := by exact_mod_cast hq
  have hX : 0 < X := by dsimp [X]; positivity
  have h20 : 20 ≤ log X := by
    apply (le_log_iff_exp_le hX).mpr
    rw [show exp 20 = exp 1 ^ 20 by simpa using exp_nat_mul (1 : ℝ) 20]
    dsimp [X]
    linarith only [pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_three.le 20, hqr,
      Nat.cast_nonneg (α := ℝ) a]
  have hB : log X ≤ B := le_max_right _ _
  have hb : 20 ≤ b := Nat.le_floor (by exact_mod_cast h20.trans hB)
  refine ⟨hb, ?_⟩
  have hb' : (20 : ℝ) ≤ b := by exact_mod_cast hb
  have hbp : 0 < (b : ℝ) := by linarith only [hb']
  have hwp : 0 < W := by dsimp only [W]; positivity
  have hsize : (W : ℝ) ≤ 2 ^ 14 * (b : ℝ) * X := by
    dsimp only [W, X]; push_cast
    nlinarith only [mul_nonneg hbp.le (Nat.cast_nonneg a), mul_nonneg hbp.le (Nat.cast_nonneg q)]
  have hh := log_le_log (Nat.cast_pos.mpr hwp) hsize
  rw [log_mul (by positivity) hX.ne', log_mul (by norm_num) hbp.ne', log_pow] at hh
  norm_num only [Nat.cast_ofNat] at hh
  have htop : B < (b : ℝ) + 1 := Nat.lt_floor_add_one B
  linarith only [hh, log_two_lt_d9, log_le_sub_one_of_pos hbp, hB, hb', htop]

/-- **Noncolliding lower bound for the two real unit logarithms.** Put $E=\log((5+\sqrt{21})/2)$,
$H=\log(23+4\sqrt{33})$, and $B=\max(10,\log(a/8+q/4))$. For positive $a$ and
$q>140\cdot10^{12}$ with no positive $r,s\le5000B$ such that $rq=sa$, we have
$\log|aE-qH|\ge-11059200 B^2$.

Source: [OpenMaths, *Two logarithms II: explicit lower bounds*
(§§1–4, Theorem 7.1)][openmaths2026twologsii]. The rectangle is specialized to these units. -/
public theorem noncolliding_unit_log_bound (a q : ℕ) (ha : 0 < a) (hq : 140000000000000 < q) :
    let B := max 10 (log ((a : ℝ) / 8 + q / 4))
    (∀ r s : ℕ, 0 < r → 0 < s → (r : ℝ) ≤ 5000 * B → (s : ℝ) ≤ 5000 * B → r * q ≠ s * a) →
      -(11059200 * B ^ 2) ≤ log |a * log ((5 + sqrt 21) / 2) - q * log (23 + 4 * sqrt 33)| := by
  intro B hnc
  let b := ⌊B⌋₊
  let K := 450000 * b
  let L := 16 * b
  let R := 3600 * b
  let S := 2000 * b
  let W := (R + L) * q + S * a
  let N := Fintype.card (Fin L × Fin K)
  let u := (5 + sqrt 21) / 2
  let v := 23 + 4 * sqrt 33
  let G := (a : ℝ) * log u - q * log v
  obtain ⟨hu, hv, hT, hZ, hE, hH⟩ := unit_data
  obtain ⟨hb, hw⟩ : 20 ≤ b ∧ log W ≤ 2.5 * b := log_height_window (a := a) hq
  have hbB : (b : ℝ) ≤ B := Nat.floor_le ((by norm_num : (0 : ℝ) ≤ 10).trans (le_max_left _ _))
  have hbp : 0 < b := by omega
  have hkp : 0 < K := Nat.mul_pos (by decide) hbp
  have hlp : 0 < L := Nat.mul_pos (by decide) hbp
  have hq0 : 0 < q := by omega
  have hW : 0 < W := Nat.add_pos_left (Nat.mul_pos (by dsimp [R, L]; omega) hq0) _
  have hsize : L * (K - 1) < R * S := by
    have hlt := Nat.mul_lt_mul_of_pos_left (by omega : K - 1 < K) hlp
    have he : L * K = R * S := by dsimp [L, K, R, S]; ring
    rwa [he] at hlt
  have hR : (R : ℝ) ≤ 5000 * B := by
    dsimp only [R]; push_cast
    linarith only [hbB, Nat.cast_nonneg (α := ℝ) b]
  have hS : (S : ℝ) ≤ 5000 * B := by
    dsimp only [S]; push_cast
    linarith only [hbB, Nat.cast_nonneg (α := ℝ) b]
  obtain ⟨r, s, hnode, hD⟩ := fixed_unit_minor ha hq0 (fun r s hr hs hR' hS' ↦
    hnc r s hr hs ((by exact_mod_cast hR'.le : (r : ℝ) ≤ R).trans hR)
      ((by exact_mod_cast hS'.le : (s : ℝ) ≤ S).trans hS)) hsize
  have hN : (N : ℝ) = 7200000 * (b : ℝ) ^ 2 := by simp [N, K, L]; ring
  have hG : 0 < |G| := abs_pos.mpr (sub_ne_zero.mpr (positive_unit_logs_ne a q ha hq0))
  by_contra! hf
  change log |G| < -(11059200 * B ^ 2) at hf
  have hsmall : |G| * 4 ^ N ≤ 1 := by
    apply (log_le_log_iff (mul_pos hG (by positivity)) zero_lt_one).mp
    rw [log_one, log_mul hG.ne' (by positivity), log_pow, hN]
    have hlog4 : log 4 ≤ 1.4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
      norm_num only [Nat.cast_ofNat]
      linarith only [log_two_lt_d9]
    have hb2 := pow_le_pow_left₀ (Nat.cast_nonneg b) hbB 2
    nlinarith only [hf, mul_le_mul_of_nonneg_left hlog4 (sq_nonneg (b : ℝ)), hb2, sq_nonneg B]
  have hc := minor_log_comparison r s (fun i ↦ i.2.val) (fun i ↦ i.1.val)
    (fun j ↦ (hnode j).1.le) (fun j ↦ (hnode j).2.le) hq0 hu hv hT hZ hE hH hsmall hW hD
  apply rectangle_contradiction b W hb hw
  simpa only [W, K, R, L, S, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, show ∀ z : ℝ,
    3600 * z + 16 * z = 3616 * z by intro z; ring] using hc

end MetaMathlibExt.StarkHeegner
