/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Complex.AlternatingValence.SectorCount
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-!
# Disjoint disks on a spiral

Successive centers undergo a quarter turn and a dilation by `3/2`. The gaps between the
slightly enlarged disks allow a Cauchy estimate at the scale of the observation point.
-/

noncomputable section

namespace AlternatingValence

open Complex Metric

/-- The `j`th radius `(3/2)^j`. -/
@[expose] public def radius (j : ℕ) : ℝ := (3 / 2 : ℝ) ^ j

/-- The `j`th center, obtained by iterating multiplication by `3i/2` from `1`. -/
@[expose] public def center (j : ℕ) : ℂ := ((3 / 2 : ℂ) * I) ^ j

/-- Outward radius vector, two thirds of the `j`th center. -/
@[expose] public def arm (j : ℕ) : ℂ := (2 / 3 : ℂ) * center j

/-- Affine coordinate on the `j`th disk, sending the center to zero and outer tip to one. -/
@[expose] public def coord (j : ℕ) (z : ℂ) : ℂ := (z - center j) / arm j

/-- The `j`th closed disk enlarged by a factor of `1.001`. -/
@[expose] public def near (j : ℕ) (z : ℂ) : Prop := ‖coord j z‖ ≤ 1001 / 1000

variable {j k i : ℕ} {z w : ℂ} {r : ℝ}

private lemma one_le_radius (j : ℕ) : 1 ≤ radius j := by
  exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3 / 2)

/-- Each spiral radius is positive, by `pow_pos`. -/
public lemma radius_pos (j : ℕ) : 0 < radius j :=
  pow_pos (by norm_num : (0 : ℝ) < 3 / 2) j

/-- The center has the prescribed modulus, by `norm_pow`. -/
@[simp] public lemma norm_center (j : ℕ) : ‖center j‖ = radius j := by
  simp [center, radius]

/-- By `norm_mul`, the radius vector has length two thirds of the center's modulus. -/
@[simp] public lemma norm_arm (j : ℕ) : ‖arm j‖ = 2 / 3 * radius j := by
  simp [arm]

/-- The coordinate denominator never vanishes. -/
public lemma arm_ne (j : ℕ) : arm j ≠ 0 := by
  rw [← norm_pos_iff, norm_arm]
  exact mul_pos (by norm_num) (radius_pos _)

private lemma coord_dist (j : ℕ) (z : ℂ) :
    ‖z - center j‖ = ‖coord j z‖ * (2 / 3 * radius j) := by
  rw [coord, norm_div, ← norm_arm, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr (arm_ne j))]

/-- For each index `j`, the observation scale `1 + ‖z‖` is at most `2 + ‖coord j z‖`
times the modulus of center `j`. -/
public lemma norm_bound (j : ℕ) (z : ℂ) :
    1 + ‖z‖ ≤ (2 + ‖coord j z‖) * radius j := by
  have h := norm_le_norm_sub_add z (center j)
  rw [coord_dist, norm_center] at h
  nlinarith [one_le_radius j, norm_nonneg (coord j z)]

private lemma center_gap_small {d : ℕ} (hd : 0 < d) (hd' : d < 4) :
    1001 / 1000 * (2 / 3) * (1 + radius d) < ‖center d - 1‖ := by
  rw [← sq_lt_sq₀ (by have := radius_pos d; positivity) (norm_nonneg _),
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  interval_cases d <;> norm_num [center, radius, pow_succ, mul_re, mul_im]

private lemma center_gap (h : j < k) :
    1001 / 1000 * (2 / 3) * (radius j + radius k) < ‖center k - center j‖ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h.le
  have h₁ : 1001 / 1000 * (2 / 3) * (1 + radius d) < ‖center d - 1‖ := by
    by_cases hd : d < 4
    · exact center_gap_small (by omega) hd
    have hr : (3 / 2 : ℝ) ^ 4 ≤ radius d := pow_le_pow_right₀ (by norm_num) (by omega)
    have hn := norm_sub_norm_le (center d) 1
    rw [norm_center, norm_one] at hn
    linarith
  rw [show center (j + d) = center j * center d by exact pow_add _ _ _,
    show radius (j + d) = radius j * radius d by exact pow_add _ _ _,
    ← mul_sub_one, norm_mul, norm_center]
  linarith [mul_lt_mul_of_pos_left h₁ (radius_pos j)]

/-- No two distinct enlarged disks contain the same point. -/
public lemma near_unique (hj : near j z) (hk : near k z) : j = k := by
  have h (a b : ℕ) (ha : near a z) (hb : near b z) : ¬a < b := by
    intro hab
    have hd := dist_triangle (center b) z (center a)
    simp only [dist_eq_norm] at hd
    rw [norm_sub_rev (center b) z, coord_dist b z, coord_dist a z] at hd
    linarith [center_gap hab, mul_le_mul_of_nonneg_right ha (radius_pos a).le,
      mul_le_mul_of_nonneg_right hb (radius_pos b).le]
  exact le_antisymm (not_lt.mp (h _ _ hk hj)) (not_lt.mp (h _ _ hj hk))

/-- Outside an enlarged disk, a ball of radius `(1 + ‖z‖) / 10000` stays outside
the disk enlarged by the smaller factor `1.0001`. -/
public lemma far_ball (h : ¬near j z) (hw : w ∈ Metric.ball z ((1 + ‖z‖) / 10000)) :
    10001 / 10000 < ‖coord j w‖ := by
  have hd := dist_triangle z w (center j)
  simp only [dist_eq_norm] at hd
  rw [coord_dist j z, norm_sub_rev z, coord_dist j w] at hd
  rw [Metric.mem_ball, dist_eq_norm] at hw
  unfold near at h
  push Not at h
  apply lt_of_mul_lt_mul_right _ (radius_pos j).le
  linarith [norm_bound j z, mul_lt_mul_of_pos_right h (radius_pos j), radius_pos j]

/-- Successive radii differ by the fixed factor `3/2`, by `pow_succ`. -/
public lemma radius_succ (i : ℕ) : radius (i + 1) = radius i * (3 / 2) := by
  exact pow_succ _ _

/-- Spiral radii are nondecreasing, by `pow_right_mono₀`. -/
public lemma radius_mono : Monotone radius :=
  pow_right_mono₀ (by norm_num : (1 : ℝ) ≤ 3 / 2)

private lemma near_lt (hz : ‖z‖ < radius (i + 1)) (h : near j z) : j < i + 4 := by
  by_contra! hj
  have hd := norm_sub_norm_le (center j) z
  rw [norm_center, norm_sub_rev, coord_dist] at hd
  have hm := radius_mono hj
  rw [show radius (i + 4) = radius i * (3 / 2) ^ 4 by exact pow_add _ _ _] at hm
  rw [radius_succ] at hz
  linarith [mul_le_mul_of_nonneg_right h (radius_pos j).le, radius_pos i]

/-- One may single out an index below `i + 4` so that all the other enlarged disks
miss `z`, provided `‖z‖ < Rᵢ₊₁`. -/
public lemma select_index (hz : ‖z‖ < radius (i + 1)) :
    ∃ j < i + 4, ∀ k ≠ j, ¬near k z := by
  by_cases h : ∃ j, near j z
  · obtain ⟨j, hj⟩ := h
    exact ⟨j, near_lt hz hj, fun _ hk hn => hk (near_unique hn hj)⟩
  exact ⟨0, by omega, fun k _ hk => h ⟨k, hk⟩⟩

end AlternatingValence
