/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.IndefiniteValues.TransverseProjection
import Mathlib.Algebra.Order.Round
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Reducing a transverse plane lattice

Choose a first column within a factor of two of the infimum of the squared
lengths of primitive vectors. A nearest-integer shear of the complementary
column bounds the inner product. The area identity then bounds both lengths.
-/

@[expose] public noncomputable section

namespace MathlibExt.Dynamics.IndefiniteValues

/-- A nonempty set of real numbers with positive lower bound contains a
member at most twice each member, by `exists_lt_of_csInf_lt`. -/
theorem near_minimum {s : Set ℝ} (hs : s.Nonempty) {d : ℝ} (hd : 0 < d)
    (hl : ∀ x ∈ s, d ≤ x) : ∃ a ∈ s, ∀ x ∈ s, a ≤ 2 * x := by
  have h : 0 < sInf s := hd.trans_le (le_csInf hs hl)
  obtain ⟨a, ha, ha'⟩ := exists_lt_of_csInf_lt hs (show sInf s < 2 * sInf s by linarith)
  exact ⟨a, ha, fun x hx => ha'.le.trans (by linarith [csInf_le ⟨d, hl⟩ hx])⟩

private theorem length_bounds {δ D a b c : ℝ} (hδ : 0 < δ)
    (ha : δ ^ 2 ≤ a) (hb : a ≤ 2 * b) (hc : |c| ≤ a / 2)
    (he : a * b = D ^ 2 + c ^ 2) :
    δ ^ 2 ≤ 2 * |D| ∧ a ≤ (2 * |D| / δ) ^ 2 ∧ b ≤ (2 * |D| / δ) ^ 2 := by
  have ha' := (sq_pos_of_pos hδ).trans_le ha
  have hc' := pow_le_pow_left₀ (abs_nonneg _) hc 2
  rw [sq_abs] at hc'
  have h1 : a ^ 2 ≤ 4 * D ^ 2 := by nlinarith [mul_le_mul_of_nonneg_left hb ha'.le]
  have h2 : a ≤ 2 * |D| := by nlinarith [abs_nonneg D, sq_abs D]
  have h3 : 0 < b := by linarith
  refine ⟨ha.trans h2, ?_, ?_⟩
  · rw [div_pow, le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left ha ha'.le, sq_abs D]
  · rw [div_pow, le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left ha h3.le, sq_abs D]

/-- For a first vector of positive squared length, subtract an integer
multiple from the second to make the absolute dot product at most half
that squared length, by `abs_sub_round`. -/
private theorem nearest_shear (u v x y : ℝ) (ha : 0 < u ^ 2 + v ^ 2) :
    ∃ d : ℤ, |u * (x - d * u) + v * (y - d * v)| ≤ (u ^ 2 + v ^ 2) / 2 := by
  let r := (u * x + v * y) / (u ^ 2 + v ^ 2)
  refine ⟨round r, ?_⟩
  have he : u * (x - round r * u) + v * (y - round r * v) =
      (r - round r) * (u ^ 2 + v ^ 2) := by
    rw [sub_mul, show r * _ = u * x + v * y from div_mul_cancel₀ _ ha.ne']
    ring
  rw [he, abs_mul, abs_of_pos ha]
  linarith [mul_le_mul_of_nonneg_right (abs_sub_round r) ha.le]

/-- Let `δ` be positive. If every integer combination of the two columns
with coefficients not both zero has squared length at least `δ²`, then `δ²`
is at most twice the covolume, and an integral change of determinant one
bounds each new column length by twice the covolume divided by `δ`. -/
theorem reduce_plane {δ y Y t T : ℝ} (hδ : 0 < δ) (h : Thick δ y Y t T) :
    δ ^ 2 ≤ 2 * |y * T - Y * t| ∧
    ∃ i j k l : ℤ, i * l - j * k = 1 ∧
      lengthSq y Y t T i j ≤ (2 * |y * T - Y * t| / δ) ^ 2 ∧
      lengthSq y Y t T k l ≤ (2 * |y * T - Y * t| / δ) ^ 2 := by
  let s := {x | ∃ i j k l : ℤ, i * l - j * k = 1 ∧ x = lengthSq y Y t T i j}
  have hs : s.Nonempty := ⟨_, 1, 0, 0, 1, by norm_num, rfl⟩
  have hl : ∀ x ∈ s, δ ^ 2 ≤ x := by
    rintro _ ⟨i, j, k, l, hd, rfl⟩
    apply h
    by_contra! h0
    simp [h0.1, h0.2] at hd
  obtain ⟨_, ⟨i, j, k, l, hd, rfl⟩, hmin⟩ := near_minimum hs (sq_pos_of_pos hδ) hl
  have ha := hl _ ⟨i, j, k, l, hd, rfl⟩
  obtain ⟨d, hc⟩ := nearest_shear (coord y Y i j) (coord t T i j) (coord y Y k l)
    (coord t T k l) ((sq_pos_of_pos hδ).trans_le ha)
  have hd' : i * (l - d * j) - j * (k - d * i) = 1 := by linear_combination hd
  have hb := hmin _ ⟨k - d * i, l - d * j, -i, -j, by linear_combination hd', rfl⟩
  have he (u v : ℝ) : coord u v k l - d * coord u v i j = coord u v (k - d * i) (l - d * j) := by
    simp only [coord, Int.cast_sub, Int.cast_mul]
    ring
  rw [he, he] at hc
  have harea : coord y Y i j * coord t T (k - d * i) (l - d * j) -
      coord y Y (k - d * i) (l - d * j) * coord t T i j = y * T - Y * t := by
    have hd'' : (i : ℝ) * ((l - d * j : ℤ) : ℝ) - j * ((k - d * i : ℤ) : ℝ) = 1 :=
      by exact_mod_cast hd'
    unfold coord
    linear_combination (y * T - Y * t) * hd''
  obtain ⟨h1, h2, h3⟩ := length_bounds (D := y * T - Y * t) hδ ha hb hc
    (by rw [← harea]; unfold lengthSq; ring)
  exact ⟨h1, i, j, _, _, hd', h2, h3⟩

end MathlibExt.Dynamics.IndefiniteValues
