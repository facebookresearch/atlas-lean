/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.SemigroupPrimes.Bilinear
import Mathlib.Tactic.FieldSimp

/-!
# Residue bounds on two sides of a rectangle

For `z ≥ 32` and positive modulus `q`, count rough numbers in a residue class
by sifting at logarithmic cutoff `z / 16`. For the product of two occupancy bounds,
assume `z > 0`, `P,M ≥ exp z`, and `q * exp z ≤ P * M`. The elementary bound on one
side controls the rounding term from the other.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.SemigroupPrimes

open Finset Real

/-- The constant `16 * countConstant + 2` for counting rough integers on a side of a rectangle. -/
def boxConstant := 16 * countConstant + 2

/-- The constant in the rectangle side count is positive. -/
theorem boxConstant_pos : 0 < boxConstant := by
  unfold boxConstant
  have := countConstant_pos
  positivity

/-- The smaller of `Y * (boxConstant / z * penalty q) + exp (z / 4)` and `Y / q + 1`, with
division by zero interpreted as zero. -/
def occupancy (z : ℝ) (q : ℕ) (Y : ℝ) :=
  min (Y * (boxConstant / z * penalty q) + exp (z / 4)) (Y / q + 1)

variable {z P M Y : ℝ} {q : ℕ} {s : Finset ℕ}

/-- If `z` and `Y` are nonnegative, the occupancy bound is nonnegative for every natural `q`. -/
theorem occupancy_nonneg (hz : 0 ≤ z) (q : ℕ) (hY : 0 ≤ Y) : 0 ≤ occupancy z q Y := by
  have := boxConstant_pos
  have := penalty_nonneg q
  unfold occupancy
  positivity

private theorem relaxed (hz : 32 ≤ z) (hs : s ⊆ sifted z ⌊Y⌋₊) :
    s ⊆ sifted (z / 16) ⌊Y⌋₊ := by
  intro n hn
  obtain ⟨h, h'⟩ := mem_sifted.mp (hs hn)
  exact mem_sifted.mpr ⟨h, h'.of_le (Nat.floor_mono (exp_le_exp.mpr (by linarith)))⟩

/-- For `z ≥ 32` and `Y ≥ exp z`, every subset of `sifted z ⌊Y⌋₊` has cardinality at most
`Y * (boxConstant / z)`. -/
theorem card_bound (hz : 32 ≤ z) (hY : exp z ≤ Y) (hs : s ⊆ sifted z ⌊Y⌋₊) :
    (s.card : ℝ) ≤ Y * (boxConstant / z) := by
  have hz' : 0 < z := by linarith
  have hY' := (exp_pos z).le.trans hY
  have hc := countConstant_pos
  have he : exp (z / 4) ≤ Y * (2 / z) := by
    rw [← mul_div_assoc, le_div_iff₀ hz', mul_comm]
    have h : z ≤ 2 * exp (z - z / 4) := by linarith [add_one_le_exp (z - z / 4)]
    calc
      _ ≤ 2 * exp (z - z / 4) * exp (z / 4) := by gcongr
      _ ≤ _ := by rw [mul_assoc, ← exp_add, sub_add_cancel]; linarith
  have h := sifted_card (show 2 ≤ z / 16 by linarith) ⌊Y⌋₊
  rw [show 4 * (z / 16) = z / 4 by ring] at h
  refine (Nat.cast_le.mpr (card_le_card (relaxed hz hs))).trans (h.trans ?_)
  refine (add_le_add (mul_le_mul_of_nonneg_right (Nat.floor_le hY') (by positivity)) he).trans_eq ?_
  unfold boxConstant
  ring

/-- For positive `q`, `z ≥ 32`, and `Y ≥ 0`, each residue class modulo `q` contains at most
`occupancy z q Y` members of any subset of `sifted z ⌊Y⌋₊`. -/
theorem occupancy_bound [NeZero q] (hz : 32 ≤ z) (hY : 0 ≤ Y)
    (hs : s ⊆ sifted z ⌊Y⌋₊) (a : ZMod q) :
    ((fiber s a).card : ℝ) ≤ occupancy z q Y := by
  have hz' : 0 < z := by linarith
  have hc := countConstant_pos
  have hp := penalty_nonneg q
  have hf := Nat.floor_le hY
  refine le_min ?_ ?_
  · have h := sifted_class (show 2 ≤ z / 16 by linarith) ⌊Y⌋₊ a
    rw [show 4 * (z / 16) = z / 4 by ring] at h
    refine (Nat.cast_le.mpr (card_le_card (fiber_mono (relaxed hz hs) a))).trans (h.trans ?_)
    have he : countConstant / (z / 16) ≤ boxConstant / z := by
      unfold boxConstant
      field_simp
      linarith
    gcongr
  · have h := hs.trans (filter_subset (fun n : ℕ => n.IsRough ⌊exp z⌋₊) (Ioc 0 ⌊Y⌋₊))
    refine (Nat.cast_le.mpr (card_le_card (fiber_mono h a))).trans ((fiber_card _ _).trans ?_)
    gcongr

private theorem product_error {a b x y e : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 ≤ x) (hy : 0 ≤ y) (he : 0 ≤ e)
    (hx' : x ≤ a + e) (hy' : y ≤ b + e) :
    x * y ≤ a * b + e * (x + y) := by
  rcases le_total x e with h | h
  · nlinarith only [mul_le_mul_of_nonneg_right h hy, mul_nonneg ha hb, mul_nonneg he hx]
  · nlinarith only [mul_le_mul_of_nonneg_left hy' (sub_nonneg.mpr h),
      mul_le_mul_of_nonneg_right hx' hb, sq_nonneg e]

/-- The sum of `boxConstant² * q * (penalty q)²` and the rounding term `4 * z² * exp (-3*z/4)`. -/
def variance (z : ℝ) (q : ℕ) :=
  boxConstant ^ 2 * (q * penalty q ^ 2) + 4 * z ^ 2 * exp (-(3 * z / 4))

/-- For every real `z` and natural `q`, the variance bound is nonnegative. -/
theorem variance_nonneg (z : ℝ) (q : ℕ) : 0 ≤ variance z q := by unfold variance; positivity

/-- For `z > 0`, positive `q`, `P,M ≥ exp z`, and `q * exp z ≤ P * M`, the product of the
occupancy bounds at `P` and `M`, multiplied by `q`, is at most `P * M / z²` times `variance z q`.
-/
theorem occupancy_product [NeZero q] (hz : 0 < z) (hP : exp z ≤ P) (hM : exp z ≤ M)
    (hq : q * exp z ≤ P * M) :
    q * occupancy z q P * occupancy z q M ≤ P * M / z ^ 2 * variance z q := by
  have hp := (exp_pos z).trans_le hP
  have hm := (exp_pos z).trans_le hM
  have hc := boxConstant_pos
  have hq' : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hpen := penalty_nonneg q
  have hs (Y : ℝ) : q * occupancy z q Y ≤ Y + q := by
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) hq'.le).trans_eq ?_
    rw [mul_add, mul_div_cancel₀ _ hq'.ne', mul_one]
  have he : q * (occupancy z q P + occupancy z q M) ≤ 4 * (P * M) / exp z := by
    rw [le_div_iff₀ (exp_pos _), mul_add]
    have h1 := mul_le_mul_of_nonneg_right (add_le_add (hs P) (hs M)) (exp_pos z).le
    linarith only [h1, mul_le_mul_of_nonneg_left hM hp.le,
      mul_le_mul_of_nonneg_right hP hm.le, hq]
  let u := boxConstant / z * penalty q
  have hu : 0 ≤ u := by unfold u; positivity
  have h := product_error (mul_nonneg hp.le hu) (mul_nonneg hm.le hu)
    (occupancy_nonneg hz.le q hp.le) (occupancy_nonneg hz.le q hm.le) (exp_pos (z / 4)).le
    (show occupancy z q P ≤ P * u + exp (z / 4) from min_le_left _ _)
    (min_le_left _ _)
  calc
    _ ≤ q * (P * u * (M * u) + exp (z / 4) * (occupancy z q P + occupancy z q M)) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left h hq'.le
    _ ≤ q * (P * u * (M * u)) + exp (z / 4) * (4 * (P * M) / exp z) := by
      rw [mul_add, mul_left_comm (q : ℝ) (exp _)]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left he (exp_pos _).le)
    _ = _ := by
      unfold variance u
      rw [show -(3 * z / 4) = z / 4 - z by ring, exp_sub]
      field_simp

end MetaMathlibExt.SemigroupPrimes
