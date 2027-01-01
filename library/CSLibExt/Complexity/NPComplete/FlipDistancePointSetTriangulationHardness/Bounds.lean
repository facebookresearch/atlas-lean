/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulationHardness.Cloud

/-!
# Preservation of strict signs under the chain perturbation

After scaling the macro points by `u^6`, a nonzero determinant has absolute value
at least `u^12`. Each of its two products changes by less than half that amount.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness

variable {n : ℕ} {t : Coeff n} {a b c : Vertex n}

/-- In the chosen scale `u`, one hundred times the size bound is less than `u`. -/
theorem dominates (n : ℕ) : 100 * (bound n : ℤ) < unit n := by
  nlinarith [hundred n, unit_large n]

private theorem mul_error {u B x y dx dy : ℤ} (hb : 100 ≤ B) (hu : 100 * B < u)
    (hx : |x| ≤ B) (hy : |y| ≤ B) (hdx : |dx| ≤ 4 * u ^ 5) (hdy : |dy| ≤ 4 * u ^ 5) :
    2 * |(u^6 * x + dx) * (u^6 * y + dy) - u^12 * x * y| < u^12 := by
  have h₀ : 1 ≤ u := by omega
  have term (a b : ℤ) (ha : |a| ≤ B) (hb : |b| ≤ 4 * u^5) :
      |u^6 * a * b| ≤ 4 * B * u^11 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ u^6)]
    calc
      _ ≤ u^6 * B * (4 * u^5) := by gcongr
      _ = _ := by ring
  have h₁ := term x dy hx hdy
  have h₂ := term y dx hy hdx
  have h₃ : |dx * dy| ≤ 16 * u^10 := by
    rw [abs_mul]
    exact (mul_le_mul hdx hdy (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have h₄ := pow_le_pow_right₀ h₀ (by decide : 10 ≤ 11)
  have h₅ := mul_lt_mul_of_pos_right (show 16 * B + 32 < u by omega) (by positivity : 0 < u^11)
  rw [show (u^6 * x + dx) * (u^6 * y + dy) - u^12 * x * y =
    u^6 * x * dy + u^6 * y * dx + dx * dy by ring]
  have h₆ := abs_add_le (u^6 * x * dy) (u^6 * y * dx)
  have h₇ := abs_add_le (u^6 * x * dy + u^6 * y * dx) (dx * dy)
  linarith

/-- Positive determinants of the macro points remain positive in the full configuration. -/
theorem area_pos (h : 0 < area (macroPt t (mark a)) (macroPt t (mark b)) (macroPt t (mark c))) :
    0 < area (site t a) (site t b) (site t c) := by
  let X (p : Vertex n) := (macroPt t (mark p)).1 - (macroPt t (mark a)).1
  let Y (p : Vertex n) := (macroPt t (mark p)).2 - (macroPt t (mark a)).2
  let D (p : Vertex n) := (shift p).1 - (shift a).1
  let E (p : Vertex n) := (shift p).2 - (shift a).2
  have hm (p : Vertex n) : |X p| ≤ bound n ∧ |Y p| ≤ bound n := by
    have ha := macro_bounds t (mark a)
    have hp := macro_bounds t (mark p)
    simp only [X, Y, abs_le]
    omega
  have hs (p : Vertex n) : |D p| ≤ 4 * unit n ^ 5 ∧ |E p| ≤ 4 * unit n ^ 5 := by
    have ha := shift_bounds a
    have hp := shift_bounds p
    simp only [D, E, abs_le] at ha hp ⊢
    omega
  have err (p q : Vertex n) :
      2 * |((site t p).1 - (site t a).1) * ((site t q).2 - (site t a).2) -
          unit n ^ 12 * X p * Y q| < unit n ^ 12 := by
    have h' := mul_error (hundred n) (dominates n) (hm p).1 (hm q).2 (hs p).1 (hs q).2
    have hx : (site t p).1 - (site t a).1 = unit n ^ 6 * X p + D p := by
      simp only [site, Prod.fst_add, Prod.smul_fst, smul_eq_mul, X, D]; ring
    have hy : (site t q).2 - (site t a).2 = unit n ^ 6 * Y q + E q := by
      simp only [site, Prod.snd_add, Prod.smul_snd, smul_eq_mul, Y, E]; ring
    rwa [hx, hy]
  have h₂ := err b c
  have h₃ := err c b
  have h₄ : 1 ≤ X b * Y c - X c * Y b := by
    unfold X Y
    unfold area at h
    rw [mul_comm ((macroPt t (mark c)).1 - _)]
    omega
  have h₅ := mul_le_mul_of_nonneg_left h₄ (by positivity : 0 ≤ unit n ^ 12)
  unfold area
  linarith [le_abs_self (((site t c).1 - (site t a).1) * ((site t b).2 - (site t a).2) -
    unit n ^ 12 * X c * Y b), neg_le_abs (((site t b).1 - (site t a).1) *
      ((site t c).2 - (site t a).2) - unit n ^ 12 * X b * Y c)]

/-- Negative determinants of the macro points remain negative in the full configuration. -/
theorem area_neg (h : area (macroPt t (mark a)) (macroPt t (mark b)) (macroPt t (mark c)) < 0) :
    area (site t a) (site t b) (site t c) < 0 := by
  have swap (p q r : ℤ × ℤ) : area p r q = -area p q r := by unfold area; ring
  apply neg_pos.mp
  rw [← swap]
  apply area_pos
  rw [swap]
  exact neg_pos.mpr h

/-- Distinct macro abscissae remain in the same strict order after perturbation. -/
theorem x_lt (h : (macroPt t (mark a)).1 < (macroPt t (mark b)).1) :
    (site t a).1 < (site t b).1 := by
  have hu := dominates n
  have hb := hundred n
  have hn : 4 < unit n := by omega
  have hs := mul_lt_mul_of_pos_right hn (by positivity : 0 < unit n ^ 5)
  have ha := abs_le.mp (shift_bounds a).1
  have hc := abs_le.mp (shift_bounds b).1
  have h₁ := mul_le_mul_of_nonneg_left (Int.add_one_le_of_lt h) (by positivity : 0 ≤ unit n ^ 6)
  simp only [site, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
  linarith

end MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness
