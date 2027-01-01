/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Complex.RectilinearCycle
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Descending contours in a zero-free region

Each step moves a vertical integral one unit left and then translates it up. Only the two
short horizontal sides and the two translations at the ends contribute to the error.
-/

open Complex Filter MeasureTheory Set RectilinearRectangle

namespace MetaMathlibExt

private lemma move_segment {f : ℂ → ℂ} {a u v b : ℝ} (huv : u ≤ v)
    (hd : ∀ z : ℂ, z.re ≤ a → u ≤ z.im → DifferentiableAt ℂ f z)
    (hb : ∀ z : ℂ, a - 1 ≤ z.re → z.re ≤ a → u ≤ z.im → z.im ≤ v + 100 → ‖f z‖ ≤ b) :
    ‖(∫ t in u..v, f (a + t * I)) -
      ∫ t in u + 100..v + 100, f (↑(a - 1) + t * I)‖ ≤ 202 * b := by
  let g (t : ℝ) := f (↑(a - 1) + t * I)
  let h (y : ℝ) := ∫ t in a - 1..a, f (t + y * I)
  have hi {x y : ℝ} (hx : u ≤ x) (hy : u ≤ y) : IntervalIntegrable g volume x y := by
    apply ContinuousOn.intervalIntegrable
    intro t ht
    have hu : u ≤ t := (le_min hx hy).trans ht.1
    have hc : Continuous (fun t : ℝ ↦ (↑(a - 1) : ℂ) + t * I) := by fun_prop
    exact ((hd (↑(a - 1) + t * I) (by simp) (by simpa using hu)).continuousAt.comp
      (f := fun t : ℝ ↦ (↑(a - 1) : ℂ) + t * I) hc.continuousAt).continuousWithinAt
  have hor (y : ℝ) (hy : u ≤ y) (hy' : y ≤ v) : ‖h y‖ ≤ b := by
    have hx : a - 1 ≤ a := by linarith
    have bound (t : ℝ) (ht : t ∈ uIoc (a - 1) a) : ‖f (t + y * I)‖ ≤ b := by
      rw [uIoc_of_le hx] at ht
      apply hb <;> simp only [add_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero,
        add_im, mul_I_im, zero_add] <;> linarith [ht.1, ht.2]
    simpa [h] using intervalIntegral.norm_integral_le_of_norm_le_const bound
  have ver (y : ℝ) (hy : u ≤ y) (hy' : y ≤ v) : ‖∫ t in y..y + 100, g t‖ ≤ b * 100 := by
    have bound (t : ℝ) (ht : t ∈ uIoc y (y + 100)) : ‖g t‖ ≤ b := by
      rw [uIoc_of_le (by linarith : y ≤ y + 100)] at ht
      unfold g
      apply hb <;> simp only [add_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero,
        add_im, mul_I_im, zero_add] <;> linarith [ht.1, ht.2]
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const bound
  have hzero := (ofBounds (a - 1) a u v).boundaryIntegral_eq_zero (f := f) (by
    intro z hz
    simp only [carrier, Rectangle, mem_reProdIm, ofBounds_first_re, ofBounds_second_re,
      ofBounds_first_im, ofBounds_second_im, uIcc_of_le huv,
      uIcc_of_le (by linarith : a - 1 ≤ a)] at hz
    exact (hd z hz.1.2 hz.2.1).differentiableWithinAt)
  simp only [boundaryIntegral, ofBounds_first_re, ofBounds_second_re, ofBounds_first_im,
    ofBounds_second_im, smul_eq_mul] at hzero
  have hstep : I * ((∫ t in u..v, f (a + t * I)) - ∫ t in u..v, g t) = h v - h u := by
    unfold h g
    linear_combination hzero
  have h₁ := congrArg norm hstep
  rw [norm_mul, norm_I, one_mul] at h₁
  have h₂ : (∫ t in u..v, g t) - (∫ t in u + 100..v + 100, g t) =
      (∫ t in u..u + 100, g t) - ∫ t in v..v + 100, g t := by
    have hu' : u ≤ u + 100 := by linarith
    have hv' : u ≤ v + 100 := by linarith
    have e := intervalIntegral.integral_add_adjacent_intervals (hi le_rfl huv) (hi huv hv')
    have e' := intervalIntegral.integral_add_adjacent_intervals (hi le_rfl hu') (hi hu' hv')
    exact sub_eq_sub_iff_add_eq_add.mpr (e.trans e'.symm)
  calc
    _ ≤ ‖(∫ t in u..v, f (a + t * I)) - ∫ t in u..v, g t‖ +
        ‖(∫ t in u..v, g t) - ∫ t in u + 100..v + 100, g t‖ := by
          simpa only [dist_eq_norm] using dist_triangle (∫ t in u..v, f (a + t * I))
            (∫ t in u..v, g t) (∫ t in u + 100..v + 100, g t)
    _ ≤ _ := by
      rw [h₁, h₂]
      apply (add_le_add (norm_sub_le _ _) (norm_sub_le _ _)).trans
      linarith [hor u le_rfl huv, hor v huv le_rfl, ver u le_rfl huv, ver v huv le_rfl]

/-- Let `f` be holomorphic on the upper left quadrant `re z ≤ A`, `U ≤ im z`. Suppose on
the unit strip immediately left of `A-j` between heights `U+100j` and `V+100(j+1)` the norm
is at most `b j`, with `b` summable. The integral on the original vertical side has norm
at most `202` times the sum of `b`, independently of the length of the side. -/
public theorem norm_integral_le_of_summable_left_strips {f : ℂ → ℂ} {A U V : ℝ} (huv : U ≤ V)
    (hd : ∀ z : ℂ, z.re ≤ A → U ≤ z.im → DifferentiableAt ℂ f z)
    {b : ℕ → ℝ} (hbs : Summable b)
    (hb : ∀ j : ℕ, ∀ z : ℂ, A - j - 1 ≤ z.re → z.re ≤ A - j →
      U + 100 * j ≤ z.im → z.im ≤ V + 100 * j + 100 → ‖f z‖ ≤ b j) :
    ‖∫ t in U..V, f (A + t * I)‖ ≤ 202 * ∑' j, b j := by
  let J (j : ℕ) := ∫ t in U + 100 * j..V + 100 * j, f (↑(A - j) + t * I)
  have hstep (j : ℕ) : ‖J j - J (j + 1)‖ ≤ 202 * b j := by
    have hd' (z : ℂ) (hz : z.re ≤ A - j) (hu : U + 100 * j ≤ z.im) :=
      hd z (by linarith [(Nat.cast_nonneg (α := ℝ) j)])
        (by linarith [(Nat.cast_nonneg (α := ℝ) j)])
    simpa [J, mul_add, ← add_assoc, ← sub_sub] using move_segment
      (by linarith : U + 100 * j ≤ V + 100 * j) hd' (hb j)
  have hpos (j : ℕ) : 0 ≤ b j := by linarith [hstep j, norm_nonneg (J j - J (j + 1))]
  have hj (j : ℕ) : ‖J j‖ ≤ b j * |V - U| := by
    have hi (t : ℝ) (ht : t ∈ uIoc (U + 100 * j) (V + 100 * j)) :
        ‖f (↑(A - j) + t * I)‖ ≤ b j := by
      rw [uIoc_of_le (by linarith : U + 100 * j ≤ V + 100 * j)] at ht
      apply hb j <;> simp only [add_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero,
        add_im, mul_I_im, zero_add] <;> linarith [ht.1, ht.2]
    simpa [J] using intervalIntegral.norm_integral_le_of_norm_le_const hi
  have ht : Tendsto (fun j ↦ ‖J j‖) atTop (nhds 0) := squeeze_zero (fun _ ↦ norm_nonneg _) hj
    (by simpa using hbs.tendsto_atTop_zero.mul_const |V - U|)
  have hn (n : ℕ) : ‖J 0‖ ≤ 202 * (∑' j, b j) + ‖J n‖ := by
    apply (norm_le_norm_sub_add _ (J n)).trans
    apply add_le_add_left
    rw [← Finset.sum_range_sub' J]
    apply (norm_sum_le _ _).trans
    apply (Finset.sum_le_sum fun j _ ↦ hstep j).trans
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hbs.sum_le_tsum _ (fun j _ ↦ hpos j)) (by norm_num)
  simpa [J] using le_of_tendsto_of_tendsto tendsto_const_nhds
    (ht.const_add (202 * ∑' j, b j)) (Eventually.of_forall hn)

end MetaMathlibExt
