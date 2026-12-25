/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.PerronKernel

/-!
# The first Riesz kernel

Subtract two translates of the ordinary Perron kernel before bounding the
three closing sides of the rectangle. Their combined error is uniform even
when the argument is one.
-/

open Complex intervalIntegral Set
noncomputable section

namespace PerronKernel

/-- The first Riesz kernel $y^s/(s(s+1))$ for real $y$ and complex $s$. -/
@[expose] public def riesz (y : ℝ) (s : ℂ) : ℂ := (y : ℂ) ^ s / (s * (s + 1))

/-- Integrate $f(c+it)$ with respect to the real height $t$ from $-T$ to $T$. -/
@[expose] public def vertical (f : ℂ → ℂ) (c T : ℝ) : ℂ :=
  ∫ t : ℝ in (-T)..T, f (c + t * I)

/-- Integrate $f(u+it)$ with respect to the real part $u$ from $a$ to $b$ at height $t$. -/
@[expose] public def horizontal (f : ℂ → ℂ) (a b t : ℝ) : ℂ :=
  ∫ u : ℝ in a..b, f (u + t * I)

private def rect (f : ℂ → ℂ) (a b T : ℝ) :=
  horizontal f a b (-T) - horizontal f a b T + I * (vertical f b T - vertical f a T)

private def simple (y : ℝ) (s : ℂ) := (y : ℂ) ^ s / s

variable {y a b T c : ℝ}

private lemma split (hy : 0 < y) {z : ℝ → ℂ} (hz : Continuous z)
    (h₀ : ∀ t, z t ≠ 0) (h₁ : ∀ t, z t + 1 ≠ 0) (a b : ℝ) :
    (∫ t in a..b, riesz y (z t)) = (∫ t in a..b, simple y (z t)) -
      (∫ t in a..b, simple y (z t + 1)) / y := by
  have h : (y : ℂ) ≠ 0 := ofReal_ne_zero.mpr hy.ne'
  have hcont : ∀ w : ℝ → ℂ, Continuous w → (∀ t, w t ≠ 0) →
      Continuous fun t ↦ simple y (w t) :=
    fun _ hw hn ↦ (hw.const_cpow (.inl h)).div hw hn
  rw [← integral_div, ← integral_sub (hcont z hz h₀ |>.intervalIntegrable _ _)
    (Continuous.intervalIntegrable
      ((hcont (fun t ↦ z t + 1) (hz.add continuous_const) h₁).div_const (y : ℂ)) _ _)]
  refine integral_congr fun t _ ↦ ?_
  simp only [riesz, simple, cpow_add _ _ h, cpow_one]
  field_simp [h₀ t, h₁ t]
  ring

/-- Specialize `split` to a horizontal line at nonzero height. -/
private lemma split_horiz (hy : 0 < y) {t : ℝ} (ht : t ≠ 0) (a b : ℝ) :
    horizontal (riesz y) a b t = horizontal (simple y) a b t -
      horizontal (simple y) (a + 1) (b + 1) t / y := by
  unfold horizontal
  rw [← integral_comp_add_right (fun u : ℝ ↦ simple y (u + t * I)) 1]
  have e (u : ℝ) : (↑(u + 1) : ℂ) + t * I = ↑u + t * I + 1 := by push_cast; ring
  simp_rw [e]
  refine split hy (by fun_prop) ?_ ?_ _ _
  · intro u h
    exact ht (by simpa using congrArg Complex.im h)
  · intro u h
    exact ht (by simpa using congrArg Complex.im h)

/-- Specialize `split` to a vertical line with real part different from $0$ and $-1$. -/
private lemma split_vert (hy : 0 < y) (hc : c ≠ 0) (hc' : c + 1 ≠ 0) (T : ℝ) :
    vertical (riesz y) c T = vertical (simple y) c T -
      vertical (simple y) (c + 1) T / y := by
  unfold vertical
  have e (t : ℝ) : (↑(c + 1) : ℂ) + t * I = ↑c + t * I + 1 := by push_cast; ring
  simp_rw [e]
  refine split hy (by fun_prop) ?_ ?_ _ _
  · intro u h
    exact hc (by simpa using congrArg Complex.re h)
  · intro u h
    exact hc' (by simpa using congrArg Complex.re h)

private lemma split_rect (hy : 0 < y) (ha : a ≠ 0) (ha' : a + 1 ≠ 0)
    (hb : b ≠ 0) (hb' : b + 1 ≠ 0) (hT : 0 < T) :
    rect (riesz y) a b T = rect (simple y) a b T - rect (simple y) (a + 1) (b + 1) T / y := by
  unfold rect
  rw [split_horiz hy (neg_ne_zero.mpr hT.ne'), split_horiz hy hT.ne',
    split_vert hy ha ha', split_vert hy hb hb']
  ring

/-- Apply `rect_identity_gt_one` to both rectangles in `split_rect` for $y,c>0$ and $T ≥ 4$,
with the left edge at $-T$. -/
private lemma rect_left (hy : 0 < y) (hc : 0 < c) (hT : 4 ≤ T) :
    rect (riesz y) (-T) c T = I * (2 * Real.pi * (1 - 1 / (y : ℂ))) := by
  have ht : 0 < T := by linarith
  have h (u v : ℝ) (hu : u < 0) (hv : 0 < v) :
      rect (simple y) u v T = 2 * Real.pi * I := by
    simpa only [neg_neg, rect, vertical, horizontal, simple] using
      rect_identity_gt_one hy (neg_pos.mpr hu) hv ht
  rw [split_rect hy (by linarith) (by linarith) hc.ne' (by linarith) ht,
    h _ _ (by linarith) hc, h _ _ (by linarith) (by linarith)]
  ring

/-- For $y>0$, $0<c ≤ 2$, and $T ≥ 4$, `rect_identity_lt_one` gives zero on both rectangles in
`split_rect` with vertical sides at $T,c$ before translation. -/
private lemma rect_right (hy : 0 < y) (hc : 0 < c) (hu : c ≤ 2) (hT : 4 ≤ T) :
    rect (riesz y) T c T = 0 := by
  have ht : 0 < T := by linarith
  have h (u v : ℝ) (hu : 0 < u) (hv : u < v) : rect (simple y) v u T = 0 := by
    have h' : rect (simple y) u v T = 0 := rect_identity_lt_one hy hv hu ht
    unfold rect horizontal at *
    rw [integral_symm u v, integral_symm u v]
    linear_combination -h'
  rw [split_rect hy ht.ne' (by linarith) hc.ne' (by linarith) ht,
    h _ _ hc (by linarith), h _ _ (by linarith) (by linarith), zero_div, sub_zero]

/-- For $y>0$ and $|s| ≥ T ≥ 4$, the first Riesz kernel has norm at most $2y^{\Re s}/T^2$. -/
public theorem norm_riesz_le {s : ℂ} (hy : 0 < y) (hT : 4 ≤ T) (hs : T ≤ ‖s‖) :
    ‖riesz y s‖ ≤ 2 * y ^ s.re / T ^ 2 := by
  have ht : 0 < T := by linarith
  have h₁ : T / 2 ≤ ‖s + 1‖ := by
    have h := norm_sub_le (s + 1) 1
    rw [add_sub_cancel_right, norm_one] at h
    linarith
  rw [riesz, norm_div, norm_mul, norm_cpow_ofReal hy, Real.rpow_def_of_pos hy, mul_comm s.re]
  have hmul := mul_le_mul hs h₁ (by positivity) (norm_nonneg _)
  refine (div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) hmul).trans_eq ?_
  field_simp

private lemma close (hy : 0 < y) (hT : 4 ≤ T) (ha : |a| = T) (hc : |c| ≤ T)
    (hpow : ∀ u ∈ uIcc a c, y ^ u ≤ y ^ c) (m : ℂ)
    (hr : rect (riesz y) a c T = I * m) :
    ‖vertical (riesz y) c T - m‖ ≤ 12 * y ^ c / T := by
  have ht : 0 < T := by linarith
  have hyc := Real.rpow_pos_of_pos hy c
  have hnorm (u t : ℝ) (hu : u ∈ uIcc a c) (h : T ≤ ‖(u : ℂ) + t * I‖) :
      ‖riesz y (u + t * I)‖ ≤ 2 * y ^ c / T^2 := by
    refine (norm_riesz_le hy hT h).trans ?_
    simp only [add_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hpow u hu) (by norm_num)) (by positivity)
  have hlen : |c - a| ≤ 2 * T := by linarith [abs_sub c a]
  have hh (t : ℝ) (ht' : |t| = T) : ‖horizontal (riesz y) a c t‖ ≤ 4 * y ^ c / T := by
    refine (norm_integral_le_of_norm_le_const (C := 2 * y ^ c / T^2) ?_).trans ?_
    · intro u hu
      refine hnorm u t (uIoc_subset_uIcc hu) ?_
      simpa [ht'] using abs_im_le_norm ((u : ℂ) + t * I)
    · refine (mul_le_mul_of_nonneg_left hlen (by positivity : 0 ≤ 2 * y ^ c / T^2)).trans_eq ?_
      field_simp
      ring
  have hv : ‖vertical (riesz y) a T‖ ≤ 4 * y ^ c / T := by
    refine (norm_integral_le_of_norm_le_const (C := 2 * y ^ c / T^2) ?_).trans_eq ?_
    · intro t _
      refine hnorm a t left_mem_uIcc ?_
      simpa [ha] using abs_re_le_norm ((a : ℂ) + t * I)
    · rw [abs_of_pos (by linarith : 0 < T - -T)]
      field_simp
      ring
  have e : I * (vertical (riesz y) c T - m) = I * vertical (riesz y) a T -
      (horizontal (riesz y) a c (-T) - horizontal (riesz y) a c T) := by
    unfold rect at hr
    linear_combination hr
  have h := norm_sub_le (I * vertical (riesz y) a T)
    (horizontal (riesz y) a c (-T) - horizontal (riesz y) a c T)
  rw [← e, norm_mul, norm_I, one_mul, norm_mul, norm_I, one_mul] at h
  refine h.trans ((add_le_add hv ((norm_sub_le _ _).trans (add_le_add
    (hh (-T) (by rw [abs_neg, abs_of_pos ht])) (hh T (abs_of_pos ht))))).trans_eq ?_)
  ring

/-- For $y>0$ (including $y=1$), $0<c ≤ 2$, and $T ≥ 4$, the integral of the first Riesz
kernel along $c+it$ in height measure from $-T$ to $T$ differs from $2π\max(1-1/y,0)$ by at
most $12y^c/T$. The two contour closures use `rect_identity_gt_one` and
`rect_identity_lt_one`. -/
public theorem smoothed_perron (hy : 0 < y) (hc : 0 < c) (hu : c ≤ 2) (hT : 4 ≤ T) :
    ‖vertical (riesz y) c T - 2 * Real.pi * (max (1 - 1 / y) 0 : ℝ)‖ ≤ 12 * y ^ c / T := by
  have ht : 0 < T := by linarith
  have hc' : |c| ≤ T := by rw [abs_of_pos hc]; linarith
  rcases le_total 1 y with h | h
  · refine close hy hT (a := -T) (by rw [abs_neg, abs_of_pos ht]) hc' ?_ _ ?_
    · intro u hu
      rw [uIcc_of_le (by linarith : -T ≤ c)] at hu
      exact Real.rpow_le_rpow_of_exponent_le h hu.2
    · rw [rect_left hy hc hT, max_eq_left (by rw [sub_nonneg, div_le_iff₀ hy]; linarith)]
      push_cast
      rfl
  · refine close hy hT (abs_of_pos ht) hc' ?_ _ ?_
    · intro u hu
      rw [uIcc_of_ge (by linarith : c ≤ T)] at hu
      exact Real.rpow_le_rpow_of_exponent_ge hy h hu.1
    · rw [rect_right hy hc hu hT, max_eq_right (by rw [sub_nonpos, le_div_iff₀ hy]; linarith)]
      simp

end PerronKernel
