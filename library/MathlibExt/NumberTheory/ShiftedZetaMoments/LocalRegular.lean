/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ShiftedZetaMoments.LocalZeros
public import MathlibExt.NumberTheory.ShiftedZetaMoments.RegularError

/-!
# Bounds on the regular part of the logarithmic derivative

On a rectangle strictly to the right of the critical line and above the real axis, subtract the
simple fractions of the zeros near the central ordinate. Under the Riemann hypothesis the
difference is holomorphic. The local disk estimate controls it near the central ordinate. For
the rest of the rectangle we use a second local expansion centered at the ordinate in question
or a bound from absolute convergence.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.ShiftedZetaMoments

open Complex Set Metric RectilinearRectangle
open scoped Interval

variable {H v l R : ℝ} {Z : Finset ℂ} {s z : ℂ}

/-- Under the Riemann hypothesis, zeta does not vanish at any point strictly to the right of
the critical line other than the pole. -/
theorem zeta_ne_zero (rh : RiemannHypothesis) (hs : 1 / 2 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s ≠ 0 := by
  intro hz
  refine hs.ne' (rh s hz ?_ hs1)
  rintro ⟨n, rfl⟩
  norm_num at hs
  linarith [Nat.cast_nonneg (α := ℝ) n]

/-- Off the pole and zeros of zeta, its negative logarithmic derivative is differentiable. -/
theorem neg_logDeriv_differentiableAt (hs1 : s ≠ 1) (hn : riemannZeta s ≠ 0) :
    DifferentiableAt ℂ (-logDeriv riemannZeta) s := by
  have h := analyticOn_riemannZeta s hs1
  exact (h.deriv.div h hn).differentiableAt.neg

/-- The sum of the simple fractions of the logarithmic derivative of zeta at the points
of `Z`, weighted by their natural analytic orders. -/
noncomputable def principal (Z : Finset ℂ) (s : ℂ) : ℂ :=
  ∑ a ∈ Z, (analyticOrderNatAt riemannZeta a : ℂ) / (s - a)

/-- For `LocalZeros v H Z` and `l ≥ 1`, at horizontal distance at least `1 / (2l)` to the right
of the critical line the sum of simple fractions has norm at most `2 l H`. -/
theorem LocalZeros.norm_principal (h : LocalZeros v H Z) (hl : 1 ≤ l)
    (hs : 1 ≤ 2 * l * (s.re - 1 / 2)) : ‖principal Z s‖ ≤ 2 * l * H := by
  have hl' : 0 < 2 * l := by linarith
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ a ∈ Z, 2 * l * (analyticOrderNatAt riemannZeta a : ℝ) := by
      refine Finset.sum_le_sum fun a ha => ?_
      have hd : 1 ≤ 2 * l * ‖s - a‖ := by
        refine hs.trans (mul_le_mul_of_nonneg_left ?_ hl'.le)
        simpa [h.critical a ha] using re_le_norm (s - a)
      have hp : 0 < ‖s - a‖ := pos_of_mul_pos_right (zero_lt_one.trans_le hd) hl'.le
      rw [norm_div, norm_natCast, div_le_iff₀ hp]
      nlinarith [mul_le_mul_of_nonneg_right hd
        (Nat.cast_nonneg (α := ℝ) (analyticOrderNatAt riemannZeta a))]
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (by simpa [Nat.cast_sum] using h.count) hl'.le

/-- For `LocalZeros v H Z`, `l ≥ 1`, and `H ≥ 0`, suppose `s` has distance at least
`1 / (2l)` to the right of the critical line and `ζ(s) ≠ 0`. If the local estimates hold at
height `im s` with the same bound `H`, and the logarithmic derivative has norm at most `H`
throughout `re z ≥ 2`, then subtracting the simple fractions at height `v` leaves a remainder
at `s` of norm at most `8 l H`. -/
theorem LocalZeros.far_bound (h : LocalZeros v H Z) (hl : 1 ≤ l) (hH : 0 ≤ H)
    (hs : 1 ≤ 2 * l * (s.re - 1 / 2)) (hn : riemannZeta s ≠ 0)
    (hz : ∃ Y, LocalZeros s.im H Y)
    (hab : ∀ z : ℂ, 2 ≤ z.re → ‖logDeriv riemannZeta z‖ ≤ H) :
    ‖-logDeriv riemannZeta s + principal Z s‖ ≤ 8 * l * H := by
  have hh := mul_le_mul_of_nonneg_right hl hH
  refine (norm_add_le _ _).trans ?_
  rw [norm_neg]
  have hp := h.norm_principal hl hs
  by_cases he : 2 ≤ s.re
  · linarith [hab s he]
  have hs' : 1 / 2 < s.re := by
    nlinarith [show (0 : ℝ) < l by linarith]
  have hmem : s ∈ closedBall (2 + s.im * I : ℂ) (7 / 4) := by
    rw [mem_closedBall, dist_eq_norm]
    have eq : s - (2 + s.im * I) = ((s.re - 2 : ℝ) : ℂ) := by
      rw [ofReal_sub]; push_cast; linear_combination -(re_add_im s)
    rw [eq, norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  obtain ⟨Y, hy⟩ := hz
  have hy' : ‖logDeriv riemannZeta s - principal Y s‖ ≤ H := hy.remainder _ hmem hn
  linarith [norm_le_norm_sub_add (logDeriv riemannZeta s) (principal Y s),
    hy.norm_principal hl hs]

/-- Under the Riemann hypothesis, take `l ≥ 1`, `R ≥ exp(2l)`, `1/2 + 1/l ≤ re s ≤ 2`,
and `im s > R`. Suppose `H ≥ 0` bounds the local estimates at all ordinates within `R` of
`im s` and bounds the logarithmic derivative in norm for real parts at least two. For the set
`Z` supplied at `im s`, add its simple fractions to the negative logarithmic derivative, translate
by `s`, and multiply by `exp(l w)`. The vertical error is then at most
`48 H + 168 l H exp(-l ((re s - 1/2) / 2))`. -/
theorem LocalZeros.regular_bound (h : LocalZeros s.im H Z) (rh : RiemannHypothesis)
    (hl : 1 ≤ l) (hR : Real.exp (2 * l) ≤ R) (hH : 0 ≤ H)
    (hs : 1 / 2 + 1 / l ≤ s.re) (hs' : s.re ≤ 2) (hi : R < s.im)
    (hz : ∀ u : ℝ, |u - s.im| ≤ R → ∃ Y, LocalZeros u H Y)
    (hab : ∀ z : ℂ, 2 ≤ z.re → ‖logDeriv riemannZeta z‖ ≤ H) :
    ‖verticalError R (fun w =>
        (-logDeriv riemannZeta (s + w) + principal Z (s + w)) * exp (l * w))‖ ≤
      48 * H + 168 * l * H * Real.exp (-l * ((s.re - 1 / 2) / 2)) := by
  let d := (s.re - 1 / 2) / 2
  have heq : 2 * d = s.re - 1 / 2 := by unfold d; ring
  have hl' : 0 < l := by linarith
  have hd : 0 < d := by unfold d; linarith [one_div_pos.mpr hl']
  have hd' : 1 ≤ 2 * l * d := by
    unfold d
    nlinarith [(div_le_iff₀ hl').mp (show 1 / l ≤ s.re - 1 / 2 by linarith)]
  have hr : 1 ≤ R := (Real.one_le_exp (by positivity)).trans hR
  let U : Set ℂ := {w | 1 / 2 < (s + w).re ∧ 0 < (s + w).im}
  have hopen : IsOpen U := (isOpen_lt continuous_const (by fun_prop :
    Continuous (fun w : ℂ => (s + w).re))).inter (isOpen_lt continuous_const (by fun_prop :
      Continuous (fun w : ℂ => (s + w).im)))
  have hsub : (ofBounds (-d) 2 (-R) R).carrier ⊆ U := by
    intro w hw
    rw [carrier, Complex.Rectangle, mem_reProdIm, ofBounds_first_re, ofBounds_second_re,
      ofBounds_first_im, ofBounds_second_im, uIcc_of_le (by linarith : -d ≤ 2),
      uIcc_of_le (by linarith : -R ≤ R), mem_Icc, mem_Icc] at hw
    change 1 / 2 < (s + w).re ∧ 0 < (s + w).im
    simp only [add_re, add_im]
    constructor <;> linarith [hw.1.1, hw.2.1]
  have hn (w) (hw : w ∈ U) : s + w ≠ 1 := by
    have h' := hw.2
    intro he
    simp [he] at h'
  have hf : DifferentiableOn ℂ
      (fun w => -logDeriv riemannZeta (s + w) + principal Z (s + w)) U := by
    intro w hw
    apply DifferentiableAt.differentiableWithinAt
    have hD := neg_logDeriv_differentiableAt (hn w hw) (zeta_ne_zero rh hw.1 (hn w hw))
    refine (hD.comp w (differentiableAt_const s |>.add differentiableAt_id)).add ?_
    refine DifferentiableAt.fun_sum fun a ha => DifferentiableAt.fun_div
      (by fun_prop) (by fun_prop) (sub_ne_zero.mpr ?_)
    intro he
    exact hw.1.ne' (he ▸ h.critical a ha)
  refine regular_error hl hd (by linarith) hd' hH hR hopen hsub hf ?_ ?_
  · intro x hx y hy
    have hw : s + (x + y * I) ≠ 1 := by
      intro he
      have he' := congrArg im he
      simp at he'
      linarith [hy.1]
    have hsx : 1 / 2 < (s + (x + y * I)).re := by
      norm_num
      linarith [hx.1]
    refine h.far_bound hl hH ?_ (zeta_ne_zero rh hsx hw) (hz _ ?_) hab
    · refine hd'.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      norm_num
      linarith [hx.1]
    · simpa using abs_le.mpr hy
  · intro y hy
    let z := s + (-d + y * I)
    have hrz : z.re = s.re - d := by simp [z, sub_eq_add_neg]
    have hiz : z.im = s.im + y := by simp [z]
    have hmem : z ∈ closedBall (2 + s.im * I : ℂ) (7 / 4) := by
      rw [mem_closedBall, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (by norm_num),
        ← normSq_eq_norm_sq, normSq_apply]
      norm_num [hrz, hiz]
      nlinarith [mul_nonneg (by linarith : 0 ≤ s.re - d - 1 / 2)
        (by linarith : 0 ≤ 2 - (s.re - d)),
        sq_le_sq.mpr (hy.trans (le_abs_self _))]
    have hne : z ≠ 1 := by
      intro he
      rw [he, one_im] at hiz
      linarith [(abs_le.mp hy).1]
    rw [neg_add_eq_sub, norm_sub_rev]
    exact h.remainder z hmem (zeta_ne_zero rh (by linarith) hne)

end MathlibExt.NumberTheory.ShiftedZetaMoments
