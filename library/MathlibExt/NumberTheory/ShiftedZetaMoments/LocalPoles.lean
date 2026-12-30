/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ShiftedZetaMoments.LocalRegular
public import MathlibExt.NumberTheory.ShiftedZetaMoments.PoleError
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.NumberTheory.LSeries.Nonvanishing

/-!
# The contribution of local zeros to the vertical error

Under the hypotheses of `LocalZeros.regular_bound`, with truncation height `R ≥ 4`,
adding the local poles back costs at most `32 H` plus an exponentially damped sum of
inverse squared distances with the actual multiplicities. Only the zeros within the
local disk occur in this sum.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.ShiftedZetaMoments

open Complex

/-- The sum of inverse squared distances to the points of `Z`, weighted by their natural
orders as zeros of zeta. A term at distance zero uses the convention of division by zero. -/
noncomputable def inverseSquares (Z : Finset ℂ) (s : ℂ) : ℝ :=
  ∑ a ∈ Z, (analyticOrderNatAt riemannZeta a : ℝ) / ‖s - a‖ ^ 2

variable {H l R : ℝ} {Z : Finset ℂ} {s : ℂ}

private lemma pole_sum_bound (h : LocalZeros s.im H Z)
    (hl : 0 ≤ l) (hR : 4 ≤ R) (hE : Real.exp (2 * l) ≤ R)
    (hs : 1 / 2 < s.re) (hs' : s.re ≤ 2) :
    ‖verticalError R (fun w => principal Z (s + w) * exp (l * w))‖ ≤
      32 * H + 2 * Real.pi * Real.exp (-l * (s.re - 1 / 2)) * inverseSquares Z s := by
  let m := fun a => analyticOrderNatAt riemannZeta a
  let F := fun a w : ℂ => (m a : ℂ) * ((w + (s - a))⁻¹ * exp (l * w))
  have he : (fun w => principal Z (s + w) * exp (l * w)) = fun w => ∑ a ∈ Z, F a w := by
    funext w
    rw [principal, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [show s + w - a = w + (s - a) by ring, div_eq_mul_inv, mul_assoc]
  have hne (a) (ha : a ∈ Z) (w : ℂ) (hw : 0 ≤ w.re) : w + (s - a) ≠ 0 := by
    intro e
    have hr := congrArg re e
    rw [add_re, sub_re, h.critical a ha, zero_re] at hr
    linarith
  have hd (a) (ha : a ∈ Z) : DifferentiableAt ℂ (F a) 0 := by
    have hn := hne a ha 0 le_rfl
    unfold F
    fun_prop
  have hc (a) (ha : a ∈ Z) : Continuous fun t : ℝ => F a (2 + t * I) := by
    have hn (t : ℝ) := hne a ha (2 + t * I) (by norm_num)
    unfold F
    fun_prop
  rw [he, verticalError_sum hd hc]
  refine (norm_sum_le _ _).trans ?_
  let D := 2 * Real.pi * Real.exp (-l * (s.re - 1 / 2))
  calc
    _ ≤ ∑ a ∈ Z, (32 * (m a : ℝ) + D * ((m a : ℝ) / ‖s - a‖ ^ 2)) := by
      refine Finset.sum_le_sum fun a ha => ?_
      have hb : (s - a).re = s.re - 1 / 2 := by rw [sub_re, h.critical a ha]
      have hi : |(s - a).im| ≤ 2 := by
        have hmem := ((h.mem_iff a).mp ha).1
        rw [Metric.mem_closedBall, dist_eq_norm] at hmem
        have hy := (abs_im_le_norm _).trans hmem
        simp at hy
        rw [sub_im, abs_sub_comm]
        exact hy.trans (by norm_num)
      have hp := norm_pole_error hl hR hE (b := s - a) (by linarith) (by linarith) hi
      rw [hb] at hp
      unfold F
      rw [verticalError_const_mul, norm_mul, Complex.norm_natCast]
      refine (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _)).trans_eq ?_
      unfold D
      ring
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      exact add_le_add (mul_le_mul_of_nonneg_left (by simpa [m] using h.count) (by norm_num))
        le_rfl

/-- Under the Riemann hypothesis let `1 ≤ l`, `4 ≤ R`, `exp(2l) ≤ R`,
`1/2 + 1/l ≤ re s ≤ 2`, and `im s > R`. Suppose `H ≥ 0` bounds the local estimates within
`R` of `im s` and the norm of the logarithmic derivative for real parts at least two.
Take `Z` satisfying `LocalZeros s.im H Z`. The vertical error for the translated negative
logarithmic derivative with exponential weight
is bounded by `80 H + 168 l H exp(-l (re s - 1/2) / 2)` plus
`2π exp(-l (re s - 1/2))` times the inverse squared distance sum at `s` for the local set `Z`. -/
theorem LocalZeros.vertical_bound (h : LocalZeros s.im H Z) (rh : RiemannHypothesis)
    (hl : 1 ≤ l) (hR : 4 ≤ R) (hE : Real.exp (2 * l) ≤ R) (hH : 0 ≤ H)
    (hs : 1 / 2 + 1 / l ≤ s.re) (hs' : s.re ≤ 2) (hi : R < s.im)
    (hz : ∀ u : ℝ, |u - s.im| ≤ R → ∃ Y, LocalZeros u H Y)
    (hab : ∀ z : ℂ, 2 ≤ z.re → ‖logDeriv riemannZeta z‖ ≤ H) :
    ‖verticalError R (fun w => -logDeriv riemannZeta (s + w) * exp (l * w))‖ ≤
      80 * H + 168 * l * H * Real.exp (-l * ((s.re - 1 / 2) / 2)) +
      2 * Real.pi * Real.exp (-l * (s.re - 1 / 2)) * inverseSquares Z s := by
  have hl' : 0 < l := by linarith
  have hs0 : 1 / 2 < s.re := by linarith [one_div_pos.mpr hl']
  let f := fun w : ℂ => -logDeriv riemannZeta (s + w) * exp (l * w)
  let g := fun w : ℂ => principal Z (s + w) * exp (l * w)
  have hd (w : ℂ) (hw : w = 0 ∨ w.re = 2) :
      DifferentiableAt ℂ f w ∧ DifferentiableAt ℂ g w := by
    have hw' : 1 / 2 < (s + w).re := by rcases hw with rfl|hw <;> simp <;> linarith
    have hn : s + w ≠ 1 := by
      intro e
      rcases hw with rfl | hw
      · have := congrArg im e
        simp at this
        linarith
      · have := congrArg re e
        rw [add_re, hw, one_re] at this
        linarith
    have hd' := neg_logDeriv_differentiableAt hn (zeta_ne_zero rh hw' hn)
    constructor
    · exact (hd'.comp w (differentiableAt_const s |>.add differentiableAt_id)).mul (by fun_prop)
    · refine DifferentiableAt.mul ?_ (by fun_prop)
      refine DifferentiableAt.fun_sum fun a ha => DifferentiableAt.fun_div
        (by fun_prop) (by fun_prop) (sub_ne_zero.mpr ?_)
      intro e
      exact hw'.ne' (e ▸ h.critical a ha)
  have hc (t : ℝ) := hd (2 + t * I) (.inr (by simp))
  have ha := verticalError_add (R := R) (hd 0 (.inl rfl)).1 (hd 0 (.inl rfl)).2
    (continuous_iff_continuousAt.mpr (fun t => (hc t).1.continuousAt.comp
      (f := fun y : ℝ => (2 : ℂ) + y * I) (by fun_prop)))
    (continuous_iff_continuousAt.mpr (fun t => (hc t).2.continuousAt.comp
      (f := fun y : ℝ => (2 : ℂ) + y * I) (by fun_prop)))
  have he : verticalError R f =
      verticalError R (fun w => (-logDeriv riemannZeta (s + w) + principal Z (s + w)) *
        exp (l * w)) - verticalError R g := by
    simp only [add_mul]
    exact sub_eq_iff_eq_add.mpr ha |>.symm
  change ‖verticalError R f‖ ≤ _
  rw [he]
  refine (norm_sub_le _ _).trans ?_
  linarith [h.regular_bound rh hl hE hH hs hs' hi hz hab,
    show ‖verticalError R g‖ ≤ _ from pole_sum_bound h hl'.le hR hE hs0 hs']

end MathlibExt.NumberTheory.ShiftedZetaMoments
