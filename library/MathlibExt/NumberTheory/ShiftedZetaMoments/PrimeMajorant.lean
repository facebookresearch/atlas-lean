/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ShiftedZetaMoments.LogSeries
public import MathlibExt.NumberTheory.ShiftedZetaMoments.SmoothedRectangle
import MathlibExt.NumberTheory.ShiftedZetaMoments.Horizontal
import MathlibExt.NumberTheory.ShiftedZetaMoments.Endpoint
import Mathlib.Analysis.Complex.RealDeriv

/-!
# A finite prime-power majorant for the log norm of zeta

Under the Riemann hypothesis the smoothed explicit inequality can be integrated from
`1/2 + 1/l` to two. The signed zero sum at the left endpoint absorbs the integral of
the inverse squared distances. At nonzero values of zeta on the critical line, a second
horizontal comparison then gives an upper bound by a smoothed prime-power sum and an error
of size `O(log T / l)`, uniformly for `2 ≤ l ≤ log T / 10` and `T/2 ≤ v ≤ 5T/2` for large `T`.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.ShiftedZetaMoments

open Complex ArithmeticFunction Set Filter

/-- The smoothed sum of the logarithmic coefficients at `1/2 + 1/l + i v`, divided by `l`. -/
noncomputable def logPoly (l v : ℝ) : ℂ :=
  smoothedSum logCoeff (((1 / 2 + 1 / l : ℝ) : ℂ) + v * I) l / l

variable {v l H R : ℝ} {Z : Finset ℂ}

private lemma horizontal_comparison (h : LocalZeros v H Z) (rh : RiemannHypothesis)
    (hl : 2 ≤ l) (hR : 4 ≤ R) (hE : Real.exp (2 * l) ≤ R) (hH : 0 ≤ H)
    (hi : R < v) (hz : ∀ u : ℝ, |u - v| ≤ R → ∃ Y, LocalZeros u H Y)
    (hab : ∀ z : ℂ, 2 ≤ z.re → ‖logDeriv riemannZeta z‖ ≤ H)
    (hM : (∑' n, ‖LSeries.term (fun k => (vonMangoldt k : ℂ)) 2 n‖) ≤ H)
    (hA : l * ∑' n, ‖LSeries.term 1 2 n‖ ≤ H) :
    l * Real.log ‖riemannZeta (((1 / 2 + 1 / l : ℝ) : ℂ) + v * I)‖ ≤
      (smoothedSum logCoeff (((1 / 2 + 1 / l : ℝ) : ℂ) + v * I) l).re + 512 * H := by
  let s := fun t : ℝ => (t : ℂ) + v * I
  let x : ℝ := 1 / 2 + 1 / l
  have hl' : 0 < l := by linarith
  have hx : 1 / 2 < x := lt_add_of_pos_right _ (by positivity)
  have hx' : x ≤ 2 := by
    unfold x
    linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hl]
  have h1 (t) : s t ≠ 1 := by
    intro e
    have := congrArg im e
    simp [s] at this
    linarith
  have hn (t) (ht : x ≤ t) : riemannZeta (s t) ≠ 0 :=
    zeta_ne_zero rh (by simpa [s] using hx.trans_le ht) (h1 t)
  have h2 : 2 ≤ (s 2).re := by simp [s]
  refine endpoint_bound (L := fun t => Real.log ‖riemannZeta (s t)‖)
    (h := fun t => (-logDeriv riemannZeta (s t)).re)
    (p := fun t => (smoothedSum logCoeff (s t) l).re)
    (by linarith) hx.le hx' hH (inverseSquares_nonneg Z (s x)) ?_ ?_ ?_ ?_ ?_
  · intro t ht
    have hst : (s t).re = t := by simp [s]
    have hsi : (s t).im = v := by simp [s]
    have he := neg_logDeriv_differentiableAt (h1 t) (hn t ht.1)
    have hg := horizontal_log_norm (x := t) (z := v * I)
      (differentiableAt_riemannZeta (h1 t)) (hn t ht.1)
    have hder := he.hasDerivAt.comp (t : ℂ) ((hasDerivAt_id' (t : ℂ)).add_const (v * I))
    have hp := (hasDerivAt_smoothedSum logCoeff l (s t)).comp (t : ℂ)
      ((hasDerivAt_id' (t : ℂ)).add_const (v * I))
    refine ⟨(deriv (-logDeriv riemannZeta) (s t)).re,
      (smoothedSum (fun n => (vonMangoldt n : ℂ)) (s t) l).re, ?_, ?_, ?_, ?_⟩
    · simpa [s] using hg
    · simpa only [Function.comp_apply, Pi.neg_apply, mul_one] using hder.real_of_complex
    · simpa only [Function.comp_apply, logMul_logCoeff, mul_one, neg_re] using hp.real_of_complex
    · have hv : LocalZeros (s t).im H Z := by rwa [hsi]
      have hs := hv.smoothed_bound rh (by linarith) hR hE hH (by rw [hst]; exact ht.1)
        (by rw [hst]; exact ht.2) (by rwa [hsi]) (by rwa [hsi]) hab hM
      rw [hst] at hs
      exact hs.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (h.inverseSquares_le hx ht.1) (Real.exp_pos _).le))
  · have hb := h.horizontal hx.le hx' (hn x le_rfl)
    rw [show x - 1 / 2 = 1 / l by unfold x; ring, one_div, inv_mul_eq_div] at hb
    exact hb
  · have hs := LSeriesSummable_one_iff.mpr (by norm_num : 1 < (2 : ℂ).re)
    have hb := norm_LSeries_le_of_re_le hs (show (2 : ℂ).re ≤ (s 2).re by simpa using h2)
    rw [LSeries_one_eq_riemannZeta (by linarith)] at hb
    have hlog := Real.log_le_sub_one_of_pos (norm_pos_iff.mpr (hn 2 hx'))
    exact (mul_le_mul_of_nonneg_left (hlog.trans ((sub_le_self _ zero_le_one).trans hb))
      hl'.le).trans hA
  · exact (neg_le_abs _).trans ((abs_re_le_norm _).trans ((norm_log_sum_le hl'.le h2).trans hA))
  · simpa using ((re_le_norm _).trans (hab (s 2) h2))

/-- Increasing the common bound for the zero count and the logarithmic derivative remainder
preserves `LocalZeros` at the same height with the same finite set. -/
theorem LocalZeros.mono {K : ℝ} (h : LocalZeros v H Z) (hk : H ≤ K) : LocalZeros v K Z :=
  ⟨h.mem_iff, h.critical, h.positive, h.count.trans hk,
    fun s hs hn => (h.remainder s hs hn).trans hk⟩

/-- Under the Riemann hypothesis, there is an absolute constant `C > 0` such that for every
sufficiently large `T`, every `T/2 ≤ v ≤ 5T/2` at which zeta is nonzero on the critical line,
and every `2 ≤ l ≤ log T / 10`, its log norm there is bounded by the real part of
`logPoly l v` plus `C log T / l`. -/
theorem exists_log_majorant (rh : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ v l : ℝ,
      T / 2 ≤ v → v ≤ 5 * T / 2 → 2 ≤ l → l ≤ Real.log T / 10 →
      riemannZeta (1 / 2 + v * I) ≠ 0 →
      Real.log ‖riemannZeta (1 / 2 + v * I)‖ ≤ (logPoly l v).re + C * Real.log T / l := by
  obtain ⟨C, hC, hlocal⟩ := exists_localZeros rh
  obtain ⟨K, hK, hab⟩ := exists_zeta_bounds (b := 2) (by norm_num)
  let A := ∑' n, ‖LSeries.term 1 2 n‖
  let M := ∑' n, ‖LSeries.term (fun k => (vonMangoldt k : ℂ)) 2 n‖
  have hA : 0 ≤ A := tsum_nonneg fun _ => norm_nonneg _
  have hM : 0 ≤ M := tsum_nonneg fun _ => norm_nonneg _
  let B := C + K + A + M
  have hB : 0 < B := by unfold B; positivity
  refine ⟨513 * B, by positivity, ?_⟩
  filter_upwards [hlocal, eventually_ge_atTop 32] with T ht hT
  intro v l hv hv' hl hl' hn
  let H := B * Real.log T
  have hl0 : 0 < l := by linarith
  have hL : 1 ≤ Real.log T := by linarith
  have hH : B ≤ H := le_mul_of_one_le_right hB.le hL
  have hHL : 0 < H := hB.trans_le hH
  have hE : Real.exp (2 * l) ≤ T / 8 := by
    have ht' : 0 < T := by linarith
    rw [← Real.le_log_iff_exp_le (by positivity), Real.log_div ht'.ne' (by norm_num)]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 8)]
  have hfar (u : ℝ) (hu : |u - v| ≤ T / 8) : ∃ Y, LocalZeros u H Y := by
    obtain ⟨hu₁, hu₂⟩ := abs_le.mp hu
    obtain ⟨Y, hy⟩ := ht u (by linarith) (by linarith)
    exact ⟨Y, hy.mono (mul_le_mul_of_nonneg_right (by unfold B; linarith) (by linarith))⟩
  obtain ⟨Z, hZ⟩ := hfar v (by rw [sub_self, abs_zero]; linarith)
  have hK' (z : ℂ) (hz : 2 ≤ z.re) : ‖logDeriv riemannZeta z‖ ≤ H :=
    (hab z hz).2.trans ((by unfold B; linarith : K ≤ B).trans hH)
  have hM' : M ≤ H := (by unfold B; linarith : M ≤ B).trans hH
  have hA' : l * A ≤ H := by
    rw [mul_comm]
    exact mul_le_mul (by unfold B; linarith) (by linarith) hl0.le hB.le
  have he := horizontal_comparison hZ rh hl (by linarith) hE hHL.le (by linarith)
    hfar hK' hM' hA'
  have hx := hZ.from_critical (x := 1 / 2 + 1 / l) rh (by linarith) hn
    (by linarith [one_div_pos.mpr hl0])
    (by linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hl])
  rw [add_sub_cancel_left] at hx
  have he' := mul_le_mul_of_nonneg_left hx hl0.le
  rw [mul_add, ← mul_assoc, mul_comm l H, mul_assoc H, mul_one_div, div_self hl0.ne',
    mul_one] at he'
  rw [logPoly, div_ofReal_re, ← add_div, le_div_iff₀ hl0]
  unfold H at he he'
  linarith

end MathlibExt.NumberTheory.ShiftedZetaMoments
