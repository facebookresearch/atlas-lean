/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.SelbergClassDerivativeAPointsLandauDiskData
public import MathlibExt.NumberTheory.SelbergClassDerivativeAPointsLandauEdges

/-!
# The upper horizontal edge of the Landau contour

Bound the integral of each removed pole before estimating the sum, so the bound is uniform
even if a zero is very close to the edge.
-/

open Complex Set Metric MeasureTheory

namespace MetaMathlibExt.HasLandauDiskBounds

/-- For a function satisfying the disk estimates, at any height `V ≥ T, 100d`
with `d ≥ B-A+1` where the horizontal segment from `A+iV` to `B+iV` contains no zeros and
the function is analytic, the integral of `x^z f'/f` along the segment is `O(log V)`.
Here `A ≤ B`, `A+1 ≤ E₂`, `E₁+1 ≤ B` and `x > 1`. -/
public theorem exists_norm_top_integral_le {f : ℂ → ℂ} {A B E₂ E₁ T C d x : ℝ}
    (h : HasLandauDiskBounds f B E₂ E₁ T C) (hx : 1 < x)
    (ha : A + 1 ≤ E₂) (hb : E₁ + 1 ≤ B) (hab : A ≤ B) (hd : B - A + 1 ≤ d) :
    ∃ K : ℝ, ∀ V : ℝ, T ≤ V → 100 * d ≤ V →
      (∀ z : ℂ, A ≤ z.re → z.re ≤ B → z.im = V → AnalyticAt ℂ f z ∧ f z ≠ 0) →
      ‖∫ t in A..B, (x : ℂ) ^ ((t : ℂ) + V * I) * logDeriv f (t + V * I)‖ ≤ K * Real.log V := by
  have hx₀ := zero_lt_one.trans hx
  obtain ⟨M, hM⟩ := exists_norm_integral_cpow_div_sub_le hx A B
  refine ⟨x ^ B * C * |B - A| + C * d * |M|, fun V ht hv hf ↦ ?_⟩
  obtain ⟨S, hS, hs, hn, he⟩ := h V d ht (by linarith) hv
  let p (t : ℝ) := (t : ℂ) + V * I
  let m (z : ℂ) := (analyticOrderNatAt f z : ℂ)
  let g (t : ℝ) := (x : ℂ) ^ p t * logDeriv f (p t)
  let q (w : ℂ) (t : ℝ) := m w * ((x : ℂ) ^ p t / (p t - w))
  have hp : Continuous p := by unfold p; fun_prop
  have hpow : Continuous fun t ↦ (x : ℂ) ^ p t := hp.const_cpow (.inl (ofReal_ne_zero.mpr hx₀.ne'))
  have hz (t : ℝ) (ht : t ∈ uIcc A B) : AnalyticAt ℂ f (p t) ∧ f (p t) ≠ 0 := by
    rw [uIcc_of_le hab] at ht
    exact hf _ (by simpa [p] using ht.1) (by simpa [p] using ht.2) (by simp [p])
  have hne (w : ℂ) (hw : w ∈ S) : V ≠ w.im := by
    obtain ⟨h₁, h₂⟩ := hs w hw
    intro e
    exact (hf w (by linarith) (by linarith) e.symm).2 ((hS w).mp hw).2
  have hg : ContinuousOn g (uIcc A B) := by
    intro t ht
    obtain ⟨hd, h'⟩ := hz t ht
    have hl : ContinuousAt (logDeriv f) (p t) := (hd.deriv.fun_div hd h').continuousAt
    exact (hpow.continuousAt.mul (hl.comp hp.continuousAt)).continuousWithinAt
  have hq (w : ℂ) (hw : w ∈ S) : ContinuousOn (q w) (uIcc A B) := by
    refine (continuous_const.mul (hpow.div (hp.sub continuous_const) ?_)).continuousOn
    intro t
    exact sub_ne_zero.mpr fun e ↦ hne w hw (by simpa [p] using congrArg im e)
  have hsum : ‖∫ t in A..B, ∑ w ∈ S, q w t‖ ≤ C * d * Real.log V * |M| := by
    rw [intervalIntegral.integral_finsetSum (fun w hw ↦ (hq w hw).intervalIntegrable)]
    apply (norm_sum_le _ _).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right hn (abs_nonneg M))
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun w hw ↦ ?_
    obtain ⟨h₁, h₂⟩ := hs w hw
    unfold q m
    rw [intervalIntegral.integral_const_mul, norm_mul, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left
      ((hM V w (by linarith) (by linarith) (hne w hw)).trans (le_abs_self M)) (by positivity)
  have hrem (t : ℝ) (ht : t ∈ uIoc A B) :
      ‖g t - ∑ w ∈ S, q w t‖ ≤ x ^ B * (C * Real.log V) := by
    have ht' := uIoc_subset_uIcc ht
    have hmem : p t ∈ closedBall (B + V * I : ℂ) (2 * d) := by
      rw [uIcc_of_le hab] at ht'
      rw [mem_closedBall, dist_eq_norm]
      simp only [p, add_sub_add_right_eq_sub, ← ofReal_sub, norm_real, Real.norm_eq_abs]
      exact abs_le.mpr ⟨by linarith [ht'.1], by linarith [ht'.2]⟩
    have heq : (∑ w ∈ S, q w t) = (x : ℂ) ^ p t * ∑ w ∈ S, m w / (p t - w) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun w _ ↦ by unfold q; ring
    rw [heq, show g t = (x : ℂ) ^ p t * logDeriv f (p t) from rfl, ← mul_sub, norm_mul,
      norm_cpow_eq_rpow_re_of_pos hx₀]
    have htB : (p t).re ≤ B := by rw [uIcc_of_le hab] at ht'; simpa [p] using ht'.2
    exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le hx.le htB) (he _ hmem (hz t ht').2)
      (norm_nonneg _) (by positivity)
  have hr := intervalIntegral.norm_integral_le_of_norm_le_const hrem
  rw [intervalIntegral.integral_sub hg.intervalIntegrable
    (continuousOn_finsetSum S hq).intervalIntegrable] at hr
  apply (norm_le_norm_sub_add (∫ t in A..B, g t) (∫ t in A..B, ∑ w ∈ S, q w t)).trans
  exact (add_le_add hr hsum).trans (by apply le_of_eq; ring)

end MetaMathlibExt.HasLandauDiskBounds
