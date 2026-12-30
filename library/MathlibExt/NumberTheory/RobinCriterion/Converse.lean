/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.RobinCriterion.BoundaryContinuation
import MathlibExt.NumberTheory.RobinCriterion.LandauTail
import Mathlib.NumberTheory.LSeries.Nonvanishing

/-!
# From Robin's inequalities to the Riemann hypothesis

Assume Robin's strict inequality for all natural numbers `n > 5040`. There exists `C > 0` with
`cutError x ≤ C / √x` for `x > 1`. Applying continuation at real points to the nonnegative
difference gives absolute convergence for every real exponent above `1/2`. Nonvanishing and
reflection then give the Riemann hypothesis.
-/

namespace MetaMathlibExt.Robin

private noncomputable def difference (C x : ℝ) : ℝ := C * x ^ (-(1 / 2 : ℝ)) - cutError x

private theorem power_integrable (C : ℝ) {y : ℝ} (hy : 1 / 2 < y) :
    MeasureTheory.IntegrableOn (fun x : ℝ => C * x ^ (-(1 / 2 : ℝ)) * x ^ (-y)) (Set.Ioi 1) :=
  ((HasTailIntegral.power (b := 1 / 2) (s := y) (by linarith)).scale C).1

private theorem integrable_of_difference {C y : ℝ} (hy : 1 / 2 < y)
    (hi : MeasureTheory.IntegrableOn (fun x => difference C x * x ^ (-y)) (Set.Ioi 1)) :
    MeasureTheory.IntegrableOn (fun x => cutError x * x ^ (-y)) (Set.Ioi 1) := by
  simp only [difference, sub_mul] at hi
  simpa only [Pi.sub_def, sub_sub_cancel] using (power_integrable C hy).sub hi

private theorem difference_transform (C : ℝ) {z : ℂ} (hz : 1 / 2 < z.re)
    (hi : MeasureTheory.IntegrableOn (fun x => cutError x * x ^ (-z.re)) (Set.Ioi 1)) :
    tailMellin (difference C) z = C / (z - 1 / 2) - tailMellin cutError z := by
  have hp : (-(1 / 2 : ℂ) - z).re < -1 := by simp; linarith
  have hg := (integrableOn_Ioi_cpow_of_lt hp one_pos).const_mul (C : ℂ)
  have hh := integrable_tailMellin measurable_cutError hi (le_refl z.re)
  have he : (∫ x in Set.Ioi (1 : ℝ), (C : ℂ) * (x : ℂ) ^ (-(1 / 2 : ℂ) - z)) =
      C / (z - 1 / 2) := by
    rw [MeasureTheory.integral_const_mul, integral_Ioi_cpow_of_lt hp one_pos, Complex.ofReal_one,
      Complex.one_cpow, show -(1 / 2 : ℂ) - z + 1 = -(z - 1 / 2) by ring, neg_div_neg_eq]
    ring
  rw [← he, tailMellin, tailMellin, ← MeasureTheory.integral_sub hg hh]
  apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  have hx' := zero_lt_one.trans hx
  have hn : (x : ℂ) ≠ 0 := by exact_mod_cast hx'.ne'
  simp only [difference, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_cpow hx'.le,
    sub_mul, mul_assoc, sub_eq_add_neg (-(1 / 2 : ℂ)), Complex.cpow_add _ _ hn]
  push_cast
  rfl

/-- A bound of the truncated error by `C x^(-1/2)` for all `x > 1` gives
absolute convergence of its tail integral for every real `y > 1/2`. -/
public theorem integrable_of_majorant {C : ℝ}
    (h : ∀ x : ℝ, 1 < x → cutError x ≤ C * x ^ (-(1 / 2 : ℝ)))
    {y : ℝ} (hy : 1 / 2 < y) :
    MeasureTheory.IntegrableOn (fun x => cutError x * x ^ (-y)) (Set.Ioi 1) := by
  have hm : Measurable (difference C) :=
    (measurable_const.mul (measurable_id'.pow_const _)).sub measurable_cutError
  apply integrable_of_difference (C := C) hy
  refine landau_tail hm (fun x hx => sub_nonneg.mpr (h x hx)) (b := 1) ?_ ?_ hy
  · intro t ht
    simp only [difference, sub_mul]
    exact (power_integrable C (by linarith : 1 / 2 < t)).sub (integrable_cutError ht)
  intro c hc hi
  obtain ⟨hc, hc'⟩ := hc
  have hj (t : ℝ) (ht : c < t) := integrable_of_difference (hc.trans ht) (hi t ht)
  have ha := analytic_tail measurable_cutError hj
  obtain ⟨U, hu, he⟩ := continue_cutError (by linarith : 0 < c) hc'
    (fun s hs => analytic_errorTransform (ha s hs))
  let F := fun z : ℂ => C / (z - 1 / 2) - U z
  have hn : (c : ℂ) - 1 / 2 ≠ 0 := by
    intro h0
    have := congrArg Complex.re h0
    simp at this
    linarith
  have hf : AnalyticAt ℂ F c :=
    (analyticAt_const.div (analyticAt_id.sub analyticAt_const) hn).sub hu
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp (hf.eventually_analyticAt.and he)
  exact ⟨r, F, hr, fun z hz => (hb hz).1.differentiableAt.differentiableWithinAt,
    fun z hz => by
      rw [difference_transform C (hc.trans hz.2) (hj _ hz.2), ← (hb hz.1).2 hz.2]⟩

/-- If Robin's strict inequality holds for every natural number above 5040,
the Riemann hypothesis holds. -/
public theorem rh_of_robin
    (h : ∀ n : ℕ, 5040 < n → (ArithmeticFunction.sigma 1 n : ℝ) <
      Real.exp Real.eulerMascheroniConstant * n * Real.log (Real.log n)) :
    RiemannHypothesis := by
  obtain ⟨C, _, hC⟩ := majorant_of_robin h
  have ha := analytic_tail measurable_cutError (fun _ => integrable_of_majorant hC)
  have hz {z : ℂ} (he : riemannZeta z = 0) : z.re ≤ 1 / 2 := by
    have hn : z ≠ 1 := by rintro rfl; exact riemannZeta_one_ne_zero he
    rw [riemannZeta_eq_inv_sub_mul hn] at he
    exact le_of_not_gt fun hgt => mul_ne_zero (inv_ne_zero (sub_ne_zero.mpr hn))
      (nonzero_of_analytic (fun s hs => analytic_errorTransform (ha s hs)) hgt) he
  intro s hs ht h1
  have hp : 0 < s.re := lt_of_not_ge fun hle =>
    ht ((riemannZeta_eq_zero_iff_of_re_nonpos hle).mp hs)
  have hn (n : ℕ) : s ≠ -n := by
    rintro rfl
    simp only [Complex.neg_re, Complex.natCast_re] at hp
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hr : riemannZeta (1 - s) = 0 := by rw [riemannZeta_one_sub hn h1, hs, mul_zero]
  have hu := hz hr
  rw [Complex.sub_re, Complex.one_re] at hu
  linarith [hz hs]

end MetaMathlibExt.Robin
