/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import MathlibExt.NumberTheory.RobinCriterion.MellinTail
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.SumCoeff

/-!
# The real axis in the critical strip

For `Re s > 1` subtract the integral of the fractional part from the integral of the identity
function in the Dirichlet series for zeta. The fractional part gives an analytic remainder on
`Re s > 0` and yields nonvanishing for real `0 < s < 1`.
-/

namespace MetaMathlibExt.Robin

private theorem fract_converges {a : ℝ} (ha : 1 < a) :
    MeasureTheory.IntegrableOn (fun x : ℝ => Int.fract x * x ^ (-a)) (Set.Ioi 1) := by
  have h : MeasureTheory.IntegrableOn (fun x : ℝ => x ^ (-a)) (Set.Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) one_pos
  refine h.mono' (measurable_fract.mul (measurable_id.pow_const _)).aestronglyMeasurable ?_
  refine (MeasureTheory.ae_restrict_mem measurableSet_Ioi).mono fun x hx => ?_
  have hx0 : 0 < x := one_pos.trans hx
  rw [norm_mul, Real.norm_of_nonneg (Int.fract_nonneg x),
    Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _)]
  exact mul_le_of_le_one_left (by positivity) (Int.fract_lt_one x).le

private theorem regular_eq_of_lt {s : ℂ} (hs : 1 < s.re) :
    riemannZeta₀ s = 1 - s * tailMellin Int.fract (s + 1) := by
  have hL := LSeries_eq_mul_integral (1 : ℕ → ℂ) (r := 1) zero_le_one hs
    (LSeriesSummable_one_iff.mpr hs) (by
      refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun n => ?_)
      simp)
  rw [LSeries_one_eq_riemannZeta hs] at hL
  have hs1 : s ≠ 1 := by rintro rfl; simp at hs
  have hInt := integrable_tailMellin measurable_fract
    (fract_converges (show 1 < s.re + 1 by linarith)) (s := s + 1) (by simp)
  have he : riemannZeta s = s * ((∫ x in Set.Ioi (1 : ℝ), (x : ℂ) ^ (-s)) -
      tailMellin Int.fract (s + 1)) := by
    rw [hL, tailMellin, ← MeasureTheory.integral_sub
      (integrableOn_Ioi_cpow_of_lt (by simp; linarith) one_pos) hInt]
    congr 1
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    have hx0 : 0 < x := one_pos.trans hx
    have hne : (x : ℂ) ≠ 0 := by exact_mod_cast hx0.ne'
    have hpow : (x : ℂ) ^ (-s) = (x : ℂ) * (x : ℂ) ^ (-(s + 1)) := by
      rw [show -s = 1 + -(s + 1) by ring, Complex.cpow_add _ _ hne, Complex.cpow_one]
    simp only [Pi.one_apply, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
      nsmul_eq_mul, mul_one, hpow]
    rw [← sub_mul, ← Complex.ofReal_sub, ← Int.self_sub_floor, sub_sub_cancel,
      ← natCast_floor_eq_intCast_floor hx0.le]
    simp
  rw [integral_Ioi_cpow_of_lt (by simp; linarith) one_pos, Complex.ofReal_one, Complex.one_cpow,
    riemannZeta_eq_inv_sub_add hs1, show -s + 1 = -(s - 1) by ring] at he
  have hne := sub_ne_zero.mpr hs1
  rw [eq_sub_iff_add_eq'.mpr he]
  field_simp
  ring

private theorem regular_eq {s : ℂ} (hs : 0 < s.re) :
    riemannZeta₀ s = 1 - s * tailMellin Int.fract (s + 1) := by
  have ho : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have h₁ := differentiable_riemannZeta₀.differentiableOn.analyticOnNhd ho
  have h₂ : AnalyticOnNhd ℂ (fun z => 1 - z * tailMellin Int.fract (z + 1)) {z | 0 < z.re} := by
    apply DifferentiableOn.analyticOnNhd _ ho
    intro z hz
    change 0 < z.re at hz
    have hd := hasDerivAt_tailMellin measurable_fract (fract_converges
      (show 1 < z.re / 2 + 1 by linarith)) (s := z + 1) (by simp; linarith)
    exact ((differentiableAt_const _).sub (differentiableAt_id.mul
      (hd.differentiableAt.comp z (differentiableAt_id.add_const _)))).differentiableWithinAt
  refine h₁.eqOn_of_preconnected_of_eventuallyEq h₂ (convex_halfSpace_re_gt 0).isPreconnected
    (show (0 : ℝ) < (2 : ℂ).re by simp) ?_ hs
  have hu : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  filter_upwards [hu.mem_nhds (show 1 < (2 : ℂ).re by simp)] with z hz using regular_eq_of_lt hz

/-- The Riemann zeta function has no zeros at real arguments strictly between zero and one. -/
public theorem zeta_ne_zero_real {x : ℝ} (hx : 0 < x) (hx1 : x < 1) : riemannZeta x ≠ 0 := by
  have h1 : (x : ℂ) ≠ 1 := by exact_mod_cast hx1.ne
  have hn : 0 ≤ ∫ t in Set.Ioi (1 : ℝ), Int.fract t * t ^ (-(x + 1)) := by
    apply MeasureTheory.setIntegral_nonneg measurableSet_Ioi
    intro t ht
    exact mul_nonneg (Int.fract_nonneg _) (Real.rpow_nonneg (zero_le_one.trans ht.le) _)
  rw [riemannZeta_eq_inv_sub_add h1, regular_eq (by simpa), ← Complex.ofReal_one,
    ← Complex.ofReal_add, tailMellin_real, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
    ← Complex.ofReal_sub, ← Complex.ofReal_inv, ← Complex.ofReal_add]
  apply Complex.ofReal_ne_zero.mpr
  have hlt : (x - 1)⁻¹ < -1 := by
    rw [inv_eq_one_div, div_lt_iff_of_neg (by linarith : x - 1 < 0)]
    linarith
  exact (show _ < (0 : ℝ) by linarith [mul_nonneg hx.le hn]).ne

end MetaMathlibExt.Robin
