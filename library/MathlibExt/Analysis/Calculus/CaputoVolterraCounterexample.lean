/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Calculus.CaputoVolterra
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import MathlibExt.Analysis.Calculus.XSqSinInvSqNonintegrableDeriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A differentiable path whose Caputo integrand is not Lebesgue integrable

`HasCaputoDerivAt` requires `IntervalIntegrable` at fractional orders. The counterexample
concerns that requirement, not convergence of an improper integral.
-/

@[expose] public noncomputable section

open MeasureTheory Set Real
open scoped Interval Topology

namespace MetaMathlibExt

/-- The positive oscillatory path `X(s) = 1 + s² (1 + sin(π/(2s²)))`, with `X(0) = 1`.

Sources: constructed here from the classical `s² sin(1/s²)` example to test Lemma 2.1 of
Boukhouima et al., https://doi.org/10.1016/j.chaos.2020.110224. -/
def volterraOscillatoryPath (s : ℝ) : ℝ := 1 + s ^ 2 * (1 + sin (π / (2 * s ^ 2)))

private abbrev X := volterraOscillatoryPath
private abbrev Y := fun s => X s - 1 - log (X s)
private abbrev B := √(π / 2)
private abbrev prototype := fun s : ℝ => s ^ 2 * sin (1 / s ^ 2)

open MathlibExt.Analysis.Calculus.XSqSinInvSqNonintegrableDerivWanted in
private theorem prototype_properties : Differentiable ℝ prototype ∧
    ¬ IntegrableOn (deriv prototype) (Icc (-1 : ℝ) 1) :=
  differentiable_and_not_integrableOn_deriv_sq_mul_sin_inv_sq
    prototype (by simp [prototype]) (fun _ _ => rfl)

private theorem one_lt_B : 1 < B := by
  have h : (1 : ℝ) < π / 2 := by linarith [pi_gt_three]
  simpa only [sqrt_one] using sqrt_lt_sqrt zero_le_one h

private theorem B_sq : B ^ 2 = π / 2 := sq_sqrt (by positivity)

private theorem X_scaled (s : ℝ) : X (B * s) = 1 + (B * s) ^ 2 + B ^ 2 * prototype s := by
  have he : π / (2 * (B * s) ^ 2) = 1 / s ^ 2 := by
    rw [mul_pow, B_sq]
    by_cases hs : s = 0
    · simp [hs]
    · field_simp [pi_ne_zero, hs]
  unfold X volterraOscillatoryPath
  rw [he]
  unfold prototype
  ring

private theorem X_diff : Differentiable ℝ X := by
  have hb : B ≠ 0 := (zero_lt_one.trans one_lt_B).ne'
  have eqn : X = fun s => 1 + s ^ 2 + B ^ 2 * prototype (s / B) := by
    funext s
    have he : B * (s / B) = s := by field_simp
    simpa only [he] using X_scaled (s / B)
  rw [eqn]
  have hF : Differentiable ℝ (fun s : ℝ => prototype (s / B)) :=
    prototype_properties.1.comp (differentiable_id.div_const B)
  exact (by fun_prop : Differentiable ℝ (fun s : ℝ => 1 + s ^ 2)).add (hF.const_mul _)

private theorem X_one_le (s : ℝ) : 1 ≤ X s := by
  unfold X volterraOscillatoryPath
  refine le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) ?_)
  linarith [neg_one_le_sin (π / (2 * s ^ 2))]

private theorem X_pos (s : ℝ) : 0 < X s := zero_lt_one.trans_le (X_one_le s)

private theorem X_deriv {s : ℝ} :
    deriv X s = 2 * s * (1 + sin (π / (2 * s ^ 2))) - π / s * cos (π / (2 * s ^ 2)) := by
  rcases eq_or_ne s 0 with rfl | hs
  · -- `X` is even, so `deriv X 0 = 0`; the right-hand side is `0` by `x / 0 = 0`.
    have hneg (z : ℝ) : deriv X (-z) = -deriv X z := by
      have he : X ∘ (fun z : ℝ => -z) = X := by funext z; simp [X, volterraOscillatoryPath]
      have hh := ((X_diff (-z)).hasDerivAt.comp z (hasDerivAt_id z).neg).deriv
      rw [he] at hh
      linarith only [hh]
    have h := hneg 0
    simp only [neg_zero] at h
    simp
    linarith
  have hsq := (hasDerivAt_id s).pow 2
  have harg := (hasDerivAt_const s π).div (hsq.const_mul 2)
    (mul_ne_zero (by norm_num) (pow_ne_zero 2 hs))
  have h := ((hsq.mul (harg.sin.const_add 1)).const_add 1).deriv
  change deriv X s = _ at h
  rw [h]
  dsimp
  field_simp [hs]
  ring

private theorem X_deriv_not_integrable : ¬ IntervalIntegrable (deriv X) volume 0 1 := by
  intro h₀
  have hb : B ≠ 0 := (zero_lt_one.trans one_lt_B).ne'
  have hfar : IntervalIntegrable (deriv X) volume 1 B := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le one_lt_B.le]
    apply ContinuousOn.congr (f := fun s : ℝ => 2 * s * (1 + sin (π / (2 * s ^ 2))) -
      π / s * cos (π / (2 * s ^ 2)))
    · fun_prop (disch := intro s hs; have := hs.1; positivity)
    · intro s _
      exact X_deriv
  have hpos := h₀.trans hfar
  have hreflect := (IntervalIntegrable.iff_comp_neg (f := deriv X) (a := 0) (b := B)).mp hpos
  have hneg (s : ℝ) : deriv X (-s) = -deriv X s := by
    have he : X ∘ (fun z : ℝ => -z) = X := by funext z; simp [X, volterraOscillatoryPath]
    have hh := ((X_diff (-s)).hasDerivAt.comp s (hasDerivAt_id s).neg).deriv
    rw [he] at hh
    linarith only [hh]
  simp only [neg_zero, hneg] at hreflect
  change IntervalIntegrable (-(deriv X)) volume 0 (-B) at hreflect
  have hleft : IntervalIntegrable (deriv X) volume (-B) 0 := by
    simpa only [neg_neg] using hreflect.neg.symm
  have hscale := (hleft.trans hpos).comp_mul_left (c := B)
  simp only [neg_div, div_self hb] at hscale
  have hpoly : IntervalIntegrable (fun s : ℝ => 2 * (B * s) * B) volume (-1) 1 :=
    (by fun_prop : Continuous (fun s : ℝ => 2 * (B * s) * B)).intervalIntegrable _ _
  apply prototype_properties.2
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (-1 : ℝ) ≤ 1)).mp
  apply (((hscale.mul_const B).sub hpoly).div_const (B ^ 2)).congr_uIoo
  intro s _
  have d := (hasDerivAt_id s).const_mul B
  have d₁ := (X_diff (B * s)).hasDerivAt.comp s d
  have d₂ := (((d.pow 2).const_add 1).add ((prototype_properties.1 s).hasDerivAt.const_mul (B ^ 2)))
  have he : X ∘ (fun z => B * z) = fun z => 1 + (B * z) ^ 2 + B ^ 2 * prototype z := funext X_scaled
  rw [he] at d₁
  have hh := d₁.unique d₂
  dsimp at hh ⊢
  apply (div_eq_iff (pow_ne_zero 2 hb)).2
  linarith only [hh]

private theorem Y_deriv (s : ℝ) : HasDerivAt Y ((1 - 1 / X s) * deriv X s) s := by
  have h := (X_diff s).hasDerivAt
  convert (h.sub_const 1).sub (h.log (X_pos s).ne') using 1
  ring

private theorem Y_bound {s : ℝ} (hs : -1 ≤ s) (hs' : s ≤ 1) : ‖deriv Y s‖ ≤ 2 * (4 + π) := by
  wlog hpos : 0 < s generalizing s
  · -- `X` is even, so `deriv Y` is odd and vanishes at `0`; this reduces to `0 < s ≤ 1`.
    have hXneg (z : ℝ) : deriv X (-z) = -deriv X z := by
      have he : X ∘ (fun z : ℝ => -z) = X := by funext z; simp [X, volterraOscillatoryPath]
      have hh := ((X_diff (-z)).hasDerivAt.comp z (hasDerivAt_id z).neg).deriv
      rw [he] at hh
      linarith only [hh]
    have hYneg (z : ℝ) : deriv Y (-z) = -deriv Y z := by
      rw [(Y_deriv (-z)).deriv, (Y_deriv z).deriv, hXneg]
      have hXe : X (-z) = X z := by simp [X, volterraOscillatoryPath]
      rw [hXe]; ring
    rcases (not_lt.mp hpos).lt_or_eq with h | rfl
    · have h' := this (s := -s) (by linarith) (by linarith) (neg_pos.mpr h)
      rwa [hYneg, norm_neg] at h'
    · have h0 := hYneg 0
      simp only [neg_zero] at h0
      have h0' : deriv Y 0 = 0 := by linarith
      rw [h0', norm_zero]; positivity
  let A := 1 + sin (π / (2 * s ^ 2))
  let C := cos (π / (2 * s ^ 2))
  have he : X s = 1 + s ^ 2 * A := rfl
  have hA : |A| ≤ 2 := abs_le.mpr ⟨by dsimp [A]; linarith [neg_one_le_sin (π / (2 * s ^ 2))],
    by dsimp [A]; linarith [sin_le_one (π / (2 * s ^ 2))]⟩
  have hC : |C| ≤ 1 := abs_cos_le_one _
  have hfrac : |A / X s| ≤ 2 := by
    rw [abs_div, abs_of_pos (X_pos s), div_le_iff₀ (X_pos s)]
    linarith [X_one_le s]
  have hval : deriv Y s = A / X s * (2 * s ^ 3 * A - π * s * C) := by
    rw [(Y_deriv s).deriv, X_deriv]
    change (1 - 1 / X s) * (2 * s * A - π / s * C) = _
    field_simp [(X_pos s).ne', hpos.ne']
    rw [he]
    ring
  rw [hval, Real.norm_eq_abs, abs_mul]
  apply mul_le_mul hfrac _ (abs_nonneg _) (by norm_num)
  refine (abs_sub _ _).trans ?_
  simp only [abs_mul, abs_pow, abs_of_pos hpos, abs_of_pos pi_pos,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h3 : s ^ 3 ≤ 1 := pow_le_one₀ hpos.le hs'
  have hL : 2 * s ^ 3 * |A| ≤ 2 * 1 * 2 := by gcongr
  have hR : π * s * |C| ≤ π * 1 * 1 := by gcongr
  linarith

private theorem Y_weighted : IntervalIntegrable
    (fun s : ℝ => (1 - s) ^ (-(1 / 2 : ℝ)) * deriv Y s) volume 0 1 := by
  let k := fun s : ℝ => (1 - s) ^ (-(1 / 2 : ℝ))
  have hr := intervalIntegral.intervalIntegrable_rpow' (a := (1 : ℝ)) (b := (0 : ℝ))
    (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))
  have hk : IntervalIntegrable k volume 0 1 := by simpa [k] using hr.comp_sub_left 1
  apply (hk.mul_const (2 * (4 + π))).mono_fun'
  · exact (by fun_prop : Measurable k).aestronglyMeasurable.mul
      (measurable_deriv _).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_uIoc] with s hs
    rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hs
    have hk' : 0 ≤ k s := rpow_nonneg (sub_nonneg.mpr hs.2) _
    rw [norm_mul, Real.norm_eq_abs (k s), abs_of_nonneg hk']
    exact mul_le_mul_of_nonneg_left (Y_bound (by linarith [hs.1]) hs.2) hk'

private theorem Y_max {s : ℝ} (hs : s ∈ Icc (-1) 1) : Y s ≤ Y 1 := by
  have hM : MonotoneOn (fun z : ℝ => z - 1 - log z) (Ici 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · fun_prop (disch := intro z hz; exact (zero_lt_one.trans_le hz).ne')
    · intro z hz
      rw [interior_Ici] at hz
      exact (((hasDerivAt_id z).sub_const 1).sub (hasDerivAt_log
        (zero_lt_one.trans hz).ne')).differentiableAt.differentiableWithinAt
    · intro z hz
      rw [interior_Ici] at hz
      have hp := zero_lt_one.trans hz
      have hd := ((hasDerivAt_id z).sub_const 1).sub (hasDerivAt_log hp.ne')
      change 0 ≤ deriv ((fun z : ℝ => id z - 1) - log) z
      rw [hd.deriv]
      exact sub_nonneg.mpr ((inv_le_one₀ hp).2 hz.le)
  apply hM (X_one_le _) (X_one_le _)
  have hsq : s ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
  have hA : 1 + sin (π / (2 * s ^ 2)) ≤ 2 := by linarith [sin_le_one (π / (2 * s ^ 2))]
  have hle : s ^ 2 * (1 + sin (π / (2 * s ^ 2))) ≤ 1 * 2 :=
    mul_le_mul hsq hA (by linarith [neg_one_le_sin (π / (2 * s ^ 2))]) zero_le_one
  norm_num [X, volterraOscillatoryPath, sin_pi_div_two]
  linarith only [hle]

/-- At order `1/2`, lower terminal `0`, time `1`, reference `1`, and `g(z)=z`, the explicit
path `X(s)=1+s²(1+sin(π/(2s²)))` (with `X(0)=1`) is differentiable everywhere and positive.
Its weighted derivative is not Lebesgue integrable on `[0,1]`, so no `v` satisfies
`HasCaputoDerivAt (1 / 2) X v 1`. The Volterra potential along `X` has a strictly positive
Caputo derivative there. This exceeds `(1-1/X(1))` times the zero assigned to the undefined
Lebesgue integral for `X`. This does not refute an improper-integral interpretation of equation (8).

Sources: counterexample derived here for Lemma 2.1 of Boukhouima et al.,
https://doi.org/10.1016/j.chaos.2020.110224; the scaled oscillatory prototype is
`differentiable_and_not_integrableOn_deriv_sq_mul_sin_inv_sq`. -/
theorem volterraOscillatoryPath_counterexample :
    Differentiable ℝ volterraOscillatoryPath ∧ (∀ s, 0 < volterraOscillatoryPath s) ∧
    (¬ ∃ v, HasCaputoDerivAt (1 / 2) volterraOscillatoryPath v 1) ∧
    ∃ q, HasCaputoDerivAt (1 / 2)
      (fun s => volterraPotential id 1 (volterraOscillatoryPath s)) q 1 ∧
      (1 - 1 / volterraOscillatoryPath 1) * ((1 / Gamma (1 - 1 / 2)) *
        ∫ s in (0 : ℝ)..1, (1 - s) ^ (-(1 / 2 : ℝ)) * deriv volterraOscillatoryPath s) < q := by
  let k := fun s : ℝ => (1 - s) ^ (-(1 / 2 : ℝ))
  have hI : ¬ IntervalIntegrable (fun s => k s * deriv X s) volume 0 1 := by
    intro h
    apply X_deriv_not_integrable
    have hc : Continuous (fun s : ℝ => (1 - s) ^ (1 / 2 : ℝ)) :=
      (continuous_rpow_const (by norm_num)).comp (continuous_const.sub continuous_id)
    apply (h.continuousOn_mul hc.continuousOn).congr_uIoo
    rw [uIoo_of_le zero_le_one]
    intro s hs
    dsimp [k]
    rw [rpow_neg (sub_nonneg.mpr hs.2.le), ← mul_assoc,
      mul_inv_cancel₀ (rpow_pos_of_pos (sub_pos.mpr hs.2) _).ne', one_mul]
  refine ⟨X_diff, X_pos, ?_, ?_⟩
  · rintro ⟨v, _, hv⟩
    rw [ite_eq_right (by norm_num : (1 / 2 : ℝ) ≠ 1)] at hv
    exact hI hv.2.2.2.1
  have he : (fun s => volterraPotential id 1 (X s)) = Y := by
    funext s
    simp [volterraPotential, Y, integral_inv_of_pos zero_lt_one (X_pos s)]
  change ∃ q, HasCaputoDerivAt (1 / 2) (fun s => volterraPotential id 1 (X s)) q 1 ∧ _
  rw [he]
  refine ⟨(1 / Gamma (1 - 1 / 2)) * ∫ s in (0 : ℝ)..1, k s * deriv Y s, ⟨zero_lt_one, ?_⟩, ?_⟩
  · rw [ite_eq_right (by norm_num : (1 / 2 : ℝ) ≠ 1)]
    exact ⟨by norm_num, by norm_num, fun s _ => (Y_deriv s).differentiableAt.differentiableWithinAt,
      Y_weighted, rfl⟩
  rw [intervalIntegral.integral_undef hI, mul_zero, mul_zero]
  have h := caputoKernel_integral_ge_of_max (by norm_num : (0 : ℝ) ≤ 1 / 2) zero_le_one
    (fun s _ => (Y_deriv s).continuousAt.continuousWithinAt)
    (fun s _ => (Y_deriv s).differentiableAt.hasDerivAt) Y_weighted
    (fun _ hs => Y_max ⟨by linarith [hs.1], hs.2⟩)
  have hgap : 0 < Y 1 - Y 0 := by
    have hl := log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 3) (by norm_num)
    norm_num [Y, X, volterraOscillatoryPath, sin_pi_div_two] at hl ⊢
    linarith
  apply mul_pos (one_div_pos.mpr (Gamma_pos_of_pos (by norm_num)))
  exact (mul_pos (rpow_pos_of_pos zero_lt_one _) hgap).trans_le h

end MetaMathlibExt
