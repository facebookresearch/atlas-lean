/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SpecialFunctions.Lobachevsky
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Hyperbolic volume in the upper half-space and the volume of orthoschemes

The upper half-space model of hyperbolic `3`-space is `{(x, y, z) : z > 0}` with the volume element
`dx dy dz / z³`. Here `UpperHalfSpace.hyperbolicVolume` is this measure on `ℝ × ℝ × ℝ`: Lebesgue
measure with density `z⁻³` on `{z > 0}` and `0` elsewhere.

## Main results

* `UpperHalfSpace.measurePreserving_hyperbolicVolume`: a map preserving Lebesgue measure and the
  height `z` preserves `hyperbolicVolume`; this applies to the rotations `UpperHalfSpace.rotate φ`
  about the vertical axis and to the reflection `UpperHalfSpace.reflect` in the plane `y = 0`.
* `UpperHalfSpace.hyperbolicVolume_orthoscheme`: for `0 < α < β < π/2`, the orthoscheme `S_{α,β}`
  (`UpperHalfSpace.orthoscheme`: the region above the unit hemisphere over the right triangle
  `0 ≤ x ≤ cos β`, `0 ≤ y ≤ x tan α`) has volume `(Л(α + β) + Л(α - β) + 2 Л(π/2 - α)) / 4`, where
  `Л` is the Lobachevsky function (`Real.lobachevsky`), and
  `UpperHalfSpace.hyperbolicVolume_orthoscheme_self`: `S_{α,α}` has volume `Л(α) / 2`.

The orthoscheme volume is computed by integrating `z⁻³` over `z`, then over `y`, and then over `x`
after writing `x = cos θ`; the case `α = β` follows from continuity of the measure. That this
measure is the Riemannian volume of hyperbolic space, and its invariance under all isometries, are
not proved here.

## References

* J. G. Ratcliffe, *Foundations of Hyperbolic Manifolds*, 3rd ed., Graduate Texts in Mathematics
  149, Springer, 2019, §10.4 (the volume of an orthoscheme in terms of the Lobachevsky function).
* Adapted from a Lean formalization by Tsutomu Okano (toskua).
-/

@[expose] public noncomputable section

open Real MeasureTheory intervalIntegral Filter Topology Set
open scoped ENNReal

namespace UpperHalfSpace

/-- The hyperbolic volume `dx dy dz / z³` of the upper half-space model, as a measure on
`ℝ × ℝ × ℝ`: Lebesgue measure with density `z⁻³` on the half-space `z > 0` and `0` elsewhere. -/
def hyperbolicVolume : Measure (ℝ × ℝ × ℝ) :=
  volume.withDensity fun p ↦ (Ioi (0 : ℝ)).indicator (fun z ↦ ENNReal.ofReal (z ^ (-3 : ℝ))) p.2.2

private theorem density_eq :
    (fun p : ℝ × ℝ × ℝ ↦ (Ioi (0 : ℝ)).indicator (fun z ↦ ENNReal.ofReal (z ^ (-3 : ℝ))) p.2.2) =
      fun p ↦ ENNReal.ofReal (p.2.2 ^ (-3 : ℝ)) := by
  funext p
  by_cases h : 0 < p.2.2
  · exact indicator_of_mem h _
  · rw [indicator_of_notMem h, eq_comm, ENNReal.ofReal_eq_zero]
    have hz : p.2.2 ≤ 0 := not_lt.mp h
    have e : p.2.2 ^ (-3 : ℝ) = (p.2.2 ^ 3)⁻¹ := by
      rw [show (-3 : ℝ) = ((-3 : ℤ) : ℝ) by norm_num, rpow_intCast, zpow_neg]
      norm_num
    rw [e]
    exact inv_nonpos.mpr (Odd.pow_nonpos (by decide) hz)

private theorem hyperbolicVolume_apply' {S : Set (ℝ × ℝ × ℝ)} (hS : MeasurableSet S) :
    hyperbolicVolume S = ∫⁻ p in S, ENNReal.ofReal (p.2.2 ^ (-3 : ℝ)) := by
  rw [hyperbolicVolume, withDensity_apply _ hS, density_eq]

/-- The hyperbolic volume of a measurable set `S` is `∫⁻ p in S, z⁻³` over its part in `z > 0`. -/
theorem hyperbolicVolume_apply {S : Set (ℝ × ℝ × ℝ)} (hS : MeasurableSet S) :
    hyperbolicVolume S =
      ∫⁻ p in S, (Ioi (0 : ℝ)).indicator (fun z ↦ ENNReal.ofReal (z ^ (-3 : ℝ))) p.2.2 :=
  withDensity_apply _ hS

/-- The hyperbolic volume is absolutely continuous with respect to Lebesgue measure. -/
theorem hyperbolicVolume_absolutelyContinuous : hyperbolicVolume ≪ volume :=
  withDensity_absolutelyContinuous _ _

/-- The closed lower half-space `z ≤ 0` has hyperbolic volume `0`. -/
theorem hyperbolicVolume_setOf_le_zero : hyperbolicVolume {p | p.2.2 ≤ 0} = 0 := by
  have hS : MeasurableSet {p : ℝ × ℝ × ℝ | p.2.2 ≤ 0} :=
    measurableSet_le measurable_snd.snd measurable_const
  rw [hyperbolicVolume_apply hS]
  refine setLIntegral_eq_zero_iff hS ?_ |>.mpr ?_
  · exact (Measurable.indicator (by fun_prop) measurableSet_Ioi).comp measurable_snd.snd
  · exact Eventually.of_forall fun p hp ↦ indicator_of_notMem (not_lt.mpr hp) _

/-! ### Orthoschemes -/

private theorem lobachevsky_orthoscheme_identity (α β : ℝ) :
    (lobachevsky (β + α) - lobachevsky (π / 2 + α) - lobachevsky (β - α) +
        lobachevsky (π / 2 - α)) / 4 =
      (lobachevsky (α + β) + lobachevsky (α - β) + 2 * lobachevsky (π / 2 - α)) / 4 := by
  have h1 : lobachevsky (π / 2 + α) = -lobachevsky (π / 2 - α) := by
    rw [← lobachevsky_neg, show -(π / 2 - α) = π / 2 + α - π by ring]
    have := lobachevsky_add_pi (π / 2 + α - π)
    rw [sub_add_cancel] at this
    exact this
  have h2 : lobachevsky (β - α) = -lobachevsky (α - β) := by
    rw [← lobachevsky_neg, neg_sub]
  rw [h1, h2, add_comm β α]
  ring

private theorem lobachevsky_orthoscheme_self_identity (α : ℝ) :
    (lobachevsky (α + α) + lobachevsky (α - α) + 2 * lobachevsky (π / 2 - α)) / 4 =
      lobachevsky α / 2 := by
  have h := lobachevsky_two_mul α
  rw [sub_self, lobachevsky_zero, ← two_mul]
  linarith

private theorem integral_Ioi_rpow_neg_three {c : ℝ} (hc : 0 < c) :
    ∫ z in Set.Ioi c, z ^ (-3 : ℝ) = 1 / (2 * c ^ 2) := by
  rw [integral_Ioi_rpow_of_lt (by norm_num) hc]
  rw [show (-3 : ℝ) + 1 = -2 by norm_num, Real.rpow_neg hc.le]
  norm_num
  ring

/-- For `0 ≤ t < u`, the function `y ↦ 1 / (2 * (u ^ 2 - y ^ 2))` is continuous on `[0, t]`. -/
private theorem continuousOn_one_div_two_mul_sq_sub_sq {u t : ℝ} (ht0 : 0 ≤ t) (htu : t < u) :
    ContinuousOn (fun y : ℝ => 1 / (2 * (u ^ 2 - y ^ 2))) (Set.Icc 0 t) := by
  intro y hy
  have : u ^ 2 - y ^ 2 ≠ 0 := by nlinarith [hy.1, hy.2]
  exact (continuousAt_const.div (continuousAt_const.mul (continuousAt_const.sub
    ((continuous_pow 2).continuousAt))) (mul_ne_zero two_ne_zero this)).continuousWithinAt

private theorem integral_one_div_two_mul_sq_sub_sq {u t : ℝ} (hu : 0 < u) (ht0 : 0 ≤ t)
    (htu : t < u) :
    ∫ y in (0 : ℝ)..t, 1 / (2 * (u ^ 2 - y ^ 2)) =
      (Real.log (u + t) - Real.log (u - t)) / (4 * u) := by
  have hderiv : ∀ y ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (fun y => (Real.log (u + y) - Real.log (u - y)) / (4 * u))
        (1 / (2 * (u ^ 2 - y ^ 2))) y := by
    intro y hy
    rw [Set.uIcc_of_le ht0] at hy
    have h1 : 0 < u + y := by linarith [hy.1]
    have h2 : 0 < u - y := by linarith [hy.2]
    have d1 : HasDerivAt (fun y => Real.log (u + y)) (1 / (u + y)) y := by
      simpa using ((hasDerivAt_id y).const_add u).log h1.ne'
    have d2 : HasDerivAt (fun y => Real.log (u - y)) (-1 / (u - y)) y := by
      simpa using ((hasDerivAt_id y).const_sub u).log h2.ne'
    convert (d1.sub d2).div_const (4 * u) using 1
    have e : u ^ 2 - y ^ 2 = (u + y) * (u - y) := by ring
    rw [e]
    field_simp
    ring
  have hint : IntervalIntegrable (fun y : ℝ => 1 / (2 * (u ^ 2 - y ^ 2)))
      MeasureTheory.volume 0 t :=
    (continuousOn_one_div_two_mul_sq_sub_sq ht0 htu).intervalIntegrable_of_Icc ht0
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp

private def xIntegrand (α x : ℝ) : ℝ :=
  (Real.log (√(1 - x ^ 2) + x * Real.tan α) - Real.log (√(1 - x ^ 2) - x * Real.tan α)) /
    (4 * √(1 - x ^ 2))

private theorem lt_sqrt_of_le_cos {α β x : ℝ} (hα : 0 < α) (hαβ : α < β) (hβ : β < π / 2)
    (hx0 : 0 ≤ x) (hx : x ≤ Real.cos β) : x * Real.tan α < √(1 - x ^ 2) := by
  have hcα : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hcβα : Real.cos β < Real.cos α :=
    Real.cos_lt_cos_of_nonneg_of_le_pi_div_two hα.le (by linarith) hαβ
  have hsα := Real.sin_sq_add_cos_sq α
  have htan : 0 ≤ x * Real.tan α :=
    mul_nonneg hx0 (Real.tan_nonneg_of_nonneg_of_le_pi_div_two hα.le (by linarith))
  rw [Real.lt_sqrt htan, Real.tan_eq_sin_div_cos, mul_div_assoc', div_pow,
    div_lt_iff₀ (by positivity)]
  have hx2 : x ^ 2 < Real.cos α ^ 2 := by nlinarith
  nlinarith

private theorem xIntegrand_cos {α β θ : ℝ} (hα : 0 < α) (hαβ : α < β) (hβ : β < π / 2)
    (hθ1 : β ≤ θ) (hθ2 : θ ≤ π / 2) :
    xIntegrand α (Real.cos θ) * (-Real.sin θ) =
      -(Real.log |2 * Real.sin (θ + α)| - Real.log |2 * Real.sin (θ - α)|) / 4 := by
  have hpi := pi_pos
  have hsθ : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hcα : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hs1 : 0 < Real.sin (θ + α) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hs2 : 0 < Real.sin (θ - α) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsq : √(1 - Real.cos θ ^ 2) = Real.sin θ :=
    (Real.sin_eq_sqrt_one_sub_cos_sq (by linarith) (by linarith)).symm
  have e1 : Real.sin θ + Real.cos θ * Real.tan α = Real.sin (θ + α) / Real.cos α := by
    rw [Real.tan_eq_sin_div_cos, Real.sin_add]; field_simp
  have e2 : Real.sin θ - Real.cos θ * Real.tan α = Real.sin (θ - α) / Real.cos α := by
    rw [Real.tan_eq_sin_div_cos, Real.sin_sub]; field_simp
  unfold xIntegrand
  rw [hsq, e1, e2, Real.log_div hs1.ne' hcα.ne', Real.log_div hs2.ne' hcα.ne',
    Real.log_abs, Real.log_abs, Real.log_mul two_ne_zero hs1.ne',
    Real.log_mul two_ne_zero hs2.ne']
  field_simp
  ring

private theorem continuousOn_xIntegrand {α β : ℝ} (hα : 0 < α) (hαβ : α < β) (hβ : β < π / 2) :
    ContinuousOn (xIntegrand α) (Set.Icc 0 (Real.cos β)) := by
  intro x hx
  have hkey := lt_sqrt_of_le_cos hα hαβ hβ hx.1 hx.2
  have ht : 0 ≤ x * Real.tan α :=
    mul_nonneg hx.1 (Real.tan_nonneg_of_nonneg_of_le_pi_div_two hα.le (by linarith))
  have hsq : ContinuousAt (fun x : ℝ => √(1 - x ^ 2)) x :=
    ((continuous_const.sub (continuous_pow 2)).sqrt).continuousAt
  have hlin : ContinuousAt (fun x : ℝ => x * Real.tan α) x :=
    continuousAt_id.mul continuousAt_const
  refine ContinuousAt.continuousWithinAt ?_
  unfold xIntegrand
  exact (((hsq.add hlin).log (ne_of_gt (by simp only [Pi.add_apply]; linarith))).sub
    ((hsq.sub hlin).log (ne_of_gt (by simp only [Pi.sub_apply]; linarith)))).div
    (continuousAt_const.mul hsq) (ne_of_gt (by linarith))

private theorem integral_xIntegrand {α β : ℝ} (hα : 0 < α) (hαβ : α < β) (hβ : β < π / 2) :
    ∫ x in (0 : ℝ)..Real.cos β, xIntegrand α x =
      (lobachevsky (β + α) - lobachevsky (π / 2 + α) - lobachevsky (β - α) +
        lobachevsky (π / 2 - α)) / 4 := by
  have hpi := pi_pos
  have himage : Real.cos '' Set.uIcc (π / 2) β ⊆ Set.Icc 0 (Real.cos β) := by
    rintro _ ⟨θ, hθ, rfl⟩
    rw [Set.uIcc_of_ge hβ.le] at hθ
    exact ⟨Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1], hθ.2⟩,
      Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [hθ.2]) hθ.1⟩
  have hcv := intervalIntegral.integral_comp_mul_deriv' (a := π / 2) (b := β) (f := Real.cos)
    (f' := fun θ => -Real.sin θ) (g := xIntegrand α) (fun x _ => Real.hasDerivAt_cos x)
    (by fun_prop) ((continuousOn_xIntegrand hα hαβ hβ).mono himage)
  rw [Real.cos_pi_div_two] at hcv
  rw [← hcv]
  have hcongr : Set.EqOn (fun θ => (xIntegrand α ∘ Real.cos) θ * -Real.sin θ)
      (fun θ => -(Real.log |2 * Real.sin (θ + α)| - Real.log |2 * Real.sin (θ - α)|) / 4)
      (Set.uIcc (π / 2) β) := by
    intro θ hθ
    rw [Set.uIcc_of_ge hβ.le] at hθ
    exact xIntegrand_cos hα hαβ hβ hθ.1 hθ.2
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_div,
    intervalIntegral.integral_neg, intervalIntegral.integral_sub]
  · rw [intervalIntegral.integral_comp_add_right (fun t ↦ Real.log |2 * Real.sin t|),
      intervalIntegral.integral_comp_sub_right (fun t ↦ Real.log |2 * Real.sin t|),
      integral_log_abs_two_mul_sin, integral_log_abs_two_mul_sin]
    ring
  · simpa using (intervalIntegrable_log_abs_two_mul_sin (π / 2 + α) (β + α)).comp_add_right α
  · simpa using (intervalIntegrable_log_abs_two_mul_sin (π / 2 - α) (β - α)).comp_sub_right α

/-- The orthoscheme `S_{α,β}` in the upper half-space, in normal position: the points `(x, y, z)`
with `0 ≤ x ≤ cos β`, `0 ≤ y ≤ x tan α` and `z > √(1 - x² - y²)`, that is, the region above the
unit hemisphere over a right triangle with a vertex at the origin. For `0 < α ≤ β < π/2` it is a
hyperbolic tetrahedron with an ideal vertex at `∞`. -/
def orthoscheme (α β : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p | p.1 ∈ Set.Icc 0 (Real.cos β) ∧ p.2.1 ∈ Set.Icc 0 (p.1 * Real.tan α) ∧
    p.2.2 ∈ Set.Ioi (√(1 - p.1 ^ 2 - p.2.1 ^ 2))}

/-- The orthoscheme `orthoscheme α β` is measurable. -/
theorem measurableSet_orthoscheme (α β : ℝ) : MeasurableSet (orthoscheme α β) := by
  have e : orthoscheme α β = {p : ℝ × ℝ × ℝ | 0 ≤ p.1} ∩ {p | p.1 ≤ Real.cos β} ∩
      {p | 0 ≤ p.2.1} ∩ {p | p.2.1 ≤ p.1 * Real.tan α} ∩
      {p | √(1 - p.1 ^ 2 - p.2.1 ^ 2) < p.2.2} := by
    ext p; simp only [orthoscheme, Set.mem_Icc, Set.mem_Ioi, Set.mem_ofPred_eq, Set.mem_inter_iff]
    tauto
  rw [e]
  refine (((MeasurableSet.inter ?_ ?_).inter ?_).inter ?_).inter ?_
  · exact measurableSet_le measurable_const measurable_fst
  · exact measurableSet_le measurable_fst measurable_const
  · exact measurableSet_le measurable_const measurable_snd.fst
  · exact measurableSet_le measurable_snd.fst (measurable_fst.mul_const _)
  · exact measurableSet_lt (by fun_prop) measurable_snd.snd

private theorem lintegral_Ioi_rpow_neg_three {c : ℝ} (hc : 0 < c) :
    ∫⁻ z in Set.Ioi c, ENNReal.ofReal (z ^ (-3 : ℝ)) = ENNReal.ofReal (1 / (2 * c ^ 2)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_rpow_of_lt (by norm_num) hc),
    integral_Ioi_rpow_neg_three hc]
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
  exact Real.rpow_nonneg (hc.le.trans (le_of_lt hz)) _

private theorem lintegral_Icc_ofReal {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hg : ContinuousOn g
    (Set.Icc a b))
    (hnn : ∀ x ∈ Set.Icc a b, 0 ≤ g x) :
    ∫⁻ x in Set.Icc a b, ENNReal.ofReal (g x) = ENNReal.ofReal (∫ x in a..b, g x) := by
  rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc,
    ofReal_integral_eq_lintegral_ofReal hg.integrableOn_Icc]
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  exact hnn x hx

private theorem xIntegrand_nonneg {α β x : ℝ} (hα : 0 < α) (hαβ : α < β) (hβ : β < π / 2)
    (hx : x ∈ Set.Icc 0 (Real.cos β)) : 0 ≤ xIntegrand α x := by
  have hkey := lt_sqrt_of_le_cos hα hαβ hβ hx.1 hx.2
  have ht0 : 0 ≤ x * Real.tan α :=
    mul_nonneg hx.1 (Real.tan_nonneg_of_nonneg_of_le_pi_div_two hα.le (by linarith))
  unfold xIntegrand
  apply div_nonneg
  · rw [sub_nonneg]
    exact Real.log_le_log (by linarith) (by linarith)
  · have := Real.sqrt_nonneg (1 - x ^ 2); linarith

private theorem volume_setOf_fst_eq (c : ℝ) : (volume : Measure (ℝ × ℝ × ℝ)) {p | p.1 = c} = 0 := by
  have : {p : ℝ × ℝ × ℝ | p.1 = c} = {c} ×ˢ Set.univ := by ext p; simp
  rw [this, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]

/-- **The volume of an orthoscheme.** For `0 < α < β < π/2`, the orthoscheme `S_{α,β}` has
hyperbolic volume `(Л(α + β) + Л(α - β) + 2 Л(π/2 - α)) / 4`, where `Л` is the Lobachevsky
function. -/
theorem hyperbolicVolume_orthoscheme {α β : ℝ} (hα : 0 < α) (hαβ : α < β) (hβ : β < π / 2) :
    hyperbolicVolume (orthoscheme α β) = ENNReal.ofReal
      ((lobachevsky (α + β) + lobachevsky (α - β) + 2 * lobachevsky (π / 2 - α)) / 4) := by
  have hpi := pi_pos
  have hcβ : 0 ≤ Real.cos β := Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  set F : ℝ × ℝ × ℝ → ℝ≥0∞ := fun p => ENNReal.ofReal (p.2.2 ^ (-3 : ℝ)) with hF
  have hFm : Measurable F := by
    rw [hF]; exact ENNReal.measurable_ofReal.comp (measurable_snd.snd.pow_const _)
  have hS := measurableSet_orthoscheme α β
  have hind : Measurable ((orthoscheme α β).indicator F) := hFm.indicator hS
  rw [hyperbolicVolume_apply' hS]
  rw [← lintegral_indicator hS, Measure.volume_eq_prod, lintegral_prod _ hind.aemeasurable]
  have hx : ∀ x : ℝ, ∫⁻ yz : ℝ × ℝ, (orthoscheme α β).indicator F (x, yz) =
      (Set.Icc 0 (Real.cos β)).indicator (fun x => ENNReal.ofReal (xIntegrand α x)) x := by
    intro x
    rw [Measure.volume_eq_prod,
      lintegral_prod (f := fun yz : ℝ × ℝ => (orthoscheme α β).indicator F (x, yz))
        (hind.comp measurable_prodMk_left).aemeasurable]
    by_cases hxI : x ∈ Set.Icc 0 (Real.cos β)
    · rw [Set.indicator_of_mem hxI]
      have hkey := lt_sqrt_of_le_cos hα hαβ hβ hxI.1 hxI.2
      have ht0 : 0 ≤ x * Real.tan α :=
        mul_nonneg hxI.1 (Real.tan_nonneg_of_nonneg_of_le_pi_div_two hα.le (by linarith))
      have hu : 0 < √(1 - x ^ 2) := lt_of_le_of_lt ht0 hkey
      have h1x : 0 < 1 - x ^ 2 := Real.sqrt_pos.1 hu
      have hy : ∀ y : ℝ, ∫⁻ z : ℝ, (orthoscheme α β).indicator F (x, y, z) =
          (Set.Icc 0 (x * Real.tan α)).indicator
            (fun y => ENNReal.ofReal (1 / (2 * (√(1 - x ^ 2) ^ 2 - y ^ 2)))) y := by
        intro y
        by_cases hyI : y ∈ Set.Icc 0 (x * Real.tan α)
        · rw [Set.indicator_of_mem hyI]
          have hy2 : y ^ 2 < 1 - x ^ 2 := (Real.lt_sqrt hyI.1).1 (lt_of_le_of_lt hyI.2 hkey)
          have hc : 0 < √(1 - x ^ 2 - y ^ 2) := Real.sqrt_pos.2 (by linarith)
          have : (fun z => (orthoscheme α β).indicator F (x, y, z)) =
              (Set.Ioi (√(1 - x ^ 2 - y ^ 2))).indicator (fun z => ENNReal.ofReal (z ^
                  (-3 : ℝ))) := by
            funext z
            simp only [Set.indicator_apply, orthoscheme, Set.mem_ofPred_eq, hF]
            simp [hxI, hyI]
          rw [this, lintegral_indicator measurableSet_Ioi, lintegral_Ioi_rpow_neg_three hc,
            Real.sq_sqrt (by linarith), Real.sq_sqrt h1x.le]
        · rw [Set.indicator_of_notMem hyI]
          have : (fun z => (orthoscheme α β).indicator F (x, y, z)) = fun _ => 0 := by
            funext z
            simp only [Set.indicator_apply, orthoscheme, Set.mem_ofPred_eq]
            simp [hyI]
          rw [this, lintegral_zero]
      simp_rw [hy]
      rw [lintegral_indicator measurableSet_Icc,
        lintegral_Icc_ofReal ht0 (continuousOn_one_div_two_mul_sq_sub_sq ht0 hkey)
          (fun y hyI => div_nonneg zero_le_one (by nlinarith [hyI.1, hyI.2])),
        integral_one_div_two_mul_sq_sub_sq hu ht0 hkey]
      rfl
    · rw [Set.indicator_of_notMem hxI]
      have : ∀ y z, (orthoscheme α β).indicator F (x, y, z) = 0 := by
        intro y z
        simp only [Set.indicator_apply, orthoscheme, Set.mem_ofPred_eq]
        simp [hxI]
      simp [this]
  simp_rw [hx]
  rw [lintegral_indicator measurableSet_Icc,
    lintegral_Icc_ofReal hcβ (continuousOn_xIntegrand hα hαβ hβ)
        (fun x hx => xIntegrand_nonneg hα hαβ hβ hx),
    integral_xIntegrand hα hαβ hβ, lobachevsky_orthoscheme_identity]

/-- For `0 ≤ β₁ ≤ β₂ ≤ π`, `orthoscheme α β₂ ⊆ orthoscheme α β₁`: decreasing `β` enlarges the
orthoscheme, since `cos` is antitone on `[0, π]`. -/
private theorem orthoscheme_subset_of_le {α β₁ β₂ : ℝ} (h₁ : 0 ≤ β₁) (h₂ : β₂ ≤ π)
    (h : β₁ ≤ β₂) : orthoscheme α β₂ ⊆ orthoscheme α β₁ := by
  rintro p ⟨⟨h1, h2⟩, h3, h4⟩
  exact ⟨⟨h1, h2.trans (Real.cos_le_cos_of_nonneg_of_le_pi h₁ h₂ h)⟩, h3, h4⟩

/-- **The volume of an orthoscheme with two ideal vertices.** For `0 < α < π/2`, the orthoscheme
`S_{α,α}` has hyperbolic volume `Л(α) / 2`, where `Л` is the Lobachevsky function. -/
theorem hyperbolicVolume_orthoscheme_self {α : ℝ} (hα : 0 < α) (hα2 : α < π / 2) :
    hyperbolicVolume (orthoscheme α α) = ENNReal.ofReal (lobachevsky α / 2) := by
  have hpi := pi_pos
  set c := (π / 2 - α) / 2 with hc
  have hc0 : 0 < c := by rw [hc]; linarith
  set β : ℕ → ℝ := fun n => α + c * (1 / ((n : ℝ) + 1)) with hβ
  have hβgt : ∀ n, α < β n := fun n => by
    simp only [hβ]; have : 0 < 1 / ((n : ℝ) + 1) := by positivity
    nlinarith
  have hβlt : ∀ n, β n < π / 2 := fun n => by
    simp only [hβ]
    have : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    nlinarith
  have hβanti : Antitone β := by
    intro m n hmn
    simp only [hβ]
    have : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
    nlinarith
  have hβlim : Tendsto β atTop (𝓝 α) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul c
    simpa [hβ] using tendsto_const_nhds.add this
  set s : ℕ → Set (ℝ × ℝ × ℝ) := fun n => orthoscheme α (β n) with hs
  have hmono : Monotone s := fun m n hmn =>
    orthoscheme_subset_of_le (by linarith [hβgt n]) (by linarith [hβlt m]) (hβanti hmn)
  have hmeas : ∀ n, MeasurableSet (s n) := fun n => measurableSet_orthoscheme _ _
  have hval : ∀ n, hyperbolicVolume (s n) = ENNReal.ofReal
      ((lobachevsky (α + β n) + lobachevsky (α - β n) + 2 * lobachevsky (π / 2 - α)) / 4) :=
    fun n => hyperbolicVolume_orthoscheme hα (hβgt n) (hβlt n)
  have hlim1 := tendsto_measure_iUnion_atTop (μ := hyperbolicVolume) hmono
  have hcontf : Continuous fun b : ℝ =>
      (lobachevsky (α + b) + lobachevsky (α - b) + 2 * lobachevsky (π / 2 - α)) / 4 := by
    have := continuous_lobachevsky; fun_prop
  have hlim2 : Tendsto (fun n => hyperbolicVolume (s n)) atTop (𝓝 (ENNReal.ofReal
      ((lobachevsky (α + α) + lobachevsky (α - α) + 2 * lobachevsky (π / 2 - α)) / 4))) := by
    simp_rw [hval]
    exact (ENNReal.continuous_ofReal.tendsto _).comp ((hcontf.tendsto α).comp hβlim)
  have hU : hyperbolicVolume (⋃ n, s n) = ENNReal.ofReal (lobachevsky α / 2) := by
    rw [tendsto_nhds_unique hlim1 hlim2, lobachevsky_orthoscheme_self_identity]
  have hsub : (⋃ n, s n) ⊆ orthoscheme α α := by
    intro p hp
    obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hp
    exact orthoscheme_subset_of_le hα.le (by linarith [hβlt n]) (hβgt n).le hn
  have hdiff : orthoscheme α α ⊆ (⋃ n, s n) ∪ {p | p.1 = Real.cos α} := by
    intro p hp
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hp
    rcases eq_or_lt_of_le h2 with heq | hlt
    · exact Or.inr heq
    · left
      have hcos : Tendsto (fun n => Real.cos (β n)) atTop (𝓝 (Real.cos α)) :=
        (Real.continuous_cos.tendsto α).comp hβlim
      obtain ⟨n, hn⟩ := (hcos.eventually (lt_mem_nhds hlt)).exists
      exact Set.mem_iUnion.2 ⟨n, ⟨h1, hn.le⟩, h3, h4⟩
  have hnull : hyperbolicVolume {p : ℝ × ℝ × ℝ | p.1 = Real.cos α} = 0 :=
    hyperbolicVolume_absolutelyContinuous (volume_setOf_fst_eq _)
  rw [← hU]
  apply le_antisymm
  · calc hyperbolicVolume (orthoscheme α α) ≤ hyperbolicVolume ((⋃ n, s n) ∪
      {p | p.1 = Real.cos α}) := measure_mono hdiff
      _ ≤ hyperbolicVolume (⋃ n, s n) + hyperbolicVolume
          {p | p.1 = Real.cos α} := measure_union_le _ _
      _ = hyperbolicVolume (⋃ n, s n) := by rw [hnull, add_zero]
  · exact measure_mono hsub

/-! ### Rotations and reflections -/

/-- A map `f` of `ℝ × ℝ × ℝ` that preserves Lebesgue measure and the height `z` also preserves the
hyperbolic volume. -/
theorem measurePreserving_hyperbolicVolume {f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hf : MeasurePreserving f volume volume) (hz : ∀ p, (f p).2.2 = p.2.2) :
    MeasurePreserving f hyperbolicVolume hyperbolicVolume := by
  refine ⟨hf.measurable, Measure.ext fun S hS ↦ ?_⟩
  have hF : Measurable fun p : ℝ × ℝ × ℝ ↦ ENNReal.ofReal (p.2.2 ^ (-3 : ℝ)) :=
    ENNReal.measurable_ofReal.comp (measurable_snd.snd.pow_const _)
  rw [Measure.map_apply hf.measurable hS, hyperbolicVolume_apply' (hf.measurable hS),
    hyperbolicVolume_apply' hS, ← hf.setLIntegral_comp_preimage hS hF]
  simp only [hz]

/-- The rotation `rotate φ` maps `(x, y, z)` to `(x cos φ - y sin φ, x sin φ + y cos φ, z)`: it
turns the horizontal coordinates by the angle `φ` and keeps the height. -/
def rotate (φ : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1 * Real.cos φ - p.2.1 * Real.sin φ, p.1 * Real.sin φ + p.2.1 * Real.cos φ, p.2.2)

/-- Lebesgue measure on `ℝ × ℝ × ℝ` is invariant under every `rotate φ`. -/
theorem measurePreserving_rotate (φ : ℝ) :
    MeasurePreserving (rotate φ) (volume : Measure (ℝ × ℝ × ℝ)) volume := by
  have e1 := (measurePreserving_prodAssoc (volume : Measure ℝ) (volume : Measure ℝ)
    (volume : Measure ℝ)).symm MeasurableEquiv.prodAssoc
  have e2 : MeasurePreserving (Prod.map Complex.measurableEquivRealProd.symm (id : ℝ → ℝ))
      ((volume : Measure (ℝ × ℝ)).prod (volume : Measure ℝ)) ((volume : Measure ℂ).prod volume) :=
    (Complex.volume_preserving_equiv_real_prod.symm _).prod (MeasurePreserving.id _)
  have e3 : MeasurePreserving (Prod.map (rotation (Circle.exp φ) : ℂ → ℂ) (id : ℝ → ℝ))
      ((volume : Measure ℂ).prod (volume : Measure ℝ)) ((volume : Measure ℂ).prod volume) :=
    ((rotation (Circle.exp φ)).measurePreserving).prod (MeasurePreserving.id _)
  have e4 : MeasurePreserving (Prod.map Complex.measurableEquivRealProd (id : ℝ → ℝ))
      ((volume : Measure ℂ).prod (volume : Measure ℝ)) ((volume : Measure (ℝ × ℝ)).prod volume) :=
    Complex.volume_preserving_equiv_real_prod.prod (MeasurePreserving.id _)
  have e5 := measurePreserving_prodAssoc (volume : Measure ℝ) (volume : Measure ℝ)
    (volume : Measure ℝ)
  have hcomp := e5.comp (e4.comp (e3.comp (e2.comp e1)))
  rw [← Measure.volume_eq_prod, ← Measure.volume_eq_prod] at hcomp
  convert hcomp using 1
  funext p
  obtain ⟨x, y, z⟩ := p
  simp [rotate, MeasurableEquiv.prodAssoc, Complex.measurableEquivRealProd, rotation_apply,
    Complex.mul_re, Complex.mul_im, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]
  constructor <;> ring

/-- The map `reflect` sends `(x, y, z)` to `(x, -y, z)`, the mirror image in the plane `y = 0`. -/
def reflect (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := (p.1, -p.2.1, p.2.2)

/-- Lebesgue measure on `ℝ × ℝ × ℝ` is invariant under `reflect`. -/
theorem measurePreserving_reflect :
    MeasurePreserving reflect (volume : Measure (ℝ × ℝ × ℝ)) volume := by
  have h := (MeasurePreserving.id (volume : Measure ℝ)).prod
    ((Measure.measurePreserving_neg (volume : Measure ℝ)).prod (MeasurePreserving.id
        (volume : Measure ℝ)))
  rw [← Measure.volume_eq_prod, ← Measure.volume_eq_prod] at h
  convert h using 1
  funext p; rfl

/-- Every `rotate φ` preserves the hyperbolic volume. -/
theorem measurePreserving_rotate_hyperbolicVolume (φ : ℝ) :
    MeasurePreserving (rotate φ) hyperbolicVolume hyperbolicVolume :=
  measurePreserving_hyperbolicVolume (measurePreserving_rotate φ) fun _ ↦ rfl

/-- `reflect` preserves the hyperbolic volume. -/
theorem measurePreserving_reflect_hyperbolicVolume :
    MeasurePreserving reflect hyperbolicVolume hyperbolicVolume :=
  measurePreserving_hyperbolicVolume measurePreserving_reflect fun _ ↦ rfl

end UpperHalfSpace

end
