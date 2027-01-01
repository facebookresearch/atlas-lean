/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Order.Group.Lattice
public import Domains.Biology.PatternFormation.ZeroRangeChemotaxis.Pde

import Mathlib.Tactic

/-!
# Limits of time-integrated error terms

The time integrals of the truncation error of the fugacity, of its smoothing error and of the
environment error tend to zero.
-/

@[expose] public section

namespace WantedExt.Biology.ZeroRangeChemotaxisWanted.Internal

open MeasureTheory Set Filter Topology UnitAddTorus
open scoped ENNReal Real

variable {d N K : ℕ} {a b gs g0 : ℝ} {ρ Ψ : ℝ → Torus d → ℝ}

namespace LimitSol

-- Square of the part of the fugacity above a level.
private theorem integrable_trunc (h : LimitSol d a b gs g0 ρ Ψ) (hb : 0 ≤ b * gs) {T : ℝ}
    (hT : 0 ≤ T) (A0 : ℝ) :
    Integrable (fun z : ℝ × Torus d => (if A0 < Ψ z.1 z.2 then Ψ z.1 z.2 else 0) ^ 2)
      ((volume.restrict (Ioc 0 T)).prod (torusVolume d)) := by
  refine (h.integrable_sq_Ψ hb hT).mono' ?_ (Eventually.of_forall fun z => ?_)
  · exact ((Measurable.ite (measurableSet_lt measurable_const h.measΨ) h.measΨ
      measurable_const).pow_const 2).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    split_ifs
    · exact le_rfl
    · simpa using sq_nonneg (Ψ z.1 z.2)

/-- The square mean of the part of the fugacity above `A0` is integrable in time on `[0, T]`. -/
theorem intervalIntegrable_trunc (h : LimitSol d a b gs g0 ρ Ψ) (hb : 0 ≤ b * gs) {T : ℝ}
    (hT : 0 ≤ T) (A0 : ℝ) :
    IntervalIntegrable (fun s => ∫ u, (if A0 < Ψ s u then Ψ s u else 0) ^ 2 ∂torusVolume d)
      volume 0 T := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
  exact (h.integrable_trunc hb hT A0).integral_prod_left

/-- The time-integrated square mean of the fugacity above `A0` tends to `0` as `A0 → ∞`. -/
theorem tendsto_trunc (h : LimitSol d a b gs g0 ρ Ψ) (hb : 0 ≤ b * gs) {T : ℝ} (hT : 0 ≤ T) :
    Tendsto (fun A0 : ℕ => ∫ s in (0)..T,
      ∫ u, (if (A0 : ℝ) < Ψ s u then Ψ s u else 0) ^ 2 ∂torusVolume d) atTop (𝓝 0) := by
  have h1 : ∀ A0 : ℕ, ∫ s in (0)..T,
      ∫ u, (if (A0 : ℝ) < Ψ s u then Ψ s u else 0) ^ 2 ∂torusVolume d =
      ∫ z, (if (A0 : ℝ) < Ψ z.1 z.2 then Ψ z.1 z.2 else 0) ^ 2
        ∂((volume.restrict (Ioc 0 T)).prod (torusVolume d)) := fun A0 => by
    rw [intervalIntegral.integral_of_le hT, integral_prod _ (h.integrable_trunc hb hT A0)]
  simp only [h1]
  suffices h2 : Tendsto (fun A0 : ℕ => ∫ z : ℝ × Torus d,
      (if (A0 : ℝ) < Ψ z.1 z.2 then Ψ z.1 z.2 else 0) ^ 2
        ∂((volume.restrict (Ioc 0 T)).prod (torusVolume d))) atTop
      (𝓝 (∫ _z : ℝ × Torus d, (0 : ℝ) ∂((volume.restrict (Ioc 0 T)).prod (torusVolume d)))) by
    rwa [integral_zero] at h2
  refine tendsto_integral_of_dominated_convergence (fun z => Ψ z.1 z.2 ^ 2)
    (fun A0 => (h.integrable_trunc hb hT A0).aestronglyMeasurable) (h.integrable_sq_Ψ hb hT)
    (fun A0 => Eventually.of_forall fun z => ?_) (Eventually.of_forall fun z => ?_)
  · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    split_ifs
    · exact le_rfl
    · simpa using sq_nonneg (Ψ z.1 z.2)
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ⌈Ψ z.1 z.2⌉₊] with A0 hA0
    rw [ite_eq_right (not_lt.2 (Nat.ceil_le.1 hA0))]
    simp

/-- The fugacity truncated at `A0` is jointly measurable. -/
theorem meas_min (h : LimitSol d a b gs g0 ρ Ψ) (A0 : ℝ) :
    Measurable fun z : ℝ × Torus d => min (Ψ z.1 z.2) A0 := h.measΨ.min measurable_const

/-- The fugacity truncated at `A0 ≥ 0` is integrable at each time. -/
theorem int_min (h : LimitSol d a b gs g0 ρ Ψ) {A0 : ℝ} (hA0 : 0 ≤ A0) (s : ℝ) :
    Integrable (fun u => min (Ψ s u) A0) (torusVolume d) :=
  integrable_of_bdd ((h.meas_Ψ s).min measurable_const) (C := A0) fun u => by
    rw [abs_of_nonneg (le_min (h.Ψ_nonneg s u) hA0)]; exact min_le_right _ _

/-- For `K > 0`, the mean smoothing error of the fugacity truncated at `A0 ≥ 0` is at most `A0`. -/
theorem abs_smoothErr_le (h : LimitSol d a b gs g0 ρ Ψ) (hK : 0 < K) {A0 : ℝ} (hA0 : 0 ≤ A0)
    (s : ℝ) :
    |∫ u, |smooth K (fun w => min (Ψ s w) A0) u - min (Ψ s u) A0| ∂torusVolume d| ≤ A0 := by
  rw [abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
  have h1 : ∫ u, |smooth K (fun w => min (Ψ s w) A0) u - min (Ψ s u) A0| ∂torusVolume d ≤
      ∫ _u, A0 ∂torusVolume d := by
    refine integral_mono ((integrable_of_continuous (continuous_smooth K (h.int_min hA0 s))).sub
      (h.int_min hA0 s)).abs (integrable_const _) fun u => ?_
    have h2 := smooth_nonneg K (f := fun w => min (Ψ s w) A0)
      (fun w => le_min (h.Ψ_nonneg s w) hA0) u
    have h3 := smooth_le hK (h.int_min hA0 s) (fun w => min_le_right (Ψ s w) A0) u
    have h4 : 0 ≤ min (Ψ s u) A0 := le_min (h.Ψ_nonneg s u) hA0
    have h5 : min (Ψ s u) A0 ≤ A0 := min_le_right _ _
    simp only
    rw [abs_le]
    constructor <;> linarith
  simpa using h1

/-- The mean smoothing error of the fugacity truncated at `A0 ≥ 0` is measurable in time. -/
theorem meas_smoothErr (h : LimitSol d a b gs g0 ρ Ψ) (K : ℕ) {A0 : ℝ} (hA0 : 0 ≤ A0) :
    Measurable fun s => ∫ u, |smooth K (fun w => min (Ψ s w) A0) u - min (Ψ s u) A0|
      ∂torusVolume d :=
  measurable_integral (f := fun s u => |smooth K (fun w => min (Ψ s w) A0) u - min (Ψ s u) A0|)
    (((meas_smooth (f := fun s w => min (Ψ s w) A0) (h.meas_min A0) (h.int_min hA0) K).sub
      (h.meas_min A0)).abs)

/-- The time integral of the mean smoothing error at level `A0 ≥ 0` tends to `0` as `K → ∞`. -/
theorem tendsto_smoothErr (h : LimitSol d a b gs g0 ρ Ψ) {A0 : ℝ} (hA0 : 0 ≤ A0) (T : ℝ) :
    Tendsto (fun K : ℕ => ∫ s in (0)..T,
      ∫ u, |smooth K (fun w => min (Ψ s w) A0) u - min (Ψ s u) A0| ∂torusVolume d) atTop
      (𝓝 0) := by
  suffices h2 : Tendsto (fun K : ℕ => ∫ s in (0)..T,
      ∫ u, |smooth K (fun w => min (Ψ s w) A0) u - min (Ψ s u) A0| ∂torusVolume d) atTop
      (𝓝 (∫ _s in (0)..T, (0 : ℝ))) by
    rwa [intervalIntegral.integral_zero] at h2
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => A0)
    (Eventually.of_forall fun K => (h.meas_smoothErr K hA0).aestronglyMeasurable) ?_
    (intervalIntegrable_const (μ := volume)) (Eventually.of_forall fun s _ => ?_)
  · filter_upwards [eventually_gt_atTop 0] with K hK
    exact Eventually.of_forall fun s _ => h.abs_smoothErr_le hK hA0 s
  · exact tendsto_integral_abs_smooth_sub (h.int_min hA0 s)

end LimitSol

section Environment

variable {g : ℕ → ℝ}

/-- For jointly measurable functions with `ψ ≥ 0`, `envDiff` is measurable in time. -/
theorem meas_envDiff [NeZero N] (hg : IsRate g gs g0) {p : Site d N → ℝ} (hp0 : ∀ x, 0 < p x)
    {ψ r h : ℝ → Torus d → ℝ} (hψ : Measurable fun z : ℝ × Torus d => ψ z.1 z.2)
    (hr : Measurable fun z : ℝ × Torus d => r z.1 z.2)
    (hh : Measurable fun z : ℝ × Torus d => h z.1 z.2) (hψ0 : ∀ s u, 0 ≤ ψ s u) :
    Measurable fun s => envDiff g p (ψ s) (r s) (h s) := by
  have h1 : Continuous fun x : ℝ => siteMean g (max x 0) :=
    (continuousOn_siteMean hg).comp_continuous (continuous_id.max continuous_const)
      fun x => le_max_right _ _
  have h2 : Measurable fun z : ℝ × Torus d => ψ z.1 z.2 / p (cell N z.2) :=
    hψ.div ((measurable_of_countable p).comp (measurable_cell.comp measurable_snd))
  have h3 : Measurable fun z : ℝ × Torus d => siteMean g (ψ z.1 z.2 / p (cell N z.2)) := by
    have h4 : (fun z : ℝ × Torus d => siteMean g (ψ z.1 z.2 / p (cell N z.2))) =
        (fun x : ℝ => siteMean g (max x 0)) ∘ fun z : ℝ × Torus d =>
          ψ z.1 z.2 / p (cell N z.2) := by
      funext z
      simp only [Function.comp_apply]
      rw [max_eq_left (div_nonneg (hψ0 _ _) (hp0 _).le)]
    rw [h4]
    exact h1.measurable.comp h2
  exact LimitSol.measurable_integral
    (f := fun s u => (siteMean g (ψ s u / p (cell N u)) - r s u) * h s u) ((h3.sub hr).mul hh)

/-- If `0 ≤ ψ ≤ A0`, `0 ≤ r ≤ A0 / (a g0)` and `|h| ≤ Ch`, then `|envDiff| ≤ A0 / (a g0) * Ch`. -/
theorem abs_envDiff_le [NeZero N] (hg : IsRate g gs g0) (ha : 0 < a) {p : Site d N → ℝ}
    (hpa : ∀ x, a ≤ p x) {ψ r h : Torus d → ℝ} {A0 Ch : ℝ}
    (hψ0 : ∀ u, 0 ≤ ψ u) (hψA : ∀ u, ψ u ≤ A0) (hr0 : ∀ u, 0 ≤ r u)
    (hrA : ∀ u, r u ≤ A0 / (a * g0)) (hh : ∀ u, |h u| ≤ Ch) :
    |envDiff g p ψ r h| ≤ A0 / (a * g0) * Ch := by
  have hg0 := hg.slope_pos
  have hA0 : 0 ≤ A0 := (hψ0 0).trans (hψA 0)
  have h1 := norm_integral_le_of_norm_le_const (μ := torusVolume d)
    (f := fun u => (siteMean g (ψ u / p (cell N u)) - r u) * h u) (C := A0 / (a * g0) * Ch)
    (Eventually.of_forall fun u => ?_)
  · simpa [envDiff] using h1
  · have hP0 : 0 < p (cell N u) := ha.trans_le (hpa _)
    have h2 : siteMean g (ψ u / p (cell N u)) ≤ A0 / (a * g0) := by
      refine (siteMean_le hg (div_nonneg (hψ0 u) hP0.le)).trans ?_
      rw [div_div]
      exact div_le_div₀ hA0 (hψA u) (by positivity) (mul_le_mul_of_nonneg_right (hpa _) hg0.le)
    have h3 := siteMean_nonneg hg (div_nonneg (hψ0 u) hP0.le)
    rw [norm_mul]
    refine mul_le_mul ?_ (hh u) (norm_nonneg _) (by positivity)
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [hr0 u, hrA u]

/-- For bounded data, `∫ |envDiff|` over `[0, T]` tends to `0` if `envDiff` does at each time. -/
theorem tendsto_integral_abs_envDiff (hg : IsRate g gs g0) (ha : 0 < a)
    {p : (n : ℕ) → Site d (n + 1) → ℝ} (hpa : ∀ n x, a ≤ p n x) {ψ r h : ℝ → Torus d → ℝ}
    {A0 Ch : ℝ} (hψ : Measurable fun z : ℝ × Torus d => ψ z.1 z.2)
    (hr : Measurable fun z : ℝ × Torus d => r z.1 z.2)
    (hh : Measurable fun z : ℝ × Torus d => h z.1 z.2) (hψ0 : ∀ s u, 0 ≤ ψ s u)
    (hψA : ∀ s u, ψ s u ≤ A0) (hr0 : ∀ s u, 0 ≤ r s u) (hrA : ∀ s u, r s u ≤ A0 / (a * g0))
    (hhC : ∀ s u, |h s u| ≤ Ch)
    (hlim : ∀ s, Tendsto (fun n => envDiff g (p n) (ψ s) (r s) (h s)) atTop (𝓝 0)) (T : ℝ) :
    Tendsto (fun n => ∫ s in (0)..T, |envDiff g (p n) (ψ s) (r s) (h s)|) atTop (𝓝 0) := by
  suffices h2 : Tendsto (fun n => ∫ s in (0)..T, |envDiff g (p n) (ψ s) (r s) (h s)|) atTop
      (𝓝 (∫ _s in (0)..T, (0 : ℝ))) by
    rwa [intervalIntegral.integral_zero] at h2
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ => A0 / (a * g0) * Ch)
    (Eventually.of_forall fun n => (meas_envDiff hg (fun x => ha.trans_le (hpa n x)) hψ hr hh
      hψ0).abs.aestronglyMeasurable) (Eventually.of_forall fun n => Eventually.of_forall
        fun s _ => ?_) (intervalIntegrable_const (μ := volume))
    (Eventually.of_forall fun s _ => ?_)
  · rw [Real.norm_eq_abs, abs_abs]
    exact abs_envDiff_le hg ha (hpa n) (hψ0 s) (hψA s) (hr0 s) (hrA s) (hhC s)
  · simpa using (hlim s).abs

end Environment

end WantedExt.Biology.ZeroRangeChemotaxisWanted.Internal
