/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.PopulationGenetics.Diffusion.GeneralDiffusion
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp

/-!
# Mean age before fixation of a neutral allele under recurrent mutation

The scale density and scale function are specialized to recurrent mutation.
The normalized convolution converges by dominated convergence; its limiting
integral splits at the interior frequency. The mutation rate may be zero.

## Main results

* `Domains.Biology.MeanAgeBeforeFixation.tendsto_meanAgeBeforeFixation_zero`:
  the mean age limit for positive effective population size, nonnegative mutation
  and `4 * N_e * v < 1`, at an interior frequency.

Sources: T. Maruyama, "The age of an allele in a finite population", Genetical Research
23 (1974), 137–143, equation (10), p. 140; model and Green function in equations (2)–(8),
pp. 138–139, https://doi.org/10.1017/S0016672300014750.
T. Maruyama and M. Kimura, "Moments for sum of an arbitrary function of gene frequency along
a stochastic path of gene frequency change", PNAS 72 (1975), 1602–1604, equations (4), (5),
(8), (11)–(12), (15)–(16), pp. 1602–1603, https://doi.org/10.1073/pnas.72.4.1602.
-/

@[expose] public section

namespace Domains.Biology.MeanAgeBeforeFixation

open Filter Set MeasureTheory
open MathlibExt.Biology.PopulationGenetics.Diffusion
open scoped Topology

private theorem drift_integral (N_e v y : ℝ) (hy : y ∈ Ico (0 : ℝ) 1) :
    (∫ z in (0 : ℝ)..y, 2 * (-v * z) / (z * (1 - z) / (2 * N_e))) =
      (4 * N_e * v) * Real.log (1 - y) := by
  have he : (∫ z in (0 : ℝ)..y, 2 * (-v * z) / (z * (1 - z) / (2 * N_e))) =
      ∫ z in (0 : ℝ)..y, -(4 * N_e * v) * (1 / (1 - z)) := by
    apply intervalIntegral.integral_congr_Ioo_of_le hy.1
    intro z hz
    field_simp [hz.1.ne']
    ring
  rw [he, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_left (fun z : ℝ => 1 / z) 1,
    integral_one_div_of_pos (sub_pos.mpr hy.2) (by norm_num)]
  simp only [sub_zero, one_div, Real.log_inv]
  ring

private theorem mutation_density (N_e v y : ℝ) (hy : y ∈ Ico (0 : ℝ) 1) :
    scaleDensity (fun p => -v * p) (fun p => p * (1 - p) / (2 * N_e)) y =
      (1 - y) ^ (-(4 * N_e * v)) := by
  rw [scaleDensity, drift_integral N_e v y hy,
    Real.rpow_def_of_pos (sub_pos.mpr hy.2)]
  congr 1
  ring

private theorem mutation_scale (N_e v p : ℝ) (hk : 4 * N_e * v < 1)
    (hp : p ∈ Icc (0 : ℝ) 1) :
    scaleFunction (fun y => -v * y) (fun y => y * (1 - y) / (2 * N_e)) p =
      (1 - (1 - p) ^ (1 - 4 * N_e * v)) / (1 - 4 * N_e * v) := by
  rw [scaleFunction]
  have he : (∫ y in (0 : ℝ)..p,
      scaleDensity (fun y => -v * y) (fun y => y * (1 - y) / (2 * N_e)) y) =
      ∫ y in (0 : ℝ)..p, (1 - y) ^ (-(4 * N_e * v)) := by
    apply intervalIntegral.integral_congr_Ioo_of_le hp.1
    intro y hy
    exact mutation_density N_e v y ⟨hy.1.le, hy.2.trans_le hp.2⟩
  rw [he, intervalIntegral.integral_comp_sub_left
    (fun y : ℝ => y ^ (-(4 * N_e * v))) 1, integral_rpow (Or.inl (by linarith))]
  simp only [sub_zero, Real.one_rpow]
  rw [show -(4 * N_e * v) + 1 = 1 - 4 * N_e * v by ring]

private theorem mutation_kernel (N_e v p z : ℝ) (hN : 0 < N_e)
    (hk : 4 * N_e * v < 1) (hp : p ∈ Icc (0 : ℝ) 1) (hz : z ∈ Ioo (0 : ℝ) 1) :
    greenFunction (fun y => -v * y) (fun y => y * (1 - y) / (2 * N_e)) p z =
      4 * N_e / (1 - 4 * N_e * v) *
        ((1 - (1 - min p z) ^ (1 - 4 * N_e * v)) *
          (1 - max p z) ^ (1 - 4 * N_e * v) /
            (z * (1 - z) ^ (1 - 4 * N_e * v))) := by
  have hq : 1 - 4 * N_e * v ≠ 0 := (sub_pos.mpr hk).ne'
  have hmin : min p z ∈ Icc (0 : ℝ) 1 :=
    ⟨le_min hp.1 hz.1.le, (min_le_left p z).trans hp.2⟩
  have hmax : max p z ∈ Icc (0 : ℝ) 1 :=
    ⟨hp.1.trans (le_max_left p z), max_le hp.2 hz.2.le⟩
  have hr : (1 - z) ^ (1 - 4 * N_e * v) =
      (1 - z) * (1 - z) ^ (-(4 * N_e * v)) := by
    rw [show 1 - 4 * N_e * v = 1 + -(4 * N_e * v) by ring,
      Real.rpow_add (sub_pos.mpr hz.2), Real.rpow_one]
  rw [greenFunction, mutation_scale N_e v (min p z) hk hmin,
    mutation_scale N_e v (max p z) hk hmax,
    mutation_scale N_e v 1 hk ⟨zero_le_one, le_rfl⟩,
    mutation_density N_e v z ⟨hz.1.le, hz.2⟩]
  simp only [sub_self, Real.zero_rpow hq, sub_zero]
  rw [hr]
  field_simp [hN.ne', hq]
  ring

private noncomputable def tail (q p : ℝ) : ℝ := (1 - p) ^ q

private noncomputable def shape (q p : ℝ) : ℝ := 1 - tail q p

private noncomputable def kernel (C q p z : ℝ) : ℝ :=
  C * (shape q (min p z) * tail q (max p z) / (z * tail q z))

private noncomputable def limitIntegrand (C q x z : ℝ) : ℝ :=
  C * shape q (min z x) * tail q (max z x) / (z * tail q x)

private theorem tail_continuous (q : ℝ) (hq : 0 < q) : Continuous (tail q) := by
  exact (continuous_const.sub continuous_id).rpow_const fun _ => Or.inr hq.le

private theorem shape_continuous (q : ℝ) (hq : 0 < q) : Continuous (shape q) :=
  continuous_const.sub (tail_continuous q hq)

private theorem shape_derivative (q : ℝ) : HasDerivAt (shape q) q 0 := by
  convert (((hasDerivAt_id (0 : ℝ)).const_sub 1).rpow_const
    (Or.inl (by norm_num : (1 : ℝ) - 0 ≠ 0))).const_sub 1 using 1
  · rfl
  · simp

private theorem shape_monotone (q : ℝ) (hq : 0 < q) :
    MonotoneOn (shape q) (Icc (0 : ℝ) 1) := by
  intro a ha b hb hab
  have h := Real.rpow_le_rpow (sub_nonneg.mpr hb.2)
    (by linarith : 1 - b ≤ 1 - a) hq.le
  dsimp [shape, tail]
  linarith

private theorem shape_nonneg (q z : ℝ) (hq : 0 < q) (hz : z ∈ Icc (0 : ℝ) 1) :
    0 ≤ shape q z := by
  simpa [shape, tail] using shape_monotone q hq ⟨le_rfl, zero_le_one⟩ hz hz.1

private theorem shape_pos (q z : ℝ) (hq : 0 < q) (hz : z ∈ Ioo (0 : ℝ) 1) :
    0 < shape q z := by
  exact sub_pos.mpr (Real.rpow_lt_one (sub_pos.mpr hz.2).le
    (sub_lt_self 1 hz.1) hq)

private theorem quotient_integrable (q x : ℝ) (hq : 0 < q)
    (hx : x ∈ Icc (0 : ℝ) 1) :
    IntervalIntegrable (fun z => shape q z / z) volume 0 x := by
  have hc : ContinuousOn (Function.update (fun z => shape q z / z) 0 q) (Icc 0 x) := by
    intro z hz
    by_cases hzero : z = 0
    · subst z
      have h := (shape_derivative q).continuousAt_div
      simpa [shape, tail] using h.continuousWithinAt (s := Icc (0 : ℝ) x)
    · have h := ((shape_continuous q hq).continuousAt.div continuousAt_id hzero)
      exact h.continuousWithinAt.congr_of_eventuallyEq
        ((eventually_ne_nhds hzero).filter_mono nhdsWithin_le_nhds |>.mono
          fun y hy => by simp [Function.update_of_ne hy]) (by simp [hzero])
  have hi : IntervalIntegrable (Function.update (fun z => shape q z / z) 0 q)
      volume 0 x := (hc.mono (by rw [uIcc_of_le hx.1])).intervalIntegrable
  apply (intervalIntegrable_congr (fun z hz => ?_)).mpr hi
  rw [uIoc_of_le hx.1] at hz
  simp [Function.update_of_ne hz.1.ne']

private theorem limit_left (C q x z : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1)
    (hz : z ≤ x) : limitIntegrand C q x z = C * (shape q z / z) := by
  have ht : tail q x ≠ 0 := (Real.rpow_pos_of_pos (sub_pos.mpr hx.2) q).ne'
  rw [limitIntegrand, min_eq_left hz, max_eq_right hz]
  field_simp

private theorem limit_right (C q x z : ℝ) (hxz : x ≤ z) :
    limitIntegrand C q x z = C * shape q x / tail q x * (tail q z / z) := by
  rw [limitIntegrand, min_eq_right hxz, max_eq_left hxz]
  ring

private theorem limit_integrable (C q x : ℝ) (hq : 0 < q)
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    IntervalIntegrable (limitIntegrand C q x) volume 0 1 := by
  have hL : IntervalIntegrable (limitIntegrand C q x) volume 0 x := by
    apply (intervalIntegrable_congr (fun z hz => ?_)).mpr
      ((quotient_integrable q x hq (Ioo_subset_Icc_self hx)).const_mul C)
    rw [uIoc_of_le hx.1.le] at hz
    exact limit_left C q x z hx hz.2
  have hc : ContinuousOn (fun z => tail q z / z) (uIcc x 1) := by
    rw [uIcc_of_le hx.2.le]
    exact (tail_continuous q hq).continuousOn.div continuousOn_id
      fun z hz => (hx.1.trans_le hz.1).ne'
  have hR : IntervalIntegrable (limitIntegrand C q x) volume x 1 := by
    apply (intervalIntegrable_congr (fun z hz => ?_)).mpr
      (hc.intervalIntegrable.const_mul (C * shape q x / tail q x))
    rw [uIoc_of_le hx.2.le] at hz
    exact limit_right C q x z hz.1.le
  exact hL.trans hR

private theorem limit_integral (C q x : ℝ) (hq : 0 < q)
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    (∫ z in (0 : ℝ)..1, limitIntegrand C q x z) =
      C * ((∫ z in (0 : ℝ)..x, shape q z / z) +
        shape q x / tail q x * ∫ z in x..1, tail q z / z) := by
  have hi := limit_integrable C q x hq hx
  have hL : IntervalIntegrable (limitIntegrand C q x) volume 0 x :=
    hi.mono_set (by
      rw [uIcc_of_le zero_le_one, uIcc_of_le hx.1.le]
      exact Icc_subset_Icc le_rfl hx.2.le)
  have hR : IntervalIntegrable (limitIntegrand C q x) volume x 1 :=
    hi.mono_set (by
      rw [uIcc_of_le zero_le_one, uIcc_of_le hx.2.le]
      exact Icc_subset_Icc hx.1.le le_rfl)
  rw [← intervalIntegral.integral_add_adjacent_intervals hL hR,
    intervalIntegral.integral_congr (fun z hz => limit_left C q x z hx (by
      rw [uIcc_of_le hx.1.le] at hz
      exact hz.2)),
    intervalIntegral.integral_congr (fun z hz => limit_right C q x z (by
      rw [uIcc_of_le hx.2.le] at hz
      exact hz.1)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  ring

private theorem normalized_kernel (C q x p z : ℝ) (hC : 0 < C) (hq : 0 < q)
    (hx : x ∈ Ioo (0 : ℝ) 1) (hp : p ∈ Ioo (0 : ℝ) x)
    (hz : z ∈ Ioo (0 : ℝ) 1) :
    kernel C q p z * kernel C q z x / kernel C q p x =
      limitIntegrand C q x z * (shape q (min p z) / shape q p) *
        (tail q (max p z) / tail q z) := by
  have hu := (shape_pos q p hq ⟨hp.1, hp.2.trans hx.2⟩).ne'
  have htx := (Real.rpow_pos_of_pos (sub_pos.mpr hx.2) q).ne'
  have htz := (Real.rpow_pos_of_pos (sub_pos.mpr hz.2) q).ne'
  simp only [kernel, limitIntegrand, min_eq_left hp.2.le, max_eq_right hp.2.le,
    min_comm z x, max_comm z x]
  dsimp [tail] at htx htz ⊢
  field_simp [hC.ne', hu, htx, htz, hx.1.ne', hz.1.ne']

private theorem normalized_bound (C q x p z : ℝ) (hC : 0 < C) (hq : 0 < q)
    (hx : x ∈ Ioo (0 : ℝ) 1) (hp : p ∈ Ioo (0 : ℝ) x)
    (hz : z ∈ Ioc (0 : ℝ) 1) :
    ‖kernel C q p z * kernel C q z x / kernel C q p x‖ ≤
      limitIntegrand C q x z := by
  rcases hz.2.eq_or_lt with he | he
  · subst z
    simp [kernel, limitIntegrand, tail, Real.zero_rpow hq.ne', hx.2.le]
  · have hz' : z ∈ Ioo (0 : ℝ) 1 := ⟨hz.1, he⟩
    have hp' : p ∈ Ioo (0 : ℝ) 1 := ⟨hp.1, hp.2.trans hx.2⟩
    have hm : min p z ∈ Icc (0 : ℝ) 1 :=
      ⟨le_min hp.1.le hz.1.le, (min_le_left p z).trans hp'.2.le⟩
    have hmx : min z x ∈ Icc (0 : ℝ) 1 :=
      ⟨le_min hz.1.le hx.1.le, (min_le_left z x).trans hz.2⟩
    have hmax : max p z ≤ 1 := max_le hp'.2.le hz.2
    have hu := shape_pos q p hq hp'
    have ht := Real.rpow_pos_of_pos (sub_pos.mpr he) q
    have hr₁ : 0 ≤ shape q (min p z) / shape q p :=
      div_nonneg (shape_nonneg q _ hq hm) hu.le
    have hr₁' : shape q (min p z) / shape q p ≤ 1 := by
      apply (div_le_one hu).mpr
      exact shape_monotone q hq hm (Ioo_subset_Icc_self hp') (min_le_left p z)
    have hr₂ : 0 ≤ tail q (max p z) / tail q z := by
      exact div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hmax) q) ht.le
    have hr₂' : tail q (max p z) / tail q z ≤ 1 := by
      apply (div_le_one ht).mpr
      exact Real.rpow_le_rpow (sub_nonneg.mpr hmax)
        (by linarith [le_max_right p z]) hq.le
    have hL : 0 ≤ limitIntegrand C q x z := by
      exact div_nonneg (mul_nonneg (mul_nonneg hC.le (shape_nonneg q _ hq hmx))
        (Real.rpow_nonneg (sub_nonneg.mpr (max_le hz.2 hx.2.le)) q))
          (mul_nonneg hz.1.le (Real.rpow_pos_of_pos (sub_pos.mpr hx.2) q).le)
    rw [normalized_kernel C q x p z hC hq hx hp hz',
      Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg hL hr₁) hr₂)]
    exact (mul_le_of_le_one_right (mul_nonneg hL hr₁) hr₂').trans
      (mul_le_of_le_one_right hL hr₁')

private theorem kernel_measurable_right (C q p : ℝ) (hq : 0 < q) :
    Measurable (kernel C q p) := by
  have hu : Continuous (fun z => shape q (min p z)) :=
    (shape_continuous q hq).comp (continuous_const.min continuous_id)
  have ht : Continuous (fun z => tail q (max p z)) :=
    (tail_continuous q hq).comp (continuous_const.max continuous_id)
  exact measurable_const.mul ((hu.mul ht).measurable.div
    (measurable_id.mul (tail_continuous q hq).measurable))

private theorem kernel_continuous_left (C q x : ℝ) (hq : 0 < q) :
    Continuous (fun z => kernel C q z x) := by
  exact continuous_const.mul (((shape_continuous q hq).comp
    (continuous_id.min continuous_const)).mul ((tail_continuous q hq).comp
      (continuous_id.max continuous_const)) |>.div_const (x * tail q x))

private theorem kernel_age_limit (C q x : ℝ) (hC : 0 < C) (hq : 0 < q)
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun p => (∫ z in (0 : ℝ)..1, kernel C q p z * kernel C q z x) /
      kernel C q p x) (𝓝[>] 0)
      (𝓝 (C * ((∫ z in (0 : ℝ)..x, shape q z / z) +
        shape q x / tail q x * ∫ z in x..1, tail q z / z))) := by
  have hevent : ∀ᶠ p : ℝ in 𝓝[>] 0, p ∈ Ioo (0 : ℝ) x := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds hx.1).filter_mono nhdsWithin_le_nhds] with p hp hpx
    exact ⟨hp, hpx⟩
  have hl := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (F := fun p z => kernel C q p z * kernel C q z x / kernel C q p x)
    (f := limitIntegrand C q x) (a := 0) (b := 1) (μ := volume) (l := 𝓝[>] 0)
    (limitIntegrand C q x) ?_ ?_ (limit_integrable C q x hq hx) ?_
  · rw [limit_integral C q x hq hx] at hl
    simpa only [intervalIntegral.integral_div] using hl
  · exact Eventually.of_forall fun p =>
      (((kernel_measurable_right C q p hq).mul
        (kernel_continuous_left C q x hq).measurable).div_const
          (kernel C q p x)).aestronglyMeasurable
  · filter_upwards [hevent] with p hp
    exact ae_of_all _ fun z hz => by
      rw [uIoc_of_le zero_le_one] at hz
      exact normalized_bound C q x p z hC hq hx hp hz
  · exact ae_of_all _ fun z hz => by
      rw [uIoc_of_le zero_le_one] at hz
      rcases hz.2.eq_or_lt with he | he
      · subst z
        simp [kernel, limitIntegrand, tail, Real.zero_rpow hq.ne', hx.2.le]
      · apply tendsto_const_nhds.congr'
        filter_upwards [hevent, (eventually_lt_nhds hz.1).filter_mono nhdsWithin_le_nhds]
          with p hp hpz
        rw [normalized_kernel C q x p z hC hq hx hp ⟨hz.1, he⟩,
          min_eq_left hpz.le, max_eq_right hpz.le,
          div_self (shape_pos q p hq ⟨hp.1, hp.2.trans hx.2⟩).ne',
          div_self (show tail q z ≠ 0 from
            (Real.rpow_pos_of_pos (sub_pos.mpr he) q).ne'), mul_one, mul_one]

private theorem kernel_closed (N_e v p z : ℝ) (hN : 0 < N_e)
    (hk : 4 * N_e * v < 1) (hp : p ∈ Icc (0 : ℝ) 1)
    (hz : z ∈ Icc (0 : ℝ) 1) :
    greenFunction (fun y => -v * y) (fun y => y * (1 - y) / (2 * N_e)) p z =
      kernel (4 * N_e / (1 - 4 * N_e * v)) (1 - 4 * N_e * v) p z := by
  by_cases hz0 : z = 0
  · subst z
    simp [greenFunction, kernel]
  by_cases hz1 : z = 1
  · subst z
    simp [greenFunction, kernel, tail, Real.zero_rpow (sub_pos.mpr hk).ne']
  simpa only [kernel, shape, tail] using
    mutation_kernel N_e v p z hN hk hp
      ⟨lt_of_le_of_ne hz.1 (Ne.symm hz0), lt_of_le_of_ne hz.2 hz1⟩

/-- **Mean age before fixation under recurrent mutation.** For `N_e > 0`, `v ≥ 0` and
`k = 4 * N_e * v < 1`, use the drift `b(p) = -v*p` and per-generation variance
`a(p) = p*(1-p)/(2*N_e)`. Here `Φ` is the Dirichlet Green function `greenFunction b a`.
For `x ∈ (0,1)`, the right-sided limit of `F(p)/Φ(p,x)`, with
`F(p) = ∫₀¹ Φ(p,z)*Φ(z,x) dz`, is the integral expression below, in generations.

Sources: T. Maruyama, "The age of an allele in a finite population", Genetical Research
23 (1974), 137–143, equation (10), p. 140; model and Green function in equations (2)–(8),
pp. 138–139, https://doi.org/10.1017/S0016672300014750.
T. Maruyama and M. Kimura, "Moments for sum of an arbitrary function of gene frequency along
a stochastic path of gene frequency change", PNAS 72 (1975), 1602–1604, equations (4), (5),
(8), (11)–(12), (15)–(16), pp. 1602–1603, https://doi.org/10.1073/pnas.72.4.1602. -/
public theorem tendsto_meanAgeBeforeFixation_zero (N_e v x : ℝ)
    (hN_e : 0 < N_e) (hv : 0 ≤ v) (hk : 4 * N_e * v < 1) (hx : x ∈ Ioo (0 : ℝ) 1) :
    let k := 4 * N_e * v
    let b := fun p : ℝ => -v * p
    let a := fun p : ℝ => p * (1 - p) / (2 * N_e)
    let u := fun p : ℝ => 1 - (1 - p) ^ (1 - k)
    let Φ := MathlibExt.Biology.PopulationGenetics.Diffusion.greenFunction b a
    let F := fun p : ℝ => ∫ z in (0 : ℝ)..1, Φ p z * Φ z x
    Tendsto (fun p : ℝ => F p / Φ p x) (𝓝[>] 0)
      (𝓝 (4 * N_e / (1 - k) *
        ((∫ ξ in (0 : ℝ)..x, u ξ / ξ) +
          u x / (1 - x) ^ (1 - k) *
            ∫ ξ in x..1, (1 - ξ) ^ (1 - k) / ξ)))
    := by
  dsimp only
  have hk0 : 0 ≤ 4 * N_e * v := mul_nonneg (by positivity) hv
  have hq : 0 < 1 - 4 * N_e * v := by linarith
  have hC : 0 < 4 * N_e / (1 - 4 * N_e * v) := div_pos (by positivity) hq
  apply (kernel_age_limit (4 * N_e / (1 - 4 * N_e * v))
    (1 - 4 * N_e * v) x hC hq hx).congr'
  have hevent : ∀ᶠ p : ℝ in 𝓝[>] 0, p ∈ Icc (0 : ℝ) 1 := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono
        nhdsWithin_le_nhds] with p hp hp1
    exact ⟨hp.le, hp1.le⟩
  filter_upwards [hevent] with p hp
  rw [kernel_closed N_e v p x hN_e hk hp (Ioo_subset_Icc_self hx)]
  congr 1
  apply intervalIntegral.integral_congr
  intro z hz
  rw [uIcc_of_le zero_le_one] at hz
  dsimp only
  rw [kernel_closed N_e v p z hN_e hk hp hz,
    kernel_closed N_e v z x hN_e hk hz (Ioo_subset_Icc_self hx)]

end Domains.Biology.MeanAgeBeforeFixation
