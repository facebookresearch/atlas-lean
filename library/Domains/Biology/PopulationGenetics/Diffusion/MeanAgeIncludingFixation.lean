/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.PopulationGenetics.Diffusion.GeneralDiffusion
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp

/-!
# Mean allele age including fixation under recurrent mutation

The mutation variance, Green kernel, potential and convolution describe the backward
operator in generations. The mean-age statement assumes positive population size and
mutation rate with `4 N_e v < 1`, and includes potential regularity and boundary conditions.

Sources: T. Maruyama, "The age of an allele in a finite population", Genetical Research
23 (1974), 137–143, equations (2)–(7) and (12), https://doi.org/10.1017/S0016672300014750;
T. Maruyama and M. Kimura, "Moments for sum of an arbitrary function of gene frequency
along a stochastic path of gene frequency change", PNAS 72 (1975), 1602–1604,
equations (4), (5), (8), (13)–(15) and (17), https://doi.org/10.1073/pnas.72.4.1602.
-/

@[expose] public section

namespace WantedExt.Biology.MeanAgeIncludingFixationWanted

open Set Filter MeasureTheory
open MathlibExt.Biology.PopulationGenetics.Diffusion
open scoped Topology

/-- The infinitesimal variance `p(1 - p)/(2 N_e)` per generation of the neutral Wright–Fisher
diffusion at effective population size `N_e`. -/
noncomputable def mutationVariance (N_e p : ℝ) : ℝ :=
  p * (1 - p) / (2 * N_e)

/-- With `k = 4 N_e v` and `a(z) = z(1 - z)/(2 N_e)`, the kernel
`2(1 - (1 - min(p, z))^(1 - k)) / ((1 - k) a(z) (1 - z)^(-k))`, which for `N_e > 0`, `v > 0`
and `4 N_e v < 1` is the Green function of `Y ↦ (1/2) a(p) Y''(p) - v p Y'(p)` with `Y(0) = 0`
and `Y'(1)` finite; for `p ∈ [0, 1]` and `z ∈ (0, 1)`. -/
noncomputable def mutationGreen (N_e v p z : ℝ) : ℝ :=
  let k := 4 * N_e * v
  2 * (1 - (1 - min p z) ^ (1 - k)) /
    ((1 - k) * mutationVariance N_e z * (1 - z) ^ (-k))

/-- The Green integral of a forcing function `K`. -/
noncomputable def mutationPotential (N_e v : ℝ) (K : ℝ → ℝ) (p : ℝ) : ℝ :=
  ∫ z in (0 : ℝ)..1, mutationGreen N_e v p z * K z

/-- The kernel convolution `F_x(p)` used in the mean allele-age ratio. -/
noncomputable def mutationAgeConvolution (N_e v x p : ℝ) : ℝ :=
  ∫ z in (0 : ℝ)..1, mutationGreen N_e v p z * mutationGreen N_e v z x

private noncomputable def shape (k p : ℝ) : ℝ :=
  1 - (1 - p) ^ (1 - k)

private theorem shape_zero (k : ℝ) : shape k 0 = 0 := by
  simp [shape]

private theorem shape_continuous (k : ℝ) (hk : k < 1) :
    Continuous (shape k) := by
  exact continuous_const.sub
    ((continuous_const.sub continuous_id).rpow_const fun _ => Or.inr (by linarith))

private theorem shape_hasDerivAt (k p : ℝ) (hp : p < 1) :
    HasDerivAt (shape k) ((1 - k) * (1 - p) ^ (-k)) p := by
  convert (((hasDerivAt_id p).const_sub 1).rpow_const
    (Or.inl (sub_pos.mpr hp).ne')).const_sub 1 using 1
  · rfl
  · simp only [id_eq]
    rw [show 1 - k - 1 = -k by ring]
    ring

private theorem shape_monotone (k : ℝ) (hk : k < 1) :
    MonotoneOn (shape k) (Icc 0 1) := by
  intro p hp q hq hpq
  dsimp [shape]
  have h := Real.rpow_le_rpow (sub_nonneg.mpr hq.2) (by linarith : 1 - q ≤ 1 - p)
    (by linarith : 0 ≤ 1 - k)
  linarith

private theorem shape_nonneg (k : ℝ) (hk : k < 1) (p : ℝ) (hp : p ∈ Icc (0 : ℝ) 1) :
    0 ≤ shape k p := by
  simpa [shape_zero] using shape_monotone k hk ⟨le_rfl, zero_le_one⟩ hp hp.1

private theorem green_factor (N_e v p z : ℝ) (hN : 0 < N_e)
    (hz : z ∈ Ioo (0 : ℝ) 1) :
    mutationGreen N_e v p z = 4 * N_e / (1 - 4 * N_e * v) *
      (shape (4 * N_e * v) (min p z) / (z * (1 - z) ^ (1 - 4 * N_e * v))) := by
  have hpow : (1 - z) ^ (1 - 4 * N_e * v) =
      (1 - z) * (1 - z) ^ (-(4 * N_e * v)) := by
    rw [show 1 - 4 * N_e * v = 1 + -(4 * N_e * v) by ring,
      Real.rpow_add (sub_pos.mpr hz.2), Real.rpow_one]
  simp only [mutationGreen, mutationVariance, shape]
  rw [hpow]
  by_cases hk : 1 - 4 * N_e * v = 0
  · simp [hk]
  · field_simp
    ring

private theorem potential_zero (N_e v : ℝ) (K : ℝ → ℝ) :
    mutationPotential N_e v K 0 = 0 := by
  unfold mutationPotential
  apply intervalIntegral.integral_zero_ae
  exact ae_of_all _ fun z hz => by
    rw [uIoc_of_le zero_le_one] at hz
    simp [mutationGreen, min_eq_left hz.1.le]

private theorem weight_integrable (k : ℝ) (hk : 0 < k) (a b : ℝ) :
    IntervalIntegrable (fun z : ℝ => (1 - z) ^ (-(1 - k))) volume a b := by
  simpa using ((intervalIntegral.intervalIntegrable_rpow'
    (a := 1 - a) (b := 1 - b) (by linarith : -1 < -(1 - k))).comp_sub_left 1)

private theorem reciprocal_integrable (k x : ℝ) (hk : 0 < k)
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    IntervalIntegrable (fun z : ℝ => 1 / (z * (1 - z) ^ (1 - k))) volume x 1 := by
  have hc : ContinuousOn (fun z : ℝ => 1 / z) (uIcc x 1) := by
    rw [uIcc_of_le hx.2.le]
    exact continuousOn_const.div continuousOn_id fun z hz => (hx.1.trans_le hz.1).ne'
  have h := (weight_integrable k hk x 1).mul_continuousOn hc
  apply (intervalIntegrable_congr (fun z hz => ?_)).mpr h
  rw [uIoc_of_le hx.2.le] at hz
  rw [Real.rpow_neg (sub_nonneg.mpr hz.2)]
  simp [div_eq_mul_inv, mul_comm]

private theorem quotient_continuous (k : ℝ) (hk : k < 1) :
    ContinuousOn (Function.update (fun z : ℝ => shape k z / z) 0 (1 - k)) (Icc 0 1) := by
  intro z hz
  by_cases hzero : z = 0
  · subst z
    have h := (shape_hasDerivAt k 0 zero_lt_one).continuousAt_div
    simpa [shape_zero] using h.continuousWithinAt (s := Icc (0 : ℝ) 1)
  · have h := (((shape_continuous k hk).continuousOn z hz).div continuousWithinAt_id hzero)
    exact h.congr_of_eventuallyEq
      ((eventually_ne_nhds hzero).filter_mono nhdsWithin_le_nhds |>.mono
        fun y hy => by simp only [Function.update_of_ne hy, Pi.div_apply, id_eq]) (by simp [hzero])

private theorem shape_quotient_integrable (k : ℝ) (hk0 : 0 < k) (hk1 : k < 1) :
    IntervalIntegrable (fun z : ℝ => shape k z / (z * (1 - z) ^ (1 - k))) volume 0 1 := by
  have hc := quotient_continuous k hk1
  rw [← uIcc_of_le (show (0 : ℝ) ≤ 1 by norm_num)] at hc
  have h := (weight_integrable k hk0 0 1).mul_continuousOn hc
  apply (intervalIntegrable_congr (fun z hz => ?_)).mpr h
  rw [uIoc_of_le zero_le_one] at hz
  rw [Function.update_of_ne hz.1.ne', Real.rpow_neg (sub_nonneg.mpr hz.2)]
  simp [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]

private theorem green_continuous_left (N_e v z : ℝ) (hk : 4 * N_e * v < 1) :
    Continuous (fun p => mutationGreen N_e v p z) := by
  unfold mutationGreen
  exact ((continuous_const.sub ((continuous_const.sub
    (continuous_id.min continuous_const)).rpow_const fun _ =>
      Or.inr (by linarith))).const_mul 2).div_const _

private theorem green_continuous_right (N_e v p : ℝ) (hN : 0 < N_e)
    (hk : 4 * N_e * v < 1) :
    ContinuousOn (mutationGreen N_e v p) (Ioo 0 1) := by
  have hnum : Continuous (fun z => shape (4 * N_e * v) (min p z)) :=
    (shape_continuous (4 * N_e * v) hk).comp (continuous_const.min continuous_id)
  have hden : ContinuousOn (fun z : ℝ => z * (1 - z) ^ (1 - 4 * N_e * v)) (Ioo 0 1) :=
    continuousOn_id.mul ((continuousOn_const.sub continuousOn_id).rpow_const
      fun _ _ => Or.inr (by linarith))
  have hc : ContinuousOn (fun z => 4 * N_e / (1 - 4 * N_e * v) *
      (shape (4 * N_e * v) (min p z) / (z * (1 - z) ^ (1 - 4 * N_e * v)))) (Ioo 0 1) :=
    continuousOn_const.mul (hnum.continuousOn.div hden fun z hz =>
    (mul_pos hz.1 (Real.rpow_pos_of_pos (sub_pos.mpr hz.2) _)).ne')
  exact hc.congr fun z hz => green_factor N_e v p z hN hz

private theorem green_nonneg_le (N_e v p z : ℝ) (hN : 0 < N_e)
    (hk : 4 * N_e * v < 1) (hp : p ∈ Icc (0 : ℝ) 1) (hz : z ∈ Ioc (0 : ℝ) 1) :
    0 ≤ mutationGreen N_e v p z ∧ mutationGreen N_e v p z ≤ mutationGreen N_e v 1 z := by
  rcases hz.2.eq_or_lt with h | h
  · subst z
    simp [mutationGreen, mutationVariance]
  · have hz' : z ∈ Ioo (0 : ℝ) 1 := ⟨hz.1, h⟩
    have hm : min p z ∈ Icc (0 : ℝ) 1 :=
      ⟨le_min hp.1 hz.1.le, (min_le_right p z).trans hz.2⟩
    have hd : 0 < z * (1 - z) ^ (1 - 4 * N_e * v) :=
      mul_pos hz.1 (Real.rpow_pos_of_pos (sub_pos.mpr h) _)
    have hc : 0 < 4 * N_e / (1 - 4 * N_e * v) := div_pos (by positivity) (by linarith)
    rw [green_factor N_e v p z hN hz', green_factor N_e v 1 z hN hz', min_eq_right hz.2]
    exact ⟨mul_nonneg hc.le (div_nonneg (shape_nonneg _ hk _ hm) hd.le),
      mul_le_mul_of_nonneg_left ((div_le_div_iff_of_pos_right hd).mpr
        (shape_monotone _ hk hm ⟨hz.1.le, hz.2⟩ (min_le_right p z))) hc.le⟩

private theorem green_one_integrable (N_e v : ℝ) (hN : 0 < N_e)
    (hv : 0 < v) (hk : 4 * N_e * v < 1) :
    IntervalIntegrable (mutationGreen N_e v 1) volume 0 1 := by
  have hi := (shape_quotient_integrable (4 * N_e * v) (by positivity) hk).const_mul
    (4 * N_e / (1 - 4 * N_e * v))
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at hi ⊢
  exact hi.congr_fun (fun z hz => by
    rw [green_factor N_e v 1 z hN hz, min_eq_right hz.2.le]) measurableSet_Ioo

private theorem green_integrable (N_e v : ℝ) (hN : 0 < N_e) (hv : 0 < v)
    (hk : 4 * N_e * v < 1) (K : ℝ → ℝ) (hK : ContinuousOn K (Icc 0 1))
    (p : ℝ) (hp : p ∈ Icc (0 : ℝ) 1) :
    IntervalIntegrable (fun z => mutationGreen N_e v p z * K z) volume 0 1 := by
  have hi := (green_one_integrable N_e v hN hv hk).mul_continuousOn
    (by simpa only [uIcc_of_le zero_le_one] using hK.norm)
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at hi ⊢
  apply hi.mono' (((green_continuous_right N_e v p hN hk).mul
    (hK.mono Ioo_subset_Icc_self)).aestronglyMeasurable measurableSet_Ioo)
  exact ae_restrict_of_forall_mem measurableSet_Ioo fun z hz => by
    have hb := green_nonneg_le N_e v p z hN hk hp ⟨hz.1, hz.2.le⟩
    simp only [Pi.mul_apply]
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg hb.1]
    exact mul_le_mul_of_nonneg_right hb.2 (norm_nonneg _)

private theorem potential_continuous (N_e v : ℝ) (hN : 0 < N_e) (hv : 0 < v)
    (hk : 4 * N_e * v < 1) (K : ℝ → ℝ) (hK : ContinuousOn K (Icc 0 1)) :
    ContinuousOn (mutationPotential N_e v K) (Icc 0 1) := by
  intro p hp
  apply intervalIntegral.continuousWithinAt_of_dominated_interval
    (bound := fun z => mutationGreen N_e v 1 z * ‖K z‖)
  · filter_upwards [self_mem_nhdsWithin] with q hq
    simpa only [uIoc_of_le zero_le_one] using
      (green_integrable N_e v hN hv hk K hK q hq).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with q hq
    exact ae_of_all _ fun z hz => by
      rw [uIoc_of_le zero_le_one] at hz
      have hb := green_nonneg_le N_e v q z hN hk hq hz
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg hb.1]
      exact mul_le_mul_of_nonneg_right hb.2 (norm_nonneg _)
  · exact (green_one_integrable N_e v hN hv hk).mul_continuousOn
      (by simpa only [uIcc_of_le zero_le_one] using hK.norm)
  · exact ae_of_all _ fun z _ =>
      ((green_continuous_left N_e v z hk).mul continuous_const).continuousOn p hp

private theorem density_continuous (k : ℝ) :
    ContinuousOn (fun z : ℝ => 1 / (z * (1 - z) ^ (1 - k))) (Ioo 0 1) := by
  exact continuousOn_const.div
    (continuousOn_id.mul ((continuousOn_const.sub continuousOn_id).rpow_const
      fun z hz => Or.inl (sub_pos.mpr hz.2).ne'))
    fun z hz => (mul_pos hz.1 (Real.rpow_pos_of_pos (sub_pos.mpr hz.2) _)).ne'

private theorem left_integrable (N_e v : ℝ) (hN : 0 < N_e) (hv : 0 < v)
    (hk : 4 * N_e * v < 1) (K : ℝ → ℝ) (hK : ContinuousOn K (Icc 0 1))
    (p : ℝ) (hp : p ∈ Icc (0 : ℝ) 1) :
    IntervalIntegrable (fun z => shape (4 * N_e * v) z /
      (z * (1 - z) ^ (1 - 4 * N_e * v)) * K z) volume 0 p := by
  have h := (shape_quotient_integrable (4 * N_e * v) (by positivity) hk).mul_continuousOn
    (by simpa only [uIcc_of_le zero_le_one] using hK)
  exact h.mono (by
    rw [uIcc_of_le hp.1, uIcc_of_le zero_le_one]
    exact Icc_subset_Icc_right hp.2) le_rfl

private theorem right_integrable (N_e v : ℝ) (hN : 0 < N_e) (hv : 0 < v)
    (K : ℝ → ℝ) (hK : ContinuousOn K (Icc 0 1))
    (p : ℝ) (hp : p ∈ Ioo (0 : ℝ) 1) :
    IntervalIntegrable (fun z : ℝ => 1 /
      (z * (1 - z) ^ (1 - 4 * N_e * v)) * K z) volume p 1 := by
  apply (reciprocal_integrable (4 * N_e * v) p (by positivity) hp).mul_continuousOn
  rw [uIcc_of_le hp.2.le]
  exact hK.mono (Icc_subset_Icc_left hp.1.le)

private theorem potential_split (N_e v : ℝ) (hN : 0 < N_e) (hv : 0 < v)
    (hk : 4 * N_e * v < 1) (K : ℝ → ℝ) (hK : ContinuousOn K (Icc 0 1))
    (p : ℝ) (hp : p ∈ Ioo (0 : ℝ) 1) :
    mutationPotential N_e v K p = 4 * N_e / (1 - 4 * N_e * v) *
      ((∫ z in (0 : ℝ)..p, shape (4 * N_e * v) z /
        (z * (1 - z) ^ (1 - 4 * N_e * v)) * K z) +
      shape (4 * N_e * v) p * ∫ z in p..1,
        1 / (z * (1 - z) ^ (1 - 4 * N_e * v)) * K z) := by
  have hL : EqOn (fun z => mutationGreen N_e v p z * K z)
      (fun z => 4 * N_e / (1 - 4 * N_e * v) *
        (shape (4 * N_e * v) z / (z * (1 - z) ^ (1 - 4 * N_e * v)) * K z)) (uIcc 0 p) := by
    intro z hz
    rw [uIcc_of_le hp.1.le] at hz
    rcases hz.1.eq_or_lt with h | h
    · subst z
      simp [mutationGreen, mutationVariance]
    · dsimp only
      rw [green_factor N_e v p z hN ⟨h, hz.2.trans_lt hp.2⟩, min_eq_right hz.2]
      ring
  have hR : EqOn (fun z => mutationGreen N_e v p z * K z)
      (fun z => (4 * N_e / (1 - 4 * N_e * v) * shape (4 * N_e * v) p) *
        (1 / (z * (1 - z) ^ (1 - 4 * N_e * v)) * K z)) (uIcc p 1) := by
    intro z hz
    rw [uIcc_of_le hp.2.le] at hz
    rcases hz.2.eq_or_lt with h | h
    · subst z
      simp [mutationGreen, mutationVariance, Real.zero_rpow (by linarith : 1 - 4 * N_e * v ≠ 0)]
    · dsimp only
      rw [green_factor N_e v p z hN ⟨hp.1.trans_le hz.1, h⟩, min_eq_left hz.1]
      ring
  have iL := (left_integrable N_e v hN hv hk K hK p (Ioo_subset_Icc_self hp)).const_mul
    (4 * N_e / (1 - 4 * N_e * v))
  have iR := (right_integrable N_e v hN hv K hK p hp).const_mul
    (4 * N_e / (1 - 4 * N_e * v) * shape (4 * N_e * v) p)
  unfold mutationPotential
  rw [← intervalIntegral.integral_add_adjacent_intervals
      ((intervalIntegrable_congr (hL.mono uIoc_subset_uIcc)).mpr iL)
      ((intervalIntegrable_congr (hR.mono uIoc_subset_uIcc)).mpr iR),
    intervalIntegral.integral_congr hL, intervalIntegral.integral_congr hR,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  ring

private theorem tail_hasDerivAt (N_e v : ℝ) (hN : 0 < N_e) (hv : 0 < v)
    (K : ℝ → ℝ) (hK : ContinuousOn K (Icc 0 1))
    (p : ℝ) (hp : p ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun q => ∫ z in q..1,
      1 / (z * (1 - z) ^ (1 - 4 * N_e * v)) * K z)
      (-(1 / (p * (1 - p) ^ (1 - 4 * N_e * v)) * K p)) p := by
  have hc := (density_continuous (4 * N_e * v)).mul (hK.mono Ioo_subset_Icc_self)
  exact intervalIntegral.integral_hasDerivAt_left (right_integrable N_e v hN hv K hK p hp)
    (hc.stronglyMeasurableAtFilter isOpen_Ioo p hp) (hc.continuousAt (Ioo_mem_nhds hp.1 hp.2))

private theorem potential_hasDerivAt (N_e v : ℝ) (hN : 0 < N_e) (hv : 0 < v)
    (hk : 4 * N_e * v < 1) (K : ℝ → ℝ) (hK : ContinuousOn K (Icc 0 1))
    (p : ℝ) (hp : p ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (mutationPotential N_e v K)
      (4 * N_e / (1 - 4 * N_e * v) * (1 - 4 * N_e * v) *
        (1 - p) ^ (-(4 * N_e * v)) *
        ∫ z in p..1, 1 / (z * (1 - z) ^ (1 - 4 * N_e * v)) * K z) p := by
  have hc : ContinuousOn (fun z => shape (4 * N_e * v) z /
      (z * (1 - z) ^ (1 - 4 * N_e * v)) * K z) (Ioo 0 1) := by
    convert ((shape_continuous (4 * N_e * v) hk).continuousOn.mul
      (density_continuous (4 * N_e * v))).mul (hK.mono Ioo_subset_Icc_self) using 1
    ext z
    simp only [Pi.mul_apply]
    ring
  have hA : HasDerivAt (fun q => ∫ z in (0 : ℝ)..q, shape (4 * N_e * v) z /
      (z * (1 - z) ^ (1 - 4 * N_e * v)) * K z)
      (shape (4 * N_e * v) p / (p * (1 - p) ^ (1 - 4 * N_e * v)) * K p) p := by
    exact intervalIntegral.integral_hasDerivAt_right
      (left_integrable N_e v hN hv hk K hK p (Ioo_subset_Icc_self hp))
      (hc.stronglyMeasurableAtFilter isOpen_Ioo p hp) (hc.continuousAt (Ioo_mem_nhds hp.1 hp.2))
  have hd := (hA.add ((shape_hasDerivAt (4 * N_e * v) p hp.2).mul
    (tail_hasDerivAt N_e v hN hv K hK p hp))).const_mul (4 * N_e / (1 - 4 * N_e * v))
  have hd' : HasDerivAt (fun q => 4 * N_e / (1 - 4 * N_e * v) *
      ((∫ z in (0 : ℝ)..q, shape (4 * N_e * v) z /
        (z * (1 - z) ^ (1 - 4 * N_e * v)) * K z) +
      shape (4 * N_e * v) q * ∫ z in q..1,
        1 / (z * (1 - z) ^ (1 - 4 * N_e * v)) * K z))
      (4 * N_e / (1 - 4 * N_e * v) * (1 - 4 * N_e * v) *
        (1 - p) ^ (-(4 * N_e * v)) *
        ∫ z in p..1, 1 / (z * (1 - z) ^ (1 - 4 * N_e * v)) * K z) p := by
    convert hd using 1
    ring
  apply hd'.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hp.1 hp.2] with q hq
  exact potential_split N_e v hN hv hk K hK q hq

private theorem potential_interior (N_e v : ℝ) (hN : 0 < N_e) (hv : 0 < v)
    (hk : 4 * N_e * v < 1) (K : ℝ → ℝ) (hK : ContinuousOn K (Icc 0 1))
    (p : ℝ) (hp : p ∈ Ioo (0 : ℝ) 1) :
    DifferentiableAt ℝ (mutationPotential N_e v K) p ∧
    DifferentiableAt ℝ (deriv (mutationPotential N_e v K)) p ∧
    diffusionGenerator (fun q => -v * q) (mutationVariance N_e)
      (mutationPotential N_e v K) p + K p = 0 := by
  let k := 4 * N_e * v
  let c := 4 * N_e / (1 - k) * (1 - k)
  let B := fun q => ∫ z in q..1, 1 / (z * (1 - z) ^ (1 - k)) * K z
  let D := fun q => c * (1 - q) ^ (-k) * B q
  have heq : deriv (mutationPotential N_e v K) =ᶠ[𝓝 p] D := by
    filter_upwards [Ioo_mem_nhds hp.1 hp.2] with q hq
    exact (potential_hasDerivAt N_e v hN hv hk K hK q hq).deriv
  have hD : HasDerivAt D
      (c * (k * (1 - p) ^ (-k - 1) * B p -
        (1 - p) ^ (-k) * (1 / (p * (1 - p) ^ (1 - k)) * K p))) p := by
    have h := ((((hasDerivAt_id p).const_sub 1).rpow_const
      (p := -k) (Or.inl (sub_pos.mpr hp.2).ne')).const_mul c).mul
      (tail_hasDerivAt N_e v hN hv K hK p hp)
    convert h using 1
    · rfl
    · dsimp only [id_eq, B, k]
      ring
  refine ⟨(potential_hasDerivAt N_e v hN hv hk K hK p hp).differentiableAt,
    (hD.congr_of_eventuallyEq heq).differentiableAt, ?_⟩
  rw [diffusionGenerator, heq.deriv_eq, hD.deriv, heq.eq_of_nhds, mutationVariance]
  have hpow : (1 - p) ^ (1 - k) = (1 - p) * (1 - p) ^ (-k) := by
    rw [show 1 - k = 1 + -k by ring, Real.rpow_add (sub_pos.mpr hp.2), Real.rpow_one]
  rw [Real.rpow_sub_one (sub_pos.mpr hp.2).ne' (-k), hpow]
  dsimp only [D, c]
  have hbase : (1 - p) ^ (-k) ≠ 0 := (Real.rpow_pos_of_pos (sub_pos.mpr hp.2) _).ne'
  have hk' : 1 - k ≠ 0 := by dsimp only [k]; linarith
  field_simp [hp.1.ne', (sub_pos.mpr hp.2).ne', hN.ne', hbase, hk']
  dsimp only [k]
  field_simp [hp.1.ne', (sub_pos.mpr hp.2).ne']
  ring

private theorem shape_pos (k p : ℝ) (hk : k < 1) (hp : p ∈ Ioo (0 : ℝ) 1) :
    0 < shape k p := by
  exact sub_pos.mpr (Real.rpow_lt_one (sub_pos.mpr hp.2).le (sub_lt_self 1 hp.1) (by linarith))

private theorem normalized_green (N_e v x p z : ℝ) (hN : 0 < N_e)
    (hk : 4 * N_e * v < 1) (hx : x ∈ Ioo (0 : ℝ) 1)
    (hp : p ∈ Ioo (0 : ℝ) x) (hz : z ∈ Ioo (0 : ℝ) 1) :
    mutationGreen N_e v p z * mutationGreen N_e v z x / mutationGreen N_e v p x =
      mutationGreen N_e v x z *
        (shape (4 * N_e * v) (min p z) / shape (4 * N_e * v) p) := by
  have hu := (shape_pos (4 * N_e * v) p hk ⟨hp.1, hp.2.trans hx.2⟩).ne'
  have hc : 4 * N_e / (1 - 4 * N_e * v) ≠ 0 :=
    (div_pos (by positivity) (by linarith)).ne'
  have hdx : x * (1 - x) ^ (1 - 4 * N_e * v) ≠ 0 :=
    (mul_pos hx.1 (Real.rpow_pos_of_pos (sub_pos.mpr hx.2) _)).ne'
  have hdz : z * (1 - z) ^ (1 - 4 * N_e * v) ≠ 0 :=
    (mul_pos hz.1 (Real.rpow_pos_of_pos (sub_pos.mpr hz.2) _)).ne'
  rw [green_factor N_e v p z hN hz, green_factor N_e v z x hN hx,
    green_factor N_e v p x hN hx, green_factor N_e v x z hN hz,
    min_eq_left hp.2.le, min_comm z x]
  field_simp [hx.1.ne', hz.1.ne',
    (Real.rpow_pos_of_pos (sub_pos.mpr hx.2) (1 - 4 * N_e * v)).ne',
    (Real.rpow_pos_of_pos (sub_pos.mpr hz.2) (1 - 4 * N_e * v)).ne']

private theorem normalized_bound (N_e v x p z : ℝ) (hN : 0 < N_e)
    (hk : 4 * N_e * v < 1) (hx : x ∈ Ioo (0 : ℝ) 1)
    (hp : p ∈ Ioo (0 : ℝ) x) (hz : z ∈ Ioc (0 : ℝ) 1) :
    ‖mutationGreen N_e v p z * mutationGreen N_e v z x / mutationGreen N_e v p x‖ ≤
      mutationGreen N_e v x z := by
  rcases hz.2.eq_or_lt with h | h
  · subst z
    simp [mutationGreen, mutationVariance]
  · have hp' : p ∈ Ioo (0 : ℝ) 1 := ⟨hp.1, hp.2.trans hx.2⟩
    have hm : min p z ∈ Icc (0 : ℝ) 1 :=
      ⟨le_min hp.1.le hz.1.le, (min_le_left p z).trans hp'.2.le⟩
    have hu := shape_pos (4 * N_e * v) p hk hp'
    have hg := (green_nonneg_le N_e v x z hN hk (Ioo_subset_Icc_self hx) hz).1
    rw [normalized_green N_e v x p z hN hk hx hp ⟨hz.1, h⟩,
      Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hg (div_nonneg (shape_nonneg _ hk _ hm) hu.le))]
    exact mul_le_of_le_one_right hg ((div_le_one hu).mpr
      (shape_monotone _ hk hm (Ioo_subset_Icc_self hp') (min_le_left p z)))

private theorem age_limit (N_e v : ℝ) (hN : 0 < N_e) (hv : 0 < v)
    (hk : 4 * N_e * v < 1) (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun p => mutationAgeConvolution N_e v x p / mutationGreen N_e v p x)
      (𝓝[>] 0) (𝓝 (mutationPotential N_e v (fun _ => 1) x)) := by
  have hevent : ∀ᶠ p : ℝ in 𝓝[>] 0, p ∈ Ioo (0 : ℝ) x := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds hx.1).filter_mono nhdsWithin_le_nhds] with p hp hpx
    exact ⟨hp, hpx⟩
  have hib : IntervalIntegrable (mutationGreen N_e v x) volume 0 1 := by
    simpa only [mul_one] using (green_integrable N_e v hN hv hk (fun _ => 1)
      continuousOn_const x (Ioo_subset_Icc_self hx))
  have hl := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (F := fun p z => mutationGreen N_e v p z * mutationGreen N_e v z x / mutationGreen N_e v p x)
    (f := mutationGreen N_e v x) (a := 0) (b := 1) (μ := volume) (l := 𝓝[>] 0)
    (mutationGreen N_e v x) ?_ ?_ hib ?_
  · simpa only [mutationAgeConvolution, mutationPotential, mul_one,
      intervalIntegral.integral_div] using hl
  · filter_upwards [hevent] with p hp
    simpa only [uIoc_of_le zero_le_one] using
      ((green_integrable N_e v hN hv hk (fun z => mutationGreen N_e v z x)
        (green_continuous_left N_e v x hk).continuousOn p
        (Ioo_subset_Icc_self ⟨hp.1, hp.2.trans hx.2⟩)).div_const
        (mutationGreen N_e v p x)).aestronglyMeasurable
  · filter_upwards [hevent] with p hp
    exact ae_of_all _ fun z hz => by
      rw [uIoc_of_le zero_le_one] at hz
      exact normalized_bound N_e v x p z hN hk hx hp hz
  · exact ae_of_all _ fun z hz => by
      rw [uIoc_of_le zero_le_one] at hz
      rcases hz.2.eq_or_lt with h | h
      · subst z
        simp [mutationGreen, mutationVariance]
      · apply tendsto_const_nhds.congr'
        filter_upwards [hevent, (eventually_lt_nhds hz.1).filter_mono nhdsWithin_le_nhds]
          with p hp hpz
        rw [normalized_green N_e v x p z hN hk hx hp ⟨hz.1, h⟩, min_eq_left hpz.le,
          div_self (shape_pos _ p hk ⟨hp.1, hp.2.trans hx.2⟩).ne', mul_one]

private theorem potential_derivative_limit (N_e v : ℝ) (hN : 0 < N_e) (hv : 0 < v)
    (hk : 4 * N_e * v < 1) (K : ℝ → ℝ) (hK : ContinuousOn K (Icc 0 1)) :
    Tendsto (deriv (mutationPotential N_e v K)) (𝓝[<] 1) (𝓝 (K 1 / v)) := by
  let k := 4 * N_e * v
  let B := fun p => ∫ z in p..1, 1 / (z * (1 - z) ^ (1 - k)) * K z
  have hk0 : 0 < k := by dsimp only [k]; positivity
  have hevent : ∀ᶠ p : ℝ in 𝓝[<] 1, p ∈ Ioo (0 : ℝ) 1 := by
    rw [← nhdsWithin_Ioo_eq_nhdsLT zero_lt_one]
    exact self_mem_nhdsWithin
  have hKlim : Tendsto K (𝓝[<] 1) (𝓝 (K 1)) := by
    rw [← nhdsWithin_Ioo_eq_nhdsLT zero_lt_one]
    exact ((hK 1 ⟨zero_le_one, le_rfl⟩).mono Ioo_subset_Icc_self).tendsto
  have hB0 : Tendsto B (𝓝[<] 1) (𝓝 0) := by
    have hi := right_integrable N_e v hN hv K hK (1 / 2) (by norm_num)
    have hi' := (intervalIntegrable_iff_integrableOn_Icc_of_le
      (by norm_num : (1 / 2 : ℝ) ≤ 1)).mp hi
    have hc := intervalIntegral.continuousOn_primitive_interval_left
      (a := (1 / 2 : ℝ)) (b := 1) (μ := volume)
      (f := fun z => 1 / (z * (1 - z) ^ (1 - 4 * N_e * v)) * K z)
      (by simpa only [uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] using hi')
    rw [← nhdsWithin_Ioo_eq_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)]
    rw [uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at hc
    have hh := (hc 1 (by norm_num)).mono Ioo_subset_Icc_self
    simpa only [B, intervalIntegral.integral_same] using hh.tendsto
  have hg0 : Tendsto (fun p : ℝ => (1 - p) ^ k) (𝓝[<] 1) (𝓝 0) := by
    have hc : Continuous (fun p : ℝ => (1 - p) ^ k) :=
      (continuous_const.sub continuous_id).rpow_const fun _ => Or.inr hk0.le
    simpa only [sub_self, Real.zero_rpow hk0.ne'] using
      (hc.continuousAt (x := 1)).tendsto.mono_left (nhdsWithin_le_nhds (s := Iio (1 : ℝ)))
  have hg' : ∀ p ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun q : ℝ => (1 - q) ^ k) (-k * (1 - p) ^ (k - 1)) p := by
    intro p hp
    convert ((hasDerivAt_id p).const_sub 1).rpow_const (p := k)
      (Or.inl (sub_pos.mpr hp.2).ne') using 1
    · rfl
    · simp only [id_eq]
      ring
  have hdiv : Tendsto (fun p : ℝ =>
      (-(1 / (p * (1 - p) ^ (1 - k)) * K p)) / (-k * (1 - p) ^ (k - 1)))
      (𝓝[<] 1) (𝓝 (K 1 / k)) := by
    have hh : Tendsto (fun p : ℝ => K p / (k * p)) (𝓝[<] 1) (𝓝 (K 1 / k)) := by
      convert hKlim.div (tendsto_const_nhds.mul
        (tendsto_id.mono_left nhdsWithin_le_nhds)) (by simpa using hk0.ne') using 1
      · funext p
        simp only [Pi.div_apply, id_eq]
      · simp only [mul_one]
    apply hh.congr'
    filter_upwards [hevent] with p hp
    rw [show k - 1 = -(1 - k) by ring, Real.rpow_neg (sub_pos.mpr hp.2).le]
    field_simp [hp.1.ne', hk0.ne', (Real.rpow_pos_of_pos (sub_pos.mpr hp.2) (1 - k)).ne']
  have hl := HasDerivAt.lhopital_zero_left_on_Ioo zero_lt_one
    (fun p hp => tail_hasDerivAt N_e v hN hv K hK p hp) hg'
    (fun p hp => mul_ne_zero (neg_ne_zero.mpr hk0.ne')
      (Real.rpow_pos_of_pos (sub_pos.mpr hp.2) _).ne') hB0 hg0 hdiv
  have hlim : 4 * N_e * (K 1 / k) = K 1 / v := by
    dsimp only [k]
    field_simp
  rw [← hlim]
  apply (hl.const_mul (4 * N_e)).congr'
  filter_upwards [hevent] with p hp
  rw [(potential_hasDerivAt N_e v hN hv hk K hK p hp).deriv,
    Real.rpow_neg (sub_pos.mpr hp.2).le]
  dsimp only [B, k]
  field_simp

private theorem potential_boundary (N_e v : ℝ) (hN : 0 < N_e) (hv : 0 < v)
    (hk : 4 * N_e * v < 1) (K : ℝ → ℝ) (hK : ContinuousOn K (Icc 0 1)) :
    ∃ d : ℝ, HasDerivWithinAt (mutationPotential N_e v K) d (Icc 0 1) 1 ∧
      Tendsto (deriv (mutationPotential N_e v K)) (𝓝[<] 1) (𝓝 d) := by
  have hl := potential_derivative_limit N_e v hN hv hk K hK
  refine ⟨K 1 / v, ?_, hl⟩
  have hd : DifferentiableOn ℝ (mutationPotential N_e v K) (Ioo 0 1) := fun p hp =>
    (potential_hasDerivAt N_e v hN hv hk K hK p hp).differentiableAt.differentiableWithinAt
  have hc := ((potential_continuous N_e v hN hv hk K hK) 1
    ⟨zero_le_one, le_rfl⟩).mono Ioo_subset_Icc_self
  have hs : Ioo (0 : ℝ) 1 ∈ 𝓝[<] 1 := by
    rw [← nhdsWithin_Ioo_eq_nhdsLT zero_lt_one]
    exact self_mem_nhdsWithin
  exact (hasDerivWithinAt_Iic_of_tendsto_deriv hd hc hs hl).mono fun _ hz => hz.2

/-- **Mean age including fixation under recurrent mutation.** For real `N_e > 0` and
`v > 0` with `k = 4 N_e v < 1`, the per-generation drift is `b(p) = -v p` and the variance
is `mutationVariance N_e p`. The kernel `mutationGreen` inverts the negative diffusion
generator for every continuous forcing on `[0, 1]`, with value zero at the lower boundary
and a finite derivative at the upper boundary. Finiteness is expressed by a one-sided
derivative and the finite limit of the interior derivatives. The integrals are integrable,
and the convolution-to-kernel ratio has the stated limit as the initial frequency tends
to zero from above. The age is measured in generations and includes periods at fixation
before loss at zero.

Sources: T. Maruyama, "The age of an allele in a finite population", Genetical Research
23 (1974), 137–143, equations (2)–(7) and (12), https://doi.org/10.1017/S0016672300014750;
T. Maruyama and M. Kimura, "Moments for sum of an arbitrary function of gene frequency
along a stochastic path of gene frequency change", PNAS 72 (1975), 1602–1604,
equations (4), (5), (8), (13)–(15) and (17), https://doi.org/10.1073/pnas.72.4.1602. -/
public theorem meanAgeIncludingFixation
    (N_e v : ℝ) (hN_e : 0 < N_e) (hv : 0 < v) (hk : 4 * N_e * v < 1) :
    let k := 4 * N_e * v
    (∀ (K : ℝ → ℝ), ContinuousOn K (Icc 0 1) →
      (∀ p ∈ Icc (0 : ℝ) 1,
        IntervalIntegrable (fun z => mutationGreen N_e v p z * K z) volume 0 1) ∧
      ContinuousOn (mutationPotential N_e v K) (Icc 0 1) ∧
      DifferentiableOn ℝ (mutationPotential N_e v K) (Ioo 0 1) ∧
      DifferentiableOn ℝ (deriv (mutationPotential N_e v K)) (Ioo 0 1) ∧
      (∀ p ∈ Ioo (0 : ℝ) 1,
        diffusionGenerator (fun q => -v * q) (mutationVariance N_e)
          (mutationPotential N_e v K) p + K p = 0) ∧
      mutationPotential N_e v K 0 = 0 ∧
      (∃ d : ℝ, HasDerivWithinAt (mutationPotential N_e v K) d (Icc 0 1) 1 ∧
        Tendsto (deriv (mutationPotential N_e v K)) (𝓝[<] 1) (𝓝 d))) ∧
    (∀ x ∈ Ioo (0 : ℝ) 1,
      (∀ p ∈ Ioo (0 : ℝ) 1,
        IntervalIntegrable
          (fun z => mutationGreen N_e v p z * mutationGreen N_e v z x) volume 0 1) ∧
      IntervalIntegrable
        (fun ξ : ℝ => (1 - (1 - ξ) ^ (1 - k)) / (ξ * (1 - ξ) ^ (1 - k)))
        volume 0 x ∧
      IntervalIntegrable (fun ξ : ℝ => 1 / (ξ * (1 - ξ) ^ (1 - k))) volume x 1 ∧
      Tendsto (fun p => mutationAgeConvolution N_e v x p / mutationGreen N_e v p x)
        (𝓝[>] 0)
        (𝓝 (4 * N_e / (1 - k) *
          ((∫ ξ in (0 : ℝ)..x,
              (1 - (1 - ξ) ^ (1 - k)) / (ξ * (1 - ξ) ^ (1 - k))) +
            (1 - (1 - x) ^ (1 - k)) *
              ∫ ξ in x..1, 1 / (ξ * (1 - ξ) ^ (1 - k))))))
    := by
  constructor
  · intro K hK
    refine ⟨fun p hp => green_integrable N_e v hN_e hv hk K hK p hp,
      potential_continuous N_e v hN_e hv hk K hK,
      fun p hp => (potential_interior N_e v hN_e hv hk K hK p hp).1.differentiableWithinAt,
      fun p hp => (potential_interior N_e v hN_e hv hk K hK p hp).2.1.differentiableWithinAt,
      fun p hp => (potential_interior N_e v hN_e hv hk K hK p hp).2.2,
      potential_zero N_e v K, potential_boundary N_e v hN_e hv hk K hK⟩
  · intro x hx
    refine ⟨fun p hp => green_integrable N_e v hN_e hv hk
      (fun z => mutationGreen N_e v z x) (green_continuous_left N_e v x hk).continuousOn p
        (Ioo_subset_Icc_self hp), ?_, reciprocal_integrable (4 * N_e * v) x (by positivity) hx, ?_⟩
    · simpa only [shape, mul_one] using
        (left_integrable N_e v hN_e hv hk (fun _ => 1) continuousOn_const x
          (Ioo_subset_Icc_self hx))
    · have hs := potential_split N_e v hN_e hv hk (fun _ => 1) continuousOn_const x hx
      simp only [mul_one, shape] at hs
      rw [← hs]
      exact age_limit N_e v hN_e hv hk x hx

end WantedExt.Biology.MeanAgeIncludingFixationWanted
