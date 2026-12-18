/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.SIRAsymptotics
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Domains.Biology.Epidemiology.SIRSingleSwitchIntervention
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Optimal single-switch intervention in the SIR model

`exists_unique_singleSwitch_optimal` gives the optimal switch time, its threshold
characterization, and uniqueness of the optimal control up to almost-everywhere equality
on `[0,T]`. At negative times only measurability is required.
-/

@[expose] public section

namespace WantedExt.Biology.SingleSwitchOptimalInterventionWanted

open Set MeasureTheory
open scoped Topology

/-- A control $\sigma$ is admissible when it is measurable, $0 \le \sigma(t) \le \sigma_0$ for every
$t \in [0, T]$, and $\sigma(t) = \sigma_0$ for $t > T$. -/
def AdmissibleControl (σ₀ T : ℝ) (σ : ℝ → ℝ) : Prop :=
  Measurable σ ∧ (∀ t ∈ Icc 0 T, σ t ∈ Icc 0 σ₀) ∧ ∀ t, T < t → σ t = σ₀

/-- The controlled SIR equations in integral form: on $[0, T]$, $x$ and $y$ are continuous,
$t \mapsto \gamma \sigma(t) x(t) y(t)$ is integrable, $0 < x(t)$, $0 < y(t)$ and
$x(t) + y(t) \le 1$, and $x(t) = x_0 - \int_0^t \gamma \sigma x y \, ds$ and
$y(t) = y_0 + \int_0^t (\gamma \sigma x y - \gamma y) \, ds$. The removed fraction is
`1 - x - y`. -/
structure IsControlledSolution (γ T x₀ y₀ : ℝ) (σ x y : ℝ → ℝ) : Prop where
  continuous_susceptible : ContinuousOn x (Icc 0 T)
  continuous_infected : ContinuousOn y (Icc 0 T)
  incidence_integrable : IntervalIntegrable (fun t => γ * σ t * x t * y t) volume 0 T
  feasible : ∀ t ∈ Icc 0 T, 0 < x t ∧ 0 < y t ∧ x t + y t ≤ 1
  susceptible_eq : ∀ t ∈ Icc 0 T,
    x t = x₀ - ∫ s in 0..t, γ * σ s * x s * y s
  infected_eq : ∀ t ∈ Icc 0 T,
    y t = y₀ + ∫ s in 0..t, γ * σ s * x s * y s - γ * y s

/-- For `γ > 0`, `σ₀ > 0`, `x,y ≥ 0` and `x + y ≤ 1`, the eventual susceptible fraction
of the uncontrolled continuation from `(x, y)`. It is the limit supplied by
`IsSolution.tendsto_final_size` for a normalized SIR solution with transmission rate `γ * σ₀`
and initial removed fraction `1 - x - y`. The definition returns zero otherwise. -/
noncomputable def finalSusceptibles (γ σ₀ x y : ℝ) : ℝ := by
  classical
  by_cases h : 0 < γ ∧ 0 < σ₀ ∧ 0 ≤ x ∧ 0 ≤ y ∧ x + y ≤ 1
  · obtain ⟨hγ, hσ₀, hx, hy, hxy⟩ := h
    let e := MathlibExt.Biology.Epidemiology.SIR.exists_isSolution_nonneg
      (β := γ * σ₀) (N := 1) hγ.le hx hy (sub_nonneg.mpr hxy)
    have hd := e.choose_spec.choose_spec.choose_spec
    exact (hd.1.tendsto_final_size (mul_nonneg hγ.le hσ₀.le) hγ (by norm_num)
      (by simpa only [hd.2.1] using hx)
      (by simpa only [hd.2.2.1] using hy)
      (by simpa only [hd.2.2.2.1] using sub_nonneg.mpr hxy)).choose
  · exact 0

/-- The single-switch control: $\sigma_0$ for $t < \tau$, $0$ for $\tau \le t \le T$, and
$\sigma_0$ for $t > T$. -/
noncomputable def singleSwitch (σ₀ T τ t : ℝ) : ℝ :=
  if t < τ ∨ T < t then σ₀ else 0

open Filter Real MathlibExt.Biology.Epidemiology.SIR
open Domains.Biology.Epidemiology.SIRSingleSwitchIntervention

private theorem subinterval {a b T : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
    uIcc a b ⊆ uIcc 0 T := by
  rw [uIcc_of_le hab, uIcc_of_le (ha.trans (hab.trans hb))]
  exact Icc_subset_Icc ha hb

private theorem finalSusceptibles_eq {γ σ₀ x y : ℝ} (hγ : 0 < γ) (hσ₀ : 0 < σ₀)
    (hx : 0 < x) (hy : 0 < y) (hxy : x + y ≤ 1) :
    finalSusceptibles γ σ₀ x y = finalSusceptible σ₀ x y := by
  classical
  unfold finalSusceptibles
  split
  · rename_i h
    obtain ⟨hγ', hσ₀', hx', hy', hxy'⟩ := h
    let e := exists_isSolution_nonneg (β := γ * σ₀) (N := 1) hγ'.le hx' hy'
      (sub_nonneg.mpr hxy')
    have hd := e.choose_spec.choose_spec.choose_spec
    have hs := hd.1.tendsto_final_size (mul_nonneg hγ'.le hσ₀'.le) hγ' zero_le_one
      (by simpa only [hd.2.1] using hx')
      (by simpa only [hd.2.2.1] using hy')
      (by simpa only [hd.2.2.2.1] using sub_nonneg.mpr hxy')
    change hs.choose = _
    apply tendsto_nhds_unique hs.choose_spec.choose_spec.1
    simpa only [hd.2.1, hd.2.2.1] using
      tendsto_finalSusceptible_of_isSolution hd.1 hγ hσ₀
        (by simpa only [hd.2.1] using hx) (by simpa only [hd.2.2.1] using hy)
        (by simpa only [hd.2.2.2.1] using sub_nonneg.mpr hxy')
  · rename_i h
    exact (h ⟨hγ, hσ₀, hx.le, hy.le, hxy⟩).elim

private theorem integral_congr_on {a b : ℝ} {s : Set ℝ} {f g : ℝ → ℝ}
    (hsub : uIcc a b ⊆ s) (heq : f =ᵐ[volume.restrict s] g) :
    (∫ t in a..b, f t) = ∫ t in a..b, g t :=
  intervalIntegral.integral_congr_ae_restrict
    (ae_mono (Measure.restrict_mono (uIoc_subset_uIcc.trans hsub) le_rfl) heq)

private theorem admissible_to_library {σ₀ T : ℝ} {σ : ℝ → ℝ}
    (hσ : AdmissibleControl σ₀ T σ) : IsAdmissibleControl σ₀ T σ :=
  ⟨hσ.1, Eventually.of_forall hσ.2.1⟩

private theorem initial_values {γ T x₀ y₀ : ℝ} {σ x y : ℝ → ℝ}
    (h : IsControlledSolution γ T x₀ y₀ σ x y) (hT : 0 ≤ T) :
    x 0 = x₀ ∧ y 0 = y₀ := by
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  exact ⟨by simpa using h.susceptible_eq 0 h0, by simpa using h.infected_eq 0 h0⟩

private theorem controlled_to_library {γ T x₀ y₀ : ℝ} {σ ρ x y : ℝ → ℝ}
    (h : IsControlledSolution γ T x₀ y₀ σ x y) (hT : 0 ≤ T)
    (heq : σ =ᵐ[volume.restrict (Icc 0 T)] ρ) :
    Domains.Biology.Epidemiology.SIRSingleSwitchIntervention.IsControlledSolution γ T ρ x y := by
  obtain ⟨hx, hy⟩ := initial_values h hT
  refine ⟨h.continuous_susceptible, h.continuous_infected, ?_, ?_⟩
  · intro t ht
    rw [hx, h.susceptible_eq t ht]
    congr 1
    apply integral_congr_on (s := Icc 0 T) (by
      rw [uIcc_of_le ht.1]
      exact Icc_subset_Icc le_rfl ht.2)
    filter_upwards [heq] with s hs
    rw [hs]
  · intro t ht
    rw [hy, h.infected_eq t ht]
    congr 1
    apply integral_congr_on (s := Icc 0 T) (by
      rw [uIcc_of_le ht.1]
      exact Icc_subset_Icc le_rfl ht.2)
    filter_upwards [heq] with s hs
    rw [hs]

private theorem singleSwitch_admissible {σ₀ : ℝ} (hσ₀ : 0 ≤ σ₀) (T τ : ℝ) :
    AdmissibleControl σ₀ T (singleSwitch σ₀ T τ) := by
  refine ⟨Measurable.ite (measurableSet_Iio.union measurableSet_Ioi)
    measurable_const measurable_const, ?_, ?_⟩
  · intro t _
    unfold singleSwitch
    split_ifs
    · exact ⟨hσ₀, le_rfl⟩
    · exact ⟨le_rfl, hσ₀⟩
  · intro t ht
    simp [singleSwitch, ht]

private theorem switch_eqOn {σ₀ T τ : ℝ} :
    EqOn (singleSwitch σ₀ T τ) (singleSwitchControl σ₀ τ) (Icc 0 T) :=
  fun _ ht => by simp [singleSwitch, singleSwitchControl, not_lt_of_ge ht.2]

private theorem exists_switch_solution {γ σ₀ T x₀ y₀ τ : ℝ} {u v r : ℝ → ℝ}
    (hu : IsSolution (γ * σ₀) γ 1 u v r) (hγ : 0 ≤ γ) (hσ₀ : 0 ≤ σ₀)
    (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) (hpop : x₀ + y₀ ≤ 1)
    (hu₀ : u 0 = x₀) (hv₀ : v 0 = y₀) (hr₀ : r 0 = 1 - x₀ - y₀)
    (hτ : τ ∈ Icc 0 T) :
    ∃ x y : ℝ → ℝ, IsControlledSolution γ T x₀ y₀ (singleSwitch σ₀ T τ) x y ∧
      (∀ t ∈ Icc 0 τ, x t = u t ∧ y t = v t) ∧
      ∀ t ∈ Icc τ T, x t = u τ ∧ y t = v τ * exp (-(γ * (t - τ))) := by
  obtain ⟨x, y, h, hbefore, hafter⟩ :=
    exists_isControlledSolution_singleSwitch hu hσ₀ hτ
  have hT := hτ.1.trans hτ.2
  have hxe := (hbefore 0 ⟨le_rfl, hτ.1⟩).1.trans hu₀
  have hye := (hbefore 0 ⟨le_rfl, hτ.1⟩).2.trans hv₀
  have hS : ∀ t, 0 ≤ t → 0 < u t ∧ 0 < v t ∧ u t + v t ≤ 1 := by
    intro t ht
    refine ⟨(hu.susceptible_pos_iff ht).2 (hu₀ ▸ hx₀),
      (hu.infected_pos_iff ht).2 (hv₀ ▸ hy₀), ?_⟩
    have hrt := (hu.nonneg hγ (hu₀ ▸ hx₀.le) (hv₀ ▸ hy₀.le)
      (hr₀ ▸ (show 0 ≤ 1 - x₀ - y₀ by linarith)) ht).2.2
    linarith [hu.total_eq ht, hu₀, hv₀, hr₀]
  have hadm := admissible_to_library (singleSwitch_admissible hσ₀ T τ)
  have hxc : ContinuousOn x (uIcc 0 T) := uIcc_of_le hT ▸ h.continuousOn_susceptible
  have hyc : ContinuousOn y (uIcc 0 T) := uIcc_of_le hT ▸ h.continuousOn_infected
  refine ⟨x, y, ⟨h.continuousOn_susceptible, h.continuousOn_infected,
    (((hadm.intervalIntegrable hT).const_mul γ).mul_continuousOn hxc).mul_continuousOn hyc,
    ?_, ?_, ?_⟩, hbefore, hafter⟩
  · intro t ht
    rcases le_total t τ with hle | hge
    · obtain ⟨hxt, hyt⟩ := hbefore t ⟨ht.1, hle⟩
      simpa only [hxt, hyt] using hS t ht.1
    · obtain ⟨hxt, hyt⟩ := hafter t ⟨hge, ht.2⟩
      obtain ⟨huτ, hvτ, huvτ⟩ := hS τ hτ.1
      have hexp : exp (-(γ * (t - τ))) ≤ 1 :=
        exp_le_one_iff.2 (neg_nonpos.mpr (mul_nonneg hγ (sub_nonneg.mpr hge)))
      refine ⟨hxt ▸ huτ, hyt ▸ mul_pos hvτ (exp_pos _), ?_⟩
      rw [hxt, hyt]
      linarith [mul_le_of_le_one_right hvτ.le hexp]
  · intro t ht
    rw [h.susceptible_eq t ht, hxe]
    congr 1
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ht.1] at hs
    simp only [switch_eqOn (show s ∈ Icc 0 T from ⟨hs.1, hs.2.trans ht.2⟩)]
  · intro t ht
    rw [h.infected_eq t ht, hye]
    congr 1
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ht.1] at hs
    simp only [switch_eqOn (show s ∈ Icc 0 T from ⟨hs.1, hs.2.trans ht.2⟩)]

private theorem absolutelyContinuous_of_integral {T : ℝ} {f g : ℝ → ℝ} {c : ℝ}
    (hg : IntervalIntegrable g volume 0 T)
    (hf : ∀ t ∈ uIcc 0 T, f t = c + ∫ s in 0..t, g s) :
    AbsolutelyContinuousOnInterval f 0 T := by
  refine ((contDiffOn_const (c := c) (s := uIcc (0 : ℝ) T)).absolutelyContinuousOnInterval.add
    (hg.absolutelyContinuousOnInterval_intervalIntegral (c := 0) left_mem_uIcc)).congr ?_
  exact fun t ht => (hf t ht).symm

private theorem controlled_ac {γ T x₀ y₀ : ℝ} {σ x y : ℝ → ℝ}
    (h : IsControlledSolution γ T x₀ y₀ σ x y) (hT : 0 ≤ T) :
    AbsolutelyContinuousOnInterval x 0 T ∧ AbsolutelyContinuousOnInterval y 0 T := by
  have hyc : ContinuousOn y (uIcc 0 T) := uIcc_of_le hT ▸ h.continuous_infected
  refine ⟨absolutelyContinuous_of_integral (c := x₀) h.incidence_integrable.neg ?_,
    absolutelyContinuous_of_integral (c := y₀)
      (h.incidence_integrable.sub (hyc.intervalIntegrable.const_mul γ)) ?_⟩
  · intro t ht
    change x t = x₀ + ∫ s in 0..t, -(γ * σ s * x s * y s)
    rw [intervalIntegral.integral_neg, ← sub_eq_add_neg]
    exact h.susceptible_eq t (uIcc_of_le hT ▸ ht)
  · exact fun t ht => h.infected_eq t (uIcc_of_le hT ▸ ht)

private theorem controlled_derivatives {γ T x₀ y₀ : ℝ} {σ x y : ℝ → ℝ}
    (h : IsControlledSolution γ T x₀ y₀ σ x y) (hT : 0 ≤ T) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasDerivAt x (-(γ * σ t * x t * y t)) t ∧
        HasDerivAt y (γ * σ t * x t * y t - γ * y t) t := by
  have hyc : ContinuousOn y (uIcc 0 T) := uIcc_of_le hT ▸ h.continuous_infected
  have hI := h.incidence_integrable.sub (hyc.intervalIntegrable.const_mul γ)
  rw [← restrict_Ioo_eq_restrict_Icc]
  filter_upwards [ae_restrict_of_ae h.incidence_integrable.ae_hasDerivAt_integral,
    ae_restrict_of_ae hI.ae_hasDerivAt_integral, ae_restrict_mem measurableSet_Ioo]
    with t hx hy ht
  have ht' : t ∈ uIcc 0 T := uIcc_of_le hT ▸ Ioo_subset_Icc_self ht
  constructor
  · refine ((hx ht' 0 left_mem_uIcc).const_sub x₀).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    exact h.susceptible_eq s (Ioo_subset_Icc_self hs)
  · refine ((hy ht' 0 left_mem_uIcc).const_add y₀).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    exact h.infected_eq s (Ioo_subset_Icc_self hs)

private theorem exp_weight_derivative (C t : ℝ) :
    HasDerivAt (fun s => exp (C * s)) (C * exp (C * t)) t := by
  simpa only [mul_one, mul_comm] using ((hasDerivAt_id' t).const_mul C).exp

private theorem nonpos_of_deriv_le_mul {f : ℝ → ℝ} {T C : ℝ}
    (hT : 0 ≤ T) (hf : AbsolutelyContinuousOnInterval f 0 T) (h₀ : f 0 = 0)
    (hd : ∀ᵐ t ∂volume.restrict (Icc 0 T), deriv f t ≤ C * f t) :
    ∀ t ∈ Icc 0 T, f t ≤ 0 := by
  let g := fun t => exp (-C * t) * f t
  have hE : ContDiff ℝ 1 (fun t : ℝ => exp (-C * t)) := by fun_prop
  have hg : AbsolutelyContinuousOnInterval g 0 T :=
    hE.contDiffOn.absolutelyContinuousOnInterval.mul hf
  have hgd : ∀ᵐ t ∂volume.restrict (Icc 0 T), deriv g t ≤ 0 := by
    filter_upwards [hd, ae_restrict_of_ae hf.ae_differentiableAt,
      ae_restrict_mem measurableSet_Icc] with t hbound hdiff ht
    have hdg := ((exp_weight_derivative (-C) t).mul
      (hdiff (uIcc_of_le hT ▸ ht)).hasDerivAt).deriv
    change deriv g t = _ at hdg
    rw [hdg, show -C * exp (-C * t) * f t + exp (-C * t) * deriv f t =
      exp (-C * t) * (deriv f t - C * f t) by ring]
    exact mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (sub_nonpos.mpr hbound)
  intro t ht
  have heq := (hg.mono (subinterval le_rfl ht.1 ht.2)).integral_deriv_eq_sub
  have hneg := intervalIntegral.integral_nonneg_of_ae_restrict (f := fun s => -deriv g s) ht.1
    (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc le_rfl ht.2)
      (hgd.mono fun s hs => neg_nonneg.mpr hs))
  rw [intervalIntegral.integral_neg, heq] at hneg
  have hzero : g 0 = 0 := by simp [g, h₀]
  rw [hzero, sub_zero, neg_nonneg] at hneg
  exact nonpos_of_mul_nonpos_right hneg (exp_pos _)

private theorem uncontrolled_integral_constant {γ σ₀ : ℝ} {u v r : ℝ → ℝ}
    (h : IsSolution (γ * σ₀) γ 1 u v r) (hγ : 0 < γ) {t : ℝ} (ht : 0 ≤ t) :
    firstIntegral σ₀ (u t) (v t) = firstIntegral σ₀ (u 0) (v 0) := by
  have hprod := h.susceptible_mul_exp_eq hγ.ne' ht
  have hrate : γ * σ₀ / γ = σ₀ := by field_simp
  rw [hrate, div_one, div_one] at hprod
  have he : ∀ a b c : ℝ, exp (-(σ₀ * (a + b))) =
      exp (σ₀ * c) * exp (-(σ₀ * (a + b + c))) := by
    intro a b c
    rw [← exp_add]
    congr 1
    ring
  unfold firstIntegral
  rw [he (u t) (v t) (r t), he (u 0) (v 0) (r 0), ← mul_assoc, ← mul_assoc,
    hprod, h.total_eq ht]

/-- Full transmission gives the smallest susceptible trajectory at each time. -/
private theorem uncontrolled_le {γ σ₀ T x₀ y₀ : ℝ} {σ x y u v r : ℝ → ℝ}
    (hs : IsControlledSolution γ T x₀ y₀ σ x y) (hσ : AdmissibleControl σ₀ T σ)
    (hu : IsSolution (γ * σ₀) γ 1 u v r) (hγ : 0 < γ) (hσ₀ : 0 < σ₀) (hT : 0 ≤ T)
    (hu₀ : u 0 = x₀) (hv₀ : v 0 = y₀) :
    ∀ t ∈ Icc 0 T, u t ≤ x t := by
  obtain ⟨hx₀, hy₀⟩ := initial_values hs hT
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have hv₀pos : 0 < v 0 := (hv₀.trans hy₀.symm) ▸ (hs.feasible 0 h0).2.1
  have hlib := controlled_to_library hs hT (EventuallyEq.rfl : σ =ᵐ[volume.restrict (Icc 0 T)] σ)
  have hμ := hlib.firstIntegral_monotoneOn (admissible_to_library hσ) hT hγ.le
    (hs.feasible 0 h0).1.le (hs.feasible 0 h0).2.1
  let d := fun t => u t - x t
  let p := fun t => max (d t) 0
  have huc : AbsolutelyContinuousOnInterval u 0 T := by
    have hdu : ∀ t ∈ uIcc 0 T, HasDerivAt u (-(γ * σ₀ * u t * v t)) t := by
      intro t ht
      have ht' := (show t ∈ Icc 0 T from uIcc_of_le hT ▸ ht).1
      simpa only [div_one] using hu.hasDerivAt_susceptible t ht'
    have hcu : ContinuousOn u (uIcc 0 T) :=
      fun t ht => (hdu t ht).continuousAt.continuousWithinAt
    have hcv : ContinuousOn v (uIcc 0 T) := fun t ht =>
      (hu.hasDerivAt_infected t
        (show t ∈ Icc 0 T from uIcc_of_le hT ▸ ht).1).continuousAt.continuousWithinAt
    have hi : IntervalIntegrable (fun t => -(γ * σ₀ * u t * v t)) volume 0 T :=
      ((continuousOn_const.mul hcu).mul hcv).neg.intervalIntegrable
    refine absolutelyContinuous_of_integral (c := u 0) hi fun t ht => ?_
    have ht' : t ∈ Icc 0 T := uIcc_of_le hT ▸ ht
    have hsub := subinterval le_rfl ht'.1 ht'.2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs => hdu s (hsub hs)) (hi.mono_set hsub)]
    ring
  have hLip : LipschitzWith 1 (fun z : ℝ => max z 0) := lipschitzWith_posPart
  have hp : AbsolutelyContinuousOnInterval p 0 T :=
    hLip.comp_absolutelyContinuousOnInterval (huc.sub (controlled_ac hs hT).1)
  have hp₀ : p 0 = 0 := by simp [p, d, hu₀, hx₀]
  have hpd : ∀ᵐ t ∂volume.restrict (Icc 0 T), deriv p t ≤ (γ * σ₀) * p t := by
    filter_upwards [controlled_derivatives hs hT, ae_restrict_mem measurableSet_Icc]
      with t hd ht
    by_cases hpos : 0 < d t
    · have hud := hu.hasDerivAt_susceptible t ht.1
      have hdd := hud.sub hd.1
      have hp_eq : p =ᶠ[𝓝 t] d := by
        have hdpos := hdd.continuousAt.eventually (lt_mem_nhds hpos)
        filter_upwards [hdpos] with s hs'
        exact max_eq_left hs'.le
      rw [(hdd.congr_of_eventuallyEq hp_eq).deriv]
      have hxlt : x t < u t := sub_pos.mp hpos
      obtain ⟨hxt, hyt, hpop⟩ := hs.feasible t ht
      have hvt := (hu.infected_pos_iff ht.1).2 hv₀pos
      have hμt : firstIntegral σ₀ (x 0) (y 0) ≤ firstIntegral σ₀ (x t) (y t) := hμ h0 ht ht.1
      rw [hx₀, hy₀, ← hu₀, ← hv₀, ← uncontrolled_integral_constant hu hγ ht.1] at hμt
      have hsum : x t + y t ≤ u t + v t := by
        by_contra! hlt
        have he := exp_lt_exp.mpr (neg_lt_neg (mul_lt_mul_of_pos_left hlt hσ₀))
        exact (not_lt_of_ge hμt)
          (mul_lt_mul_of_le_of_lt_of_nonneg_of_pos hxlt.le he (exp_pos _).le
            (hxt.trans hxlt))
      have hprod : x t * y t - u t * v t ≤ d t := by
        calc
          x t * y t - u t * v t = x t * (y t - v t) + (x t - u t) * v t := by ring
          _ ≤ x t * d t + 0 := add_le_add
            (mul_le_mul_of_nonneg_left (by dsimp [d]; linarith) hxt.le)
            (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hxlt.le) hvt.le)
          _ ≤ d t := by rw [add_zero]; exact mul_le_of_le_one_left hpos.le (by linarith)
      have hinc := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hσ.2.1 t ht).2 hγ.le) hxt.le)
        hyt.le
      simp only [div_one, p, max_eq_left hpos.le]
      nlinarith only [hinc, mul_le_mul_of_nonneg_left hprod (mul_nonneg hγ.le hσ₀.le)]
    · have hpzero : p t = 0 := max_eq_right (le_of_not_gt hpos)
      have hmin : IsLocalMin p t := Eventually.of_forall (fun s => hpzero ▸ le_max_right (d s) 0)
      simp [hmin.deriv_eq_zero, hpzero]
  intro t ht
  exact sub_nonpos.mp ((le_max_left (d t) 0).trans (nonpos_of_deriv_le_mul hT hp hp₀ hpd t ht))

/-- The difference in the two totals outside the removed compartment at time `t`, scaled
by `exp (γ * t)`, is the integral of the susceptible difference with weight `γ * exp (γ * s)`.
This weight is strictly positive exactly when `γ > 0` and vanishes for `γ = 0`. -/
private theorem total_difference {γ T x₀ y₀ : ℝ} {σ ρ x y X Y : ℝ → ℝ}
    (h : IsControlledSolution γ T x₀ y₀ σ x y)
    (h' : IsControlledSolution γ T x₀ y₀ ρ X Y) (hT : 0 ≤ T) (t : ℝ) (ht : t ∈ Icc 0 T) :
    exp (γ * t) * ((X t + Y t) - (x t + y t)) =
      ∫ s in 0..t, γ * exp (γ * s) * (X s - x s) := by
  let w := fun s => (X s + Y s) - (x s + y s)
  let g := fun s => exp (γ * s) * w s
  obtain ⟨hx, hy⟩ := controlled_ac h hT
  obtain ⟨hX, hY⟩ := controlled_ac h' hT
  have hE : ContDiff ℝ 1 (fun s : ℝ => exp (γ * s)) := by fun_prop
  have hg : AbsolutelyContinuousOnInterval g 0 T :=
    hE.contDiffOn.absolutelyContinuousOnInterval.mul ((hX.add hY).sub (hx.add hy))
  have hg₀ : g 0 = 0 := by
    obtain ⟨hx₀, hy₀⟩ := initial_values h hT
    obtain ⟨hX₀, hY₀⟩ := initial_values h' hT
    simp [g, w, hx₀, hy₀, hX₀, hY₀]
  have hg' : ∀ᵐ s ∂volume.restrict (Icc 0 T), deriv g s =
      γ * exp (γ * s) * (X s - x s) := by
    filter_upwards [controlled_derivatives h hT, controlled_derivatives h' hT] with s hs hs'
    have hw := (hs'.1.add hs'.2).sub (hs.1.add hs.2)
    have hgd := ((exp_weight_derivative γ s).mul hw).deriv
    change deriv g s = _ at hgd
    rw [hgd]
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  have heq := (hg.mono (subinterval le_rfl ht.1 ht.2)).integral_deriv_eq_sub
  rw [hg₀, sub_zero, integral_congr_on (by
    rw [uIcc_of_le ht.1]
    exact Icc_subset_Icc le_rfl ht.2) hg'] at heq
  exact heq.symm

private theorem controls_ae_of_eqOn {γ T x₀ y₀ : ℝ} {σ ρ x y X Y : ℝ → ℝ}
    (h : IsControlledSolution γ T x₀ y₀ σ x y)
    (h' : IsControlledSolution γ T x₀ y₀ ρ X Y) (hγ : 0 < γ) (hT : 0 ≤ T)
    (hx : EqOn X x (Icc 0 T)) (hy : EqOn Y y (Icc 0 T)) :
    ρ =ᵐ[volume.restrict (Icc 0 T)] σ := by
  have hd := controlled_derivatives h hT
  have hd' := controlled_derivatives h' hT
  rw [← restrict_Ioo_eq_restrict_Icc] at hd hd' ⊢
  filter_upwards [hd, hd', ae_restrict_mem measurableSet_Ioo] with t ht ht' hmem
  have hloc : X =ᶠ[𝓝 t] x := by
    filter_upwards [Ioo_mem_nhds hmem.1 hmem.2] with s hs
    exact hx (Ioo_subset_Icc_self hs)
  have heq := ht'.1.unique (ht.1.congr_of_eventuallyEq hloc)
  have htI := Ioo_subset_Icc_self hmem
  rw [hx htI, hy htI, neg_inj] at heq
  obtain ⟨hxt, hyt, -⟩ := h.feasible t htI
  exact mul_left_cancel₀ hγ.ne' (mul_right_cancel₀ hxt.ne' (mul_right_cancel₀ hyt.ne' heq))

private theorem susceptible_antitone {γ σ₀ T x₀ y₀ : ℝ} {σ x y : ℝ → ℝ}
    (hs : IsControlledSolution γ T x₀ y₀ σ x y)
    (hσ : AdmissibleControl σ₀ T σ) (hγ : 0 ≤ γ) :
    AntitoneOn x (Icc 0 T) := by
  intro a ha b hb hab
  rw [hs.susceptible_eq a ha, hs.susceptible_eq b hb]
  have hdiff := intervalIntegral.integral_interval_sub_left
    (hs.incidence_integrable.mono_set (subinterval le_rfl hb.1 hb.2))
    (hs.incidence_integrable.mono_set (subinterval le_rfl ha.1 ha.2))
  have hpos := intervalIntegral.integral_nonneg (μ := volume) hab
    (f := fun t => γ * σ t * x t * y t) fun t ht => by
      have ht' : t ∈ Icc 0 T := ⟨ha.1.trans ht.1, ht.2.trans hb.2⟩
      exact mul_nonneg (mul_nonneg (mul_nonneg hγ (hσ.2.1 t ht').1)
        (hs.feasible t ht').1.le) (hs.feasible t ht').2.1.le
  linarith

private theorem compare_same_terminal_susceptible {γ σ₀ T x₀ y₀ : ℝ}
    {σ ρ x y X Y : ℝ → ℝ} (h : IsControlledSolution γ T x₀ y₀ σ x y)
    (h' : IsControlledSolution γ T x₀ y₀ ρ X Y) (hγ : 0 < γ) (hσ₀ : 0 < σ₀)
    (hT : 0 < T) (hdom : ∀ t ∈ Icc 0 T, x t ≤ X t) (hXT : X T = x T) :
    finalSusceptibles γ σ₀ (X T) (Y T) ≤ finalSusceptibles γ σ₀ (x T) (y T) ∧
      (finalSusceptibles γ σ₀ (X T) (Y T) = finalSusceptibles γ σ₀ (x T) (y T) →
        ρ =ᵐ[volume.restrict (Icc 0 T)] σ) := by
  have hmem : T ∈ Icc 0 T := ⟨hT.le, le_rfl⟩
  obtain ⟨hx, hy, hxy⟩ := h.feasible T hmem
  obtain ⟨hX, hY, hXY⟩ := h'.feasible T hmem
  have htot := total_difference h h' hT.le T hmem
  let f := fun s => γ * exp (γ * s) * (X s - x s)
  have hf : ContinuousOn f (Icc 0 T) :=
    (show ContinuousOn (fun s => γ * exp (γ * s)) (Icc 0 T) by fun_prop).mul
      (h'.continuous_susceptible.sub h.continuous_susceptible)
  have hfnonneg : ∀ s ∈ Icc 0 T, 0 ≤ f s := fun s hs =>
    mul_nonneg (mul_pos hγ (exp_pos _)).le (sub_nonneg.mpr (hdom s hs))
  have hyle : y T ≤ Y T := by
    rw [← sub_nonneg]
    have hnonneg := intervalIntegral.integral_nonneg (μ := volume) hT.le hfnonneg
    change 0 ≤ ∫ s in 0..T, γ * exp (γ * s) * (X s - x s) at hnonneg
    rw [← htot, hXT] at hnonneg
    have := nonneg_of_mul_nonneg_right hnonneg (exp_pos _)
    linarith
  rw [finalSusceptibles_eq hγ hσ₀ hX hY hXY, finalSusceptibles_eq hγ hσ₀ hx hy hxy]
  constructor
  · apply (finalSusceptible_le_finalSusceptible_iff hσ₀ hX hY hx hy).2
    rw [hXT]
    exact mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (by linarith) hσ₀.le))) hx.le
  · intro heq
    have hYeq : Y T = y T := by
      by_contra! hne
      have hlt : y T < Y T := lt_of_le_of_ne hyle (Ne.symm hne)
      have hfinal := (finalSusceptible_lt_finalSusceptible_iff hσ₀ hX hY hx hy).2 (by
        rw [firstIntegral, firstIntegral, hXT]
        exact mul_lt_mul_of_pos_left
          (exp_lt_exp.mpr (neg_lt_neg (mul_lt_mul_of_pos_left (by linarith) hσ₀))) hx)
      exact hfinal.ne heq
    have hxEq : EqOn X x (Icc 0 T) := by
      intro s hs
      by_contra! hne
      have hstrict : 0 < f s := mul_pos (mul_pos hγ (exp_pos _))
        (sub_pos.mpr (lt_of_le_of_ne (hdom s hs) (Ne.symm hne)))
      have hpos := intervalIntegral.integral_pos hT hf
        (fun s hs => hfnonneg s (Ioc_subset_Icc_self hs)) ⟨s, hs, hstrict⟩
      change 0 < ∫ s in 0..T, γ * exp (γ * s) * (X s - x s) at hpos
      rw [← htot, hXT, hYeq, sub_self, mul_zero] at hpos
      exact (lt_irrefl 0) hpos
    refine controls_ae_of_eqOn h h' hγ hT.le hxEq fun s hs => ?_
    have hzero : (∫ u in 0..s, γ * exp (γ * u) * (X u - x u)) = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => 0) (fun u hu => by
        rw [uIcc_of_le hs.1] at hu
        simp [hxEq (show u ∈ Icc 0 T from ⟨hu.1, hu.2.trans hs.2⟩)]),
        intervalIntegral.integral_zero]
    have hz := total_difference h h' hT.le s hs
    rw [hzero, hxEq hs] at hz
    have hsum := (mul_eq_zero.mp hz).resolve_left (exp_pos _).ne'
    linarith

private theorem switch_value_eq_of_ae {γ σ₀ T x₀ y₀ τ : ℝ} {σ x y X Y u v r : ℝ → ℝ}
    (hs : IsControlledSolution γ T x₀ y₀ (singleSwitch σ₀ T τ) x y)
    (h' : IsControlledSolution γ T x₀ y₀ σ X Y) (hσ : AdmissibleControl σ₀ T σ)
    (hu : IsSolution (γ * σ₀) γ 1 u v r) (hγ : 0 < γ) (hσ₀ : 0 < σ₀) (hT : 0 ≤ T)
    (hu₀ : u 0 = x₀) (hv₀ : v 0 = y₀) (hpre : ∀ t ∈ Icc 0 τ, x t = u t ∧ y t = v t)
    (heq : σ =ᵐ[volume.restrict (Icc 0 T)] singleSwitch σ₀ T τ) :
    finalSusceptibles γ σ₀ (X T) (Y T) = finalSusceptibles γ σ₀ (x T) (y T) := by
  let ρ := singleSwitch σ₀ T τ
  have hadm := admissible_to_library (singleSwitch_admissible hσ₀.le T τ)
  have hlib := controlled_to_library hs hT (EventuallyEq.rfl : ρ =ᵐ[volume.restrict (Icc 0 T)] ρ)
  have hlib' := controlled_to_library h' hT heq
  obtain ⟨hx₀, hy₀⟩ := initial_values hs hT
  obtain ⟨hX₀, hY₀⟩ := initial_values h' hT
  have hmin := uncontrolled_le h' hσ hu hγ hσ₀ hT hu₀ hv₀
  have hnonneg : ∀ t, 0 ≤ ρ t := fun t => by
    dsimp only [ρ, singleSwitch]
    split_ifs <;> positivity
  let a := fun t => γ * ρ t * x t - γ
  let A := fun t => γ * ρ t * X t - γ
  have ha : IntervalIntegrable a volume 0 T :=
    (((hadm.intervalIntegrable hT).const_mul γ).mul_continuousOn
      (uIcc_of_le hT ▸ hs.continuous_susceptible)).sub intervalIntegrable_const
  have hA : IntervalIntegrable A volume 0 T :=
    (((hadm.intervalIntegrable hT).const_mul γ).mul_continuousOn
      (uIcc_of_le hT ▸ h'.continuous_susceptible)).sub intervalIntegrable_const
  have hactive : ∀ t ∈ Icc 0 T, τ ≤ t → ρ t = 0 := fun t ht htτ => by
    simp [ρ, singleSwitch, not_lt.mpr htτ, not_lt.mpr ht.2]
  have hapre : ∀ t ∈ Icc 0 T, t < τ → x t ≤ X t := fun t ht htτ =>
    (hpre t ⟨ht.1, htτ.le⟩).1.trans_le (hmin t ht)
  have hale : ∀ t ∈ Icc 0 T, a t ≤ A t := by
    intro t ht
    rcases lt_or_ge t τ with htτ | htτ
    · exact sub_le_sub_right (mul_le_mul_of_nonneg_left (hapre t ht htτ)
        (mul_nonneg hγ.le (hnonneg t))) γ
    · simp [a, A, hactive t ht htτ]
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have hy₀pos : 0 < y₀ := hy₀ ▸ (hs.feasible 0 h0).2.1
  have hx₀pos : 0 < x₀ := hx₀ ▸ (hs.feasible 0 h0).1
  have hY : ∀ t ∈ Icc 0 T, y t ≤ Y t := by
    intro t ht
    have hsub := subinterval le_rfl ht.1 ht.2
    rw [hlib.infected_eq_mul_exp hadm hT ht, hlib'.infected_eq_mul_exp hadm hT ht, hy₀, hY₀]
    apply mul_le_mul_of_nonneg_left _ hy₀pos.le
    exact exp_le_exp.mpr (intervalIntegral.integral_mono_on ht.1 (ha.mono_set hsub)
      (hA.mono_set hsub) (fun s hs' => hale s ⟨hs'.1, hs'.2.trans ht.2⟩))
  have hρ := (hadm.intervalIntegrable hT).const_mul γ
  have hxle : ∀ t ∈ Icc 0 T, X t ≤ x t := by
    intro t ht
    have hsub := subinterval le_rfl ht.1 ht.2
    have hiy := hρ.mul_continuousOn (uIcc_of_le hT ▸ hs.continuous_infected)
    have hiY := hρ.mul_continuousOn (uIcc_of_le hT ▸ h'.continuous_infected)
    rw [hlib'.susceptible_eq_mul_exp hadm hT ht, hlib.susceptible_eq_mul_exp hadm hT ht, hX₀, hx₀]
    apply mul_le_mul_of_nonneg_left _ hx₀pos.le
    refine exp_le_exp.mpr (neg_le_neg (intervalIntegral.integral_mono_on ht.1
      (hiy.mono_set hsub) (hiY.mono_set hsub) fun s hs' => ?_))
    exact mul_le_mul_of_nonneg_left (hY s ⟨hs'.1, hs'.2.trans ht.2⟩)
      (mul_nonneg hγ.le (hnonneg s))
  have haeq : EqOn A a (Icc 0 T) := by
    intro t ht
    rcases lt_or_ge t τ with htτ | htτ
    · have hxt := le_antisymm (hxle t ht) (hapre t ht htτ)
      simp [a, A, hxt]
    · simp [a, A, hactive t ht htτ]
  have hyEq : EqOn Y y (Icc 0 T) := by
    intro t ht
    have hi := intervalIntegral.integral_congr (μ := volume) (a := 0) (b := t) (haeq.mono (by
      rw [uIcc_of_le ht.1]
      exact Icc_subset_Icc le_rfl ht.2))
    rw [hlib'.infected_eq_mul_exp hadm hT ht, hlib.infected_eq_mul_exp hadm hT ht, hY₀, hy₀, hi]
  have hmem : T ∈ Icc 0 T := ⟨hT, le_rfl⟩
  have htotal := hlib'.add_eq hadm hT hmem
  rw [hX₀, hY₀, hyEq hmem, intervalIntegral.integral_congr
    (hyEq.mono (by rw [uIcc_of_le hT]))] at htotal
  have hxt : X T = x T := by linarith [hlib.add_eq hadm hT hmem, hx₀, hy₀]
  rw [hxt, hyEq hmem]

private theorem switch_library_ae {σ₀ T τ : ℝ} :
    singleSwitch σ₀ T τ =ᵐ[volume.restrict (Icc 0 T)] singleSwitchControl σ₀ τ :=
  (ae_restrict_mem measurableSet_Icc).mono fun _ ht => switch_eqOn ht

/-- Let $\gamma > 0$ (recovery rate), $\sigma_0 > 0$ (basic reproduction number) and $T > 0$, and
start the normalized SIR model from susceptible and infected fractions $x_0 > 0$, $y_0 > 0$ with
$x_0 + y_0 \le 1$; $x_u$ is the susceptible fraction of the uncontrolled solution (reproduction
number $\sigma_0$) from that state. There is a $\tau \in [0, T)$ such that the single-switch control
$\sigma^*$ ($\sigma_0$ for $t < \tau$, $0$ for $\tau \le t \le T$, $\sigma_0$ for $t > T$) is
admissible and has a controlled solution, and for every admissible control $\sigma$ (measurable,
$0 \le \sigma(t) \le \sigma_0$ on $[0, T]$, $\sigma(t) = \sigma_0$ for $t > T$) with a controlled
solution (integral form, no running cost), the final susceptible fraction of the uncontrolled
continuation from the state at time $T$ is at most that of $\sigma^*$, with equality if and only if
$\sigma = \sigma^*$ almost everywhere on $[0, T]$. If $x_0 \le 1 / (\sigma_0 (1 - e^{-\gamma T}))$,
then $\tau = 0$; otherwise $\tau \in (0, T)$ is the unique $s \in (0, T)$ with
$x_u(s) = 1 / (\sigma_0 (1 - e^{-\gamma (T - s)}))$.

Source: D. I. Ketcheson, "Optimal control of an SIR epidemic through finite-time
non-pharmaceutical intervention", Journal of Mathematical Biology 83 (2021), 7,
Sections 2–3, Theorems 1–3, https://doi.org/10.1007/s00285-021-01628-9. -/
public theorem exists_unique_singleSwitch_optimal
    (γ σ₀ T x₀ y₀ : ℝ) (hγ : 0 < γ) (hσ₀ : 0 < σ₀) (hT : 0 < T)
    (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) (hpopulation : x₀ + y₀ ≤ 1)
    (xu yu ru : ℝ → ℝ)
    (huncontrolled : MathlibExt.Biology.Epidemiology.SIR.IsSolution (γ * σ₀) γ 1 xu yu ru)
    (hxu : xu 0 = x₀) (hyu : yu 0 = y₀) (hru : ru 0 = 1 - x₀ - y₀) :
    ∃ τ ∈ Ico 0 T,
      AdmissibleControl σ₀ T (singleSwitch σ₀ T τ) ∧
      (∃ x y : ℝ → ℝ, IsControlledSolution γ T x₀ y₀ (singleSwitch σ₀ T τ) x y ∧
        ∀ (σ x' y' : ℝ → ℝ), AdmissibleControl σ₀ T σ →
          IsControlledSolution γ T x₀ y₀ σ x' y' →
          finalSusceptibles γ σ₀ (x' T) (y' T) ≤ finalSusceptibles γ σ₀ (x T) (y T) ∧
          (finalSusceptibles γ σ₀ (x' T) (y' T) = finalSusceptibles γ σ₀ (x T) (y T) ↔
            σ =ᵐ[volume.restrict (Icc 0 T)] singleSwitch σ₀ T τ)) ∧
      (x₀ ≤ 1 / (σ₀ * (1 - Real.exp (-γ * T))) → τ = 0) ∧
      (1 / (σ₀ * (1 - Real.exp (-γ * T))) < x₀ →
        τ ∈ Ioo 0 T ∧ xu τ = 1 / (σ₀ * (1 - Real.exp (-γ * (T - τ)))) ∧
        ∀ s ∈ Ioo 0 T, xu s = 1 / (σ₀ * (1 - Real.exp (-γ * (T - s)))) → s = τ)
    := by
  have hx0u : 0 < xu 0 := hxu ▸ hx₀
  have hy0u : 0 < yu 0 := hyu ▸ hy₀
  obtain ⟨τ, hτ, hunique⟩ :=
    existsUnique_isSwitchingTime (T := T) huncontrolled hγ hσ₀ hT hx0u hy0u
  have hτI : τ ∈ Ico 0 T := by
    rcases hτ with ⟨-, rfl⟩ | ⟨-, hmem, -⟩
    · exact ⟨le_rfl, hT⟩
    · exact ⟨hmem.1.le, hmem.2⟩
  have hA := singleSwitch_admissible hσ₀.le T τ
  obtain ⟨x, y, hs, hbefore, hafter⟩ :=
    exists_switch_solution huncontrolled hγ.le hσ₀.le hx₀ hy₀ hpopulation hxu hyu hru
      (Ico_subset_Icc_self hτI)
  refine ⟨τ, hτI, hA, ⟨x, y, hs, ?_⟩, ?_, ?_⟩
  · intro σ X Y hσ h'
    have hmem : T ∈ Icc 0 T := ⟨hT.le, le_rfl⟩
    have hmin := uncontrolled_le h' hσ huncontrolled hγ hσ₀ hT.le hxu hyu
    have hanti := susceptible_antitone h' hσ hγ.le
    have hXT : X T ∈ Icc (xu T) (xu 0) :=
      ⟨hmin T hmem, (hanti ⟨le_rfl, hT.le⟩ hmem hT.le).trans
        ((initial_values h' hT.le).1.trans hxu.symm).le⟩
    have huc : ContinuousOn xu (Icc 0 T) := fun t ht =>
      (huncontrolled.hasDerivAt_susceptible t ht.1).continuousAt.continuousWithinAt
    obtain ⟨s, hsI, hsX⟩ := intermediate_value_Icc' hT.le huc hXT
    have hcompare : ∀ {ρ z w}, IsControlledSolution γ T x₀ y₀ ρ z w →
        (∀ t ∈ Icc 0 s, z t = xu t ∧ w t = yu t) →
        (∀ t ∈ Icc s T, z t = xu s ∧ w t = yu s * exp (-(γ * (t - s)))) →
        finalSusceptibles γ σ₀ (X T) (Y T) ≤ finalSusceptibles γ σ₀ (z T) (w T) ∧
          (finalSusceptibles γ σ₀ (X T) (Y T) = finalSusceptibles γ σ₀ (z T) (w T) →
            σ =ᵐ[volume.restrict (Icc 0 T)] ρ) := by
      intro ρ z w hz hzpre hzpost
      apply compare_same_terminal_susceptible hz h' hγ hσ₀ hT
      · intro t ht
        rcases le_total t s with hts | hst
        · rw [(hzpre t ⟨ht.1, hts⟩).1]
          exact hmin t ht
        · rw [(hzpost t ⟨hst, ht.2⟩).1, hsX]
          exact hanti ht hmem ht.2
      · exact hsX.symm.trans (hzpost T ⟨hsI.2, le_rfl⟩).1.symm
    have heqback := switch_value_eq_of_ae hs h' hσ huncontrolled hγ hσ₀ hT.le hxu hyu hbefore
    by_cases hst : s = τ
    · subst s
      obtain ⟨hle, heq⟩ := hcompare hs hbefore hafter
      exact ⟨hle, ⟨heq, heqback⟩⟩
    · obtain ⟨z, w, hz, hzpre, hzpost⟩ :=
        exists_switch_solution huncontrolled hγ.le hσ₀.le hx₀ hy₀ hpopulation hxu hyu hru hsI
      have hle := (hcompare hz hzpre hzpost).1
      have hlib := controlled_to_library hs hT.le switch_library_ae
      have hlibz := controlled_to_library hz hT.le switch_library_ae
      have hbest := finalSusceptible_singleSwitch_lt huncontrolled hγ hσ₀ hT hx0u hy0u hτ hlib
        ((initial_values hs hT.le).1.trans hxu.symm)
        ((initial_values hs hT.le).2.trans hyu.symm) (hbefore τ ⟨hτI.1, le_rfl⟩).2 hlibz
        ((initial_values hz hT.le).1.trans hxu.symm)
        ((initial_values hz hT.le).2.trans hyu.symm) (hzpre s ⟨hsI.1, le_rfl⟩).2 hsI hst
      obtain ⟨hxT, hyT, hxyT⟩ := hs.feasible T hmem
      obtain ⟨hzT, hwT, hzwT⟩ := hz.feasible T hmem
      rw [← finalSusceptibles_eq hγ hσ₀ hxT hyT hxyT,
        ← finalSusceptibles_eq hγ hσ₀ hzT hwT hzwT] at hbest
      have hlt := hle.trans_lt hbest
      exact ⟨hlt.le, ⟨fun heq => (hlt.ne heq).elim, heqback⟩⟩
  · intro h0
    apply (hunique 0 (Or.inl ⟨?_, rfl⟩)).symm
    simpa only [switchingThreshold, sub_zero, neg_mul, hxu] using h0
  · intro hhigh
    have hgt : switchingThreshold σ₀ γ T 0 < xu 0 := by
      simpa only [switchingThreshold, sub_zero, neg_mul, hxu] using hhigh
    rcases hτ with ⟨hle, -⟩ | ⟨-, hmem, hroot⟩
    · exact (not_lt_of_ge hle hgt).elim
    · refine ⟨hmem, ?_, fun s hs hroot' => hunique s (Or.inr ⟨hgt, hs, ?_⟩)⟩
      · simpa only [switchingThreshold, neg_mul] using hroot
      · simpa only [switchingThreshold, neg_mul] using hroot'

end WantedExt.Biology.SingleSwitchOptimalInterventionWanted
