/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.TimeSinceImmunizationSIR
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Ring

/-!
# An unbounded recovery window

The recovery density lives on the whole half-line. With no vaccines and no reinfection,
`IsInfiniteRecoverySolution.sir` gives the classical equations without a hypothesis about
an endpoint value at a finite recovery age. The initial recovered cohort remains in the
population even if it has unbounded support.
-/

@[expose] public noncomputable section

namespace Domains.Biology.Epidemiology.TimeSinceImmunizationSIR

open Set MeasureTheory Filter Topology

/-- **No finite expiry after recovery.** With no vaccination, the residual susceptibility
`ρR` is integrated against the recovered density over the entire positive ray. There is no
return at a finite age. Time derivatives are taken within `[0,Tend]` and the transport
identity holds along characteristics for every nonnegative recovery age.

Source: R. M. Colombo and M. Garavello, *Infectious Diseases Spreading Fought by Multiple
Vaccines Having a Prescribed Time Effect*, Acta Biotheoretica 71 (2023), article 1,
arXiv:2112.14626, §2 (not read; unverified). -/
structure IsInfiniteRecoverySolution (ρS θ μ : ℝ) (ρR : ℝ → ℝ) (Tend : ℝ)
    (X : Trajectory 0) : Prop where
  /-- The recovered density weighted by residual susceptibility has finite integral. -/
  integrable : ∀ t ∈ Icc 0 Tend, IntegrableOn (fun τ => ρR τ * X.R t τ) (Ioi 0)
  /-- Susceptibles leave only by infection. -/
  susceptible : ∀ t ∈ Icc 0 Tend, HasDerivWithinAt X.S (-(ρS * X.I t * X.S t)) (Icc 0 Tend) t
  /-- Incidence includes reinfections over the whole recovery window. -/
  infected : ∀ t ∈ Icc 0 Tend, HasDerivWithinAt X.I
    ((ρS * X.S t + ∫ τ in Ioi 0, ρR τ * X.R t τ) * X.I t - θ * X.I t - μ * X.I t)
    (Icc 0 Tend) t
  /-- Recovery is the only inflow, with losses due to reinfection. -/
  recovered : McKendrickVonFoerster.IsSolution Tend (fun t τ => -(ρR τ * X.R t τ * X.I t))
    (X.R 0) (fun t => θ * X.I t) X.R

namespace IsInfiniteRecoverySolution

variable {ρS θ μ Tend : ℝ} {X : Trajectory 0}

/-- **Classical reduction.** For an infinite recovery window, zero residual susceptibility
and no vaccination, the susceptible and infected populations solve the classical SIR equations
with removal rate `θ + μ`, including the one-sided equations at the endpoints.

Source: R. M. Colombo and M. Garavello, *Infectious Diseases Spreading Fought by Multiple
Vaccines Having a Prescribed Time Effect*, Acta Biotheoretica 71 (2023), article 1,
arXiv:2112.14626, §2 (not read; unverified). -/
theorem sir (h : IsInfiniteRecoverySolution ρS θ μ 0 Tend X) {t : ℝ} (ht : t ∈ Icc 0 Tend) :
    HasDerivWithinAt X.S (-(ρS * X.I t * X.S t)) (Icc 0 Tend) t ∧
    HasDerivWithinAt X.I (ρS * X.I t * X.S t - (θ + μ) * X.I t) (Icc 0 Tend) t := by
  refine ⟨h.susceptible t ht, (h.infected t ht).congr_deriv ?_⟩
  simp
  ring

/-- **Recovered mass without expiry or reinfection.** At any time `t` in the horizon when the
recovered density is integrable over the positive ray, its integral equals the initial mass
plus recoveries from `0` to `t`. The initial density need not vanish at any finite age.
Derived here. -/
theorem recovered_mass (h : IsInfiniteRecoverySolution ρS θ μ 0 Tend X) {t : ℝ}
    (ht : t ∈ Icc 0 Tend) (hR : IntegrableOn (X.R t) (Ioi 0)) :
    (∫ τ in Ioi 0, X.R t τ) = (∫ τ in Ioi 0, X.R 0 τ) + ∫ s in 0..t, θ * X.I s := by
  have hnew : (∫ τ in 0..t, X.R t τ) = ∫ s in 0..t, θ * X.I s := by
    calc
      _ = ∫ τ in 0..t, θ * X.I (t - τ) := by
        refine intervalIntegral.integral_congr_Ioo_of_le ht.1 fun τ hτ => ?_
        simpa [McKendrickVonFoerster.charIntegral] using
          h.recovered.eq_inflow_add_charIntegral ht.2 hτ.1.le hτ.2
      _ = _ := by
        simpa only [sub_self, sub_zero] using intervalIntegral.integral_comp_sub_left
          (a := 0) (b := t) (fun s => θ * X.I s) t
  have hold : (∫ τ in Ioi t, X.R t τ) = ∫ τ in Ioi 0, X.R 0 τ := by
    have htr := (measurePreserving_add_left volume t).setIntegral_preimage_emb
      (measurableEmbedding_addLeft t) (X.R t) (Ioi t)
    rw [preimage_const_add_Ioi, sub_self] at htr
    rw [← htr]
    refine setIntegral_congr_fun measurableSet_Ioi fun τ hτ => ?_
    simpa [McKendrickVonFoerster.charIntegral] using
      h.recovered.eq_initial_add_charIntegral ht.1 ht.2 (le_add_of_nonneg_right hτ.out.le)
  rw [← intervalIntegral.integral_interval_add_Ioi hR (hR.mono_set (Ioi_subset_Ioi ht.1)),
    hnew, hold, add_comm]

/-- **Mass balance with permanent immunity.** With integrable recovered profiles, no vaccines,
no reinfection and no expiry, the derivative of the population including all recovery ages is
`-μ I(t)` at every interior time. Derived here. -/
theorem population (h : IsInfiniteRecoverySolution ρS θ μ 0 Tend X)
    (hR : ∀ t ∈ Icc 0 Tend, IntegrableOn (X.R t) (Ioi 0)) {t : ℝ} (ht : t ∈ Ioo 0 Tend) :
    HasDerivAt (fun s => X.S s + X.I s + ∫ τ in Ioi 0, X.R s τ) (-(μ * X.I t)) t := by
  have hn := Icc_mem_nhds ht.1 ht.2
  obtain ⟨hs, hi⟩ := h.sir (Ioo_subset_Icc_self ht)
  have hc : ContinuousOn (fun s => θ * X.I s) (Icc 0 Tend) :=
    continuousOn_const.mul fun s hst => (h.infected s hst).continuousWithinAt
  have hc' := hc.mono (Ioo_subset_Icc_self (a := (0 : ℝ)) (b := Tend))
  have hd := intervalIntegral.integral_hasDerivAt_right
    ((hc.mono (Icc_subset_Icc le_rfl ht.2.le)).intervalIntegrable_of_Icc ht.1.le)
    (hc'.stronglyMeasurableAtFilter isOpen_Ioo t ht) (hc.continuousAt hn)
  have hr : HasDerivAt (fun s => ∫ τ in Ioi 0, X.R s τ) (θ * X.I t) t := by
    refine (hd.const_add (∫ τ in Ioi 0, X.R 0 τ)).congr_of_eventuallyEq ?_
    filter_upwards [hn] with s hs using h.recovered_mass hs (hR s hs)
  exact (((hs.hasDerivAt hn).fun_add (hi.hasDerivAt hn)).fun_add hr).congr_deriv (by ring)

end IsInfiniteRecoverySolution

end Domains.Biology.Epidemiology.TimeSinceImmunizationSIR
