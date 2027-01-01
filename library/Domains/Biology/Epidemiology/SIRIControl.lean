/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Singular arcs for protection and vaccination in the SIRI model

`IsCandidate` describes normal extremals for the finite-horizon problem with reinfection.
`no_simultaneous_singular_arcs` excludes a common interval of singularity for the two controls.
-/

@[expose] public section

open Filter MeasureTheory Set

namespace Domains.Biology.Epidemiology.SIRIControl

/-- **Candidate protection and vaccination controls for SIRI.** On a positive horizon `T`,
`p` and `v` are measurable controls in `[pMin, 1]` and `[0, vMax]` almost everywhere, with
`0 < pMin ≤ 1` and `0 < vMax < 1`. The simplex fractions `s, i, r` have infection rates
`β, βr` for first infection and reinfection and recovery rate `γ`, all positive. Vaccination
moves mass from `s` to `r`. The cost state `x` accrues `cP (s+r)(1-p) + cI i + cV s v`.
With `i = 1-s-r`, the costate `lC, lS, lR` of `x, s, r` solves the negative state gradient
of the Hamiltonian with terminal value `(1,0,0)`. All state and costate components are
absolutely continuous, with the equations and Hamiltonian minimisation over the box imposed
almost everywhere. No sign restrictions on the weights are part of candidacy.

Source: U. Maitra, A. R. Hota, R. Gupta, A. O. Hero, *Optimal protection and vaccination
against epidemics with reinfection risk*, AIMS Mathematics 10 (2025), 10140–10162,
arXiv:2504.08191, §§2–4. -/
structure IsCandidate (T β βr γ cP cI cV pMin vMax : ℝ)
    (p v s i r x lC lS lR : ℝ → ℝ) : Prop where
  horizon : 0 < T
  rates : 0 < β ∧ 0 < βr ∧ 0 < γ
  limits : pMin ∈ Ioc 0 1 ∧ vMax ∈ Ioo 0 1
  measurable : AEMeasurable p (volume.restrict (Icc 0 T)) ∧
    AEMeasurable v (volume.restrict (Icc 0 T))
  box : ∀ᵐ t, t ∈ Icc 0 T → p t ∈ Icc pMin 1 ∧ v t ∈ Icc 0 vMax
  simplex : ∀ t ∈ Icc 0 T, 0 ≤ s t ∧ 0 ≤ i t ∧ 0 ≤ r t ∧ s t + i t + r t = 1
  stateAC : AbsolutelyContinuousOnInterval s 0 T ∧ AbsolutelyContinuousOnInterval i 0 T ∧
    AbsolutelyContinuousOnInterval r 0 T ∧ AbsolutelyContinuousOnInterval x 0 T
  state : ∀ᵐ t, t ∈ Icc 0 T →
    HasDerivAt s (-β * s t * i t * p t - s t * v t) t ∧
    HasDerivAt i (β * s t * i t * p t + βr * r t * i t * p t - γ * i t) t ∧
    HasDerivAt r (-βr * r t * i t * p t + s t * v t + γ * i t) t ∧
    HasDerivAt x (cP * (s t + r t) * (1 - p t) + cI * i t + cV * s t * v t) t
  costateAC : AbsolutelyContinuousOnInterval lC 0 T ∧ AbsolutelyContinuousOnInterval lS 0 T ∧
    AbsolutelyContinuousOnInterval lR 0 T
  terminal : lC T = 1 ∧ lS T = 0 ∧ lR T = 0
  adjoint : ∀ᵐ t, t ∈ Icc 0 T →
    let d := lC t * (cI - cP * (1 - p t)) + γ * lR t -
      p t * (β * s t * lS t + βr * r t * lR t)
    HasDerivAt lC 0 t ∧
    HasDerivAt lS (d + β * i t * p t * lS t - v t * (cV * lC t - lS t + lR t)) t ∧
    HasDerivAt lR (d + βr * i t * p t * lR t) t
  minimizes : ∀ᵐ t, t ∈ Icc 0 T →
    let φP := -cP * (s t + r t) * lC t - i t * (β * s t * lS t + βr * r t * lR t)
    let φV := s t * (cV * lC t - lS t + lR t)
    ∀ u ∈ Icc pMin 1, ∀ w ∈ Icc 0 vMax, φP * p t + φV * v t ≤ φP * u + φV * w

variable {T β βr γ cP cI cV pMin vMax : ℝ} {p v s i r x lC lS lR : ℝ → ℝ}

private lemma pos_of_lower_bound {y : ℝ → ℝ} (K : ℝ)
    (hy : AbsolutelyContinuousOnInterval y 0 T) (hy₀ : 0 < y 0)
    (h : ∀ᵐ t, t ∈ Icc 0 T → ∃ d, HasDerivAt y d t ∧ 0 ≤ K * y t + d)
    {t : ℝ} (ht : t ∈ Icc 0 T) : 0 < y t := by
  let E (u : ℝ) := Real.exp (K * u)
  have hE : AbsolutelyContinuousOnInterval E 0 t :=
    ContDiffOn.absolutelyContinuousOnInterval (by unfold E; fun_prop)
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht.2
  have hy' : AbsolutelyContinuousOnInterval y 0 t := hy.mono (by
    rwa [uIcc_of_le ht.1, uIcc_of_le (ht.1.trans ht.2)])
  have hmono : 0 ≤ (E * y) t - (E * y) 0 := by
    rw [← (hE.mul hy').integral_deriv_eq_sub]
    refine intervalIntegral.integral_nonneg_of_ae_restrict ht.1 ?_
    rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
    filter_upwards [h] with u hu hut
    obtain ⟨d, hd, hbound⟩ := hu (hsub hut)
    have he : HasDerivAt E (E u * K) u := by
      simpa [E] using ((hasDerivAt_id' u).const_mul K).exp
    rw [(he.mul hd).deriv, mul_assoc, ← mul_add]
    exact mul_nonneg (Real.exp_pos _).le hbound
  have hpos : 0 < E t * y t := lt_of_lt_of_le (by simpa [E] using hy₀) (sub_nonneg.mp hmono)
  exact pos_of_mul_pos_right hpos (Real.exp_pos _).le

private lemma state_pos (h : IsCandidate T β βr γ cP cI cV pMin vMax p v s i r x lC lS lR)
    (hs : 0 < s 0) (hi : 0 < i 0) {t : ℝ} (ht : t ∈ Icc 0 T) : 0 < s t ∧ 0 < i t := by
  obtain ⟨hβ, hβr, _⟩ := h.rates
  constructor
  · refine pos_of_lower_bound (β + vMax) h.stateAC.1 hs ?_ ht
    filter_upwards [h.state, h.box] with u hu hb huT
    obtain ⟨hsu, hiu, hru, hsum⟩ := h.simplex u huT
    obtain ⟨hp, hv⟩ := hb huT
    refine ⟨_, (hu huT).1, ?_⟩
    have hip : i u * p u ≤ 1 := (mul_le_of_le_one_right hiu hp.2).trans (by linarith)
    have hle := mul_le_of_le_one_right hβ.le hip
    linarith only [mul_nonneg hsu (add_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr hv.2))]
  · refine pos_of_lower_bound γ h.stateAC.2.1 hi ?_ ht
    filter_upwards [h.state, h.box] with u hu hb huT
    obtain ⟨hsu, hiu, hru, _⟩ := h.simplex u huT
    have hp : 0 < p u := h.limits.1.1.trans_le (hb huT).1.1
    refine ⟨_, (hu huT).2.1, ?_⟩
    rw [add_sub_cancel]
    positivity

private lemma switches_incompatible {s i r p cP cV β βr a b : ℝ}
    (hs : 0 < s) (hi : 0 < i) (hr : 0 ≤ r) (hp : 0 < p)
    (hcP : 0 < cP) (hcV : 0 < cV) (hβ : 0 < β) (hlt : β < βr)
    (hv : cV - a + b = 0) (hd : i * p * (β * a - βr * b) = 0) :
    -cP * (s + r) - i * (β * s * a + βr * r * b) < 0 := by
  have heq := (mul_eq_zero.mp hd).resolve_left (mul_pos hi hp).ne'
  have hb : 0 < b := by
    have hprod : (βr - β) * b = β * cV := by linear_combination -β * hv - heq
    exact pos_of_mul_pos_right (hprod.symm ▸ mul_pos hβ hcV) (sub_nonneg.mpr hlt.le)
  have ha : 0 < a := by linarith
  have hβr := hβ.trans hlt
  apply sub_neg.mpr
  exact lt_of_lt_of_le (mul_neg_of_neg_of_pos (neg_neg_of_pos hcP)
    (add_pos_of_pos_of_nonneg hs hr)) (by positivity)

/-- **No simultaneous singular arcs in SIRI control.** Suppose the costs of protection,
infection and vaccination are positive, the susceptible and infected fractions start positive,
and the reinfection rate exceeds the first-infection rate. For any normal candidate with the
bounded measurable inputs, positive rates, simplex dynamics and terminal costate `(1,0,0)` of
`IsCandidate`, the two switching functions cannot both vanish throughout a nonempty open
interval in `[0,T]`. This includes `pMin = 1`. Positivity of the infection cost is retained
from the problem although the exclusion does not need its sign.

Source: Urmee Maitra, Ashish R. Hota, Rohit Gupta, Alfred O. Hero, *Optimal protection and
vaccination against epidemics with reinfection risk*, AIMS Mathematics 10 (2025), 10140–10162,
DOI 10.3934/math.2025462; arXiv:2504.08191 (2025), §§2–3 and §4, Proposition 2 under
Assumption 4.1, restricted here to positive initial susceptible and infected fractions. -/
theorem no_simultaneous_singular_arcs
    (h : IsCandidate T β βr γ cP cI cV pMin vMax p v s i r x lC lS lR)
    (hcP : 0 < cP) (_hcI : 0 < cI) (hcV : 0 < cV) (hs : 0 < s 0) (hi : 0 < i 0)
    (hlt : β < βr) :
    ¬ ∃ a b : ℝ, a < b ∧ Ioo a b ⊆ Icc 0 T ∧ ∀ t ∈ Ioo a b,
      -cP * (s t + r t) * lC t - i t * (β * s t * lS t + βr * r t * lR t) = 0 ∧
      s t * (cV * lC t - lS t + lR t) = 0 := by
  rintro ⟨a, b, hab, hsub, hzero⟩
  have hC : ∀ t ∈ Icc 0 T, lC t = 1 := by
    obtain ⟨k, hk⟩ := h.costateAC.1.const_of_ae_hasDerivAt_zero (by
      rw [uIcc_of_le h.horizon.le]
      filter_upwards [h.adjoint] with t ht htT using (ht htT).1)
    rw [uIcc_of_le h.horizon.le] at hk
    exact fun t ht => (hk t ht).trans ((hk T ⟨h.horizon.le, le_rfl⟩).symm.trans h.terminal.1)
  have hv (t : ℝ) (ht : t ∈ Ioo a b) : cV - lS t + lR t = 0 := by
    have hz := (mul_eq_zero.mp (hzero t ht).2).resolve_left
      (state_pos h hs hi (hsub ht)).1.ne'
    rwa [hC t (hsub ht), mul_one] at hz
  have hvol : 0 < volume (Ioo a b) := (Measure.measure_Ioo_pos _).mpr hab
  obtain ⟨t, ht, hadj, hbox⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hvol.ne'
    (ae_restrict_of_ae (h.adjoint.and h.box))
  have htT := hsub ht
  obtain ⟨_, hS, hR⟩ := hadj htT
  have hconst : HasDerivAt (fun u => lS u - lR u) 0 t := by
    apply (hasDerivAt_const t cV).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
    linarith only [hv u hu]
  have hd := (hS.fun_sub hR).unique hconst
  rw [hC t htT, mul_one, hv t ht, mul_zero, sub_zero] at hd
  have hdiff : i t * p t * (β * lS t - βr * lR t) = 0 := by linear_combination hd
  obtain ⟨hst, hit⟩ := state_pos h hs hi htT
  have hp := h.limits.1.1.trans_le (hbox htT).1.1
  have hneg := switches_incompatible hst hit (h.simplex t htT).2.2.1 hp hcP hcV h.rates.1 hlt
    (hv t ht) hdiff
  have hz := (hzero t ht).1
  rw [hC t htT, mul_one] at hz
  exact hneg.ne hz

end Domains.Biology.Epidemiology.SIRIControl
