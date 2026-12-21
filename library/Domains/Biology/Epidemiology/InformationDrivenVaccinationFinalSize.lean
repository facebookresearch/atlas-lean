/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.InformationVaccinationFinalSize
import Batteries.Tactic.Lint.Misc
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Topology.Order.IntermediateValue

/-!
# Final-size identities for information-driven vaccination

The loss of susceptibles equals cumulative incidence. The logarithm of the initial-to-final
susceptible ratio equals the transmission coefficient times cumulative exposure.
The vaccination formula requires only integrability of the propensity on each finite time
interval. The auxiliary level-set root need not equal the limiting susceptible fraction.

## References

* [S. Ghosh, M. Banerjee and V. Volpert, *An Age-Distributed Immuno-Epidemiological Model with
  Information-Based Vaccination Decision* (§3.2, (20)–(23))][ghosh2026vaccination]
* [S. Ghosh, M. Banerjee and V. Volpert, *An age-distributed immuno-epidemiological model with
  information-based vaccination decision* (§4.1, (4.6)–(4.13))][ghosh2024vaccination]
-/

namespace WantedExt.Biology.InformationDrivenVaccinationFinalSizeWanted

open Domains.Biology.Epidemiology.InformationVaccinationFinalSize
open Filter MeasureTheory Set
open scoped Topology

@[expose] public section

/-- The function $\mathcal G(x)=\ln x/(x-1)$, the auxiliary final-size function on $(0,1)$. -/
noncomputable def finalSizeFunction (x : ℝ) : ℝ :=
  Real.log x / (x - 1)

/-- The level $\Lambda=\beta(1-\rho_0)S_0/k$ determined by transmission, initial susceptibility and
the minimal vaccination propensity $k$. -/
noncomputable def finalSizeLevel (β ρ₀ S₀ k : ℝ) : ℝ :=
  β * (1 - ρ₀) * S₀ / k

end

-- A trajectory with an integrable derivative agrees with its absolutely continuous primitive.
private lemma trajectory_ac {u v : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hu : ∀ s, 0 ≤ s → HasDerivAt u (v s) s) (hv : IntervalIntegrable v volume 0 t) :
    AbsolutelyContinuousOnInterval u 0 t := by
  have hc : AbsolutelyContinuousOnInterval (fun _ : ℝ => u 0) 0 t :=
    (LipschitzWith.const (u 0)).lipschitzOnWith.absolutelyContinuousOnInterval
  refine (hc.add (hv.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)).congr ?_
  intro x hx
  change u 0 + (∫ s in 0..x, v s) = u x
  have hsub := uIcc_subset_uIcc left_mem_uIcc hx
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs => hu s (uIcc_of_le ht ▸ hsub hs).1) (hv.mono_set hsub)]
  abel

-- The integrating factor has derivative only almost everywhere when the rate is integrable.
private lemma unvaccinated_eq {ρ q : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hq : IntervalIntegrable q volume 0 t) (hρ : ∀ s, 0 ≤ s → HasDerivAt ρ (q s * (1 - ρ s)) s) :
    1 - ρ t = (1 - ρ 0) * Real.exp (-(∫ s in 0..t, q s)) := by
  let Q (x : ℝ) := ∫ s in 0..x, q s
  have hQ : AbsolutelyContinuousOnInterval Q 0 t :=
    hq.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  obtain ⟨M, hM⟩ := hQ.exists_bound
  obtain ⟨K, hK⟩ := (Real.contDiff_exp (n := 1)).contDiffOn.exists_lipschitzOnWith
    (by decide) (convex_Icc (-M) M) isCompact_Icc
  have hE := hK.comp_absolutelyContinuousOnInterval
    (fun x hx => abs_le.mp (hM x hx)) hQ
  have hu s (hs : 0 ≤ s) := (hρ s hs).const_sub 1
  have hc : ContinuousOn (fun s => 1 - ρ s) (uIcc 0 t) :=
    fun s hs => (hu s (uIcc_of_le ht ▸ hs).1).continuousAt.continuousWithinAt
  have hac := trajectory_ac ht hu (hq.mul_continuousOn hc).neg
  obtain ⟨C, hC⟩ := (hac.fun_mul hE).const_of_ae_hasDerivAt_zero (by
    filter_upwards [hq.ae_hasDerivAt_integral] with s hs hs'
    have hQs : HasDerivAt Q (q s) s := hs hs' 0 left_mem_uIcc
    exact ((hu s (uIcc_of_le ht ▸ hs').1).mul hQs.exp).congr_deriv (by ring))
  have heq := (hC t right_mem_uIcc).trans (hC 0 left_mem_uIcc).symm
  simpa [Q, Real.exp_neg, ← div_eq_mul_inv, eq_div_iff (Real.exp_ne_zero _)] using heq

-- Integrate the susceptible equation first in population units, then in logarithmic units.
private lemma susceptible_identities {β Sf : ℝ} {S I ρ : ℝ → ℝ}
    (hpos : ∀ t, 0 ≤ t → 0 < S t) (hSf_pos : 0 < Sf) (hSf : Tendsto S atTop (𝓝 Sf))
    (hJ : IntegrableOn (incidence β S ρ I) (Ioi 0))
    (hE : IntegrableOn (fun t => (1 - ρ t) * I t) (Ioi 0))
    (hS : ∀ t, 0 ≤ t → HasDerivAt S (-incidence β S ρ I t) t) :
    S 0 - Sf = (∫ t in Ioi 0, incidence β S ρ I t) ∧
      Real.log (S 0 / Sf) = β * ∫ t in Ioi 0, (1 - ρ t) * I t := by
  have hJ' := integral_Ioi_of_hasDerivAt_of_tendsto' hS hJ.neg hSf
  have hlog (t : ℝ) (ht : t ∈ Ici 0) : HasDerivAt (fun s => Real.log (S s))
      (-β * ((1 - ρ t) * I t)) t := by
    apply ((hS t ht).log (hpos t ht).ne').congr_deriv
    rw [div_eq_iff (hpos t ht).ne']
    unfold incidence
    ring
  have hE' := integral_Ioi_of_hasDerivAt_of_tendsto' hlog (hE.const_mul (-β))
    ((Real.continuousAt_log hSf_pos.ne').tendsto.comp hSf)
  rw [integral_neg] at hJ'
  rw [integral_const_mul] at hE'
  rw [Real.log_div (hpos 0 le_rfl).ne' hSf_pos.ne']
  exact ⟨by linarith, by linarith⟩

-- These are the slopes of the log secants with one endpoint fixed at 1.
private lemma finalSizeFunction_strictAntiOn : StrictAntiOn finalSizeFunction (Ioo 0 1) := by
  intro x hx y hy hxy
  simpa [finalSizeFunction] using strictConcaveOn_log_Ioi.secant_strict_mono
    (a := 1) (mem_Ioi.mpr one_pos) hx.1 hy.1 hx.2.ne hy.2.ne hxy

private lemma tendsto_finalSizeFunction_nhdsGT_zero : Tendsto finalSizeFunction (𝓝[>] 0) atTop := by
  have h : ContinuousAt (fun x : ℝ => (x - 1)⁻¹) 0 := by fun_prop (disch := norm_num)
  exact Real.tendsto_log_nhdsGT_zero.atBot_mul_neg (by norm_num : ((0 : ℝ) - 1)⁻¹ < 0)
    h.continuousWithinAt

private lemma tendsto_finalSizeFunction_nhdsLT_one : Tendsto finalSizeFunction (𝓝[<] 1) (𝓝 1) := by
  have heq : finalSizeFunction = slope Real.log 1 := by
    ext x
    simp [slope_def_field, finalSizeFunction]
  rw [heq]
  simpa using (hasDerivAt_iff_tendsto_slope_left_right.mp (Real.hasDerivAt_log one_ne_zero)).1

private lemma finalSizeFunction_root {L : ℝ} (hL : 1 < L) :
    ∃! x, x ∈ Ioo 0 1 ∧ finalSizeFunction x = L := by
  have hc : ContinuousOn finalSizeFunction (Ioo 0 1) := fun x hx =>
    ((Real.continuousAt_log hx.1.ne').div (continuousAt_id.sub continuousAt_const)
      (sub_ne_zero.mpr hx.2.ne)).continuousWithinAt
  obtain ⟨x, hx, h⟩ := isPreconnected_Ioo.intermediate_value_Ioi
    (le_principal_iff.mpr (Ioo_mem_nhdsLT (zero_lt_one' ℝ)))
    (le_principal_iff.mpr (Ioo_mem_nhdsGT (zero_lt_one' ℝ))) hc
    tendsto_finalSizeFunction_nhdsLT_one tendsto_finalSizeFunction_nhdsGT_zero hL
  exact ⟨x, ⟨hx, h⟩, fun y hy => finalSizeFunction_strictAntiOn.injOn hy.1 hx (hy.2.trans h.symm)⟩

-- The full model hypotheses belong to the public statement; the two scalar equations suffice here.
set_option linter.unusedVariables false in
/-- Final-size relations for the age-independent model with fully effective vaccination,
where `β` denotes the scaled transmission coefficient `β̂ / N` and the information index is
`m (I t)`. The recovery and death kernels are nonnegative, locally interval integrable on
nonnegative times, and have combined cohort mass at most one. Kernel integrability is an
explicit regularity condition ensuring that the cohort and finite-time convolution integrals
are genuine integrals rather than the default value of a nonintegrable Bochner integral.

The susceptible trajectory and its assumed final limit are positive; the initial vaccinated
proportion lies in `[0, 1]`. The propensity is nonnegative and locally interval integrable along
the trajectory. Incidence and residual infectious exposure are integrable on `(0, ∞)`.
These finiteness and positivity hypotheses make both final-size identities meaningful;
existence of the final limit is a hypothesis. The differential equations supply trajectory
continuity for finite-time convolutions.

The conclusions give the vaccination formula, cumulative-incidence and logarithmic identities,
the exponential bound under a positive lower bound on propensity, and the monotonicity,
endpoint limits and unique level-set root of the auxiliary function. The root is not asserted
to equal the final susceptible fraction.

Sources: S. Ghosh, M. Banerjee and V. Volpert, "An Age-Distributed Immuno-Epidemiological Model
with Information-Based Vaccination Decision", Mathematics 14 (2025), 162, Section 2.2,
condition (10), Section 3, equations (11)–(15) with `ε = 1`, and Section 3.2, equations (20)–(23),
https://doi.org/10.3390/math14010162. The same authors, "An age-distributed immuno-epidemiological
model with information-based vaccination decision", arXiv:2404.00365v1 (2024), Section 2,
condition (2.10), and Section 4, equations (4.1)–(4.5) and estimates (4.6)–(4.13),
https://doi.org/10.48550/arXiv.2404.00365. -/
@[nolint unusedArguments]
public theorem final_size_information_driven_vaccination
    (β S₀ ρ₀ Sf : ℝ) (S I R D ρ r d m P : ℝ → ℝ)
    (hβ : 0 ≤ β)
    (hS₀ : S 0 = S₀) (hρ₀ : ρ 0 = ρ₀)
    (hS_pos : ∀ t : ℝ, 0 ≤ t → 0 < S t)
    (hI_nonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ I t)
    (hρ₀_nonneg : 0 ≤ ρ₀) (hρ₀_le_one : ρ₀ ≤ 1)
    (hSf_pos : 0 < Sf) (hSf : Tendsto S atTop (𝓝 Sf))
    (hr_nonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ r t)
    (hd_nonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ d t)
    (hr_integrable : ∀ T : ℝ, 0 ≤ T → IntervalIntegrable r volume 0 T)
    (hd_integrable : ∀ T : ℝ, 0 ≤ T → IntervalIntegrable d volume 0 T)
    (hcohort : ∀ ζ t₀ : ℝ, 0 ≤ ζ → ζ < t₀ →
      (∫ ξ in ζ..t₀, (r (ξ - ζ) + d (ξ - ζ))) ≤ 1)
    (hP_nonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ P (m (I t)))
    (hP_integrable : ∀ T : ℝ, 0 ≤ T →
      IntervalIntegrable (fun t => P (m (I t))) volume 0 T)
    (hJ_integrable : IntegrableOn (incidence β S ρ I) (Set.Ioi 0) volume)
    (hexposure_integrable : IntegrableOn (fun t => (1 - ρ t) * I t) (Set.Ioi 0) volume)
    (hS : ∀ t : ℝ, 0 ≤ t → HasDerivAt S (-incidence β S ρ I t) t)
    (hI : ∀ t : ℝ, 0 ≤ t → HasDerivAt I
      (incidence β S ρ I t - (∫ ζ in 0..t, r (t - ζ) * incidence β S ρ I ζ) -
        (∫ ζ in 0..t, d (t - ζ) * incidence β S ρ I ζ)) t)
    (hR : ∀ t : ℝ, 0 ≤ t → HasDerivAt R
      (∫ ζ in 0..t, r (t - ζ) * incidence β S ρ I ζ) t)
    (hD : ∀ t : ℝ, 0 ≤ t → HasDerivAt D
      (∫ ζ in 0..t, d (t - ζ) * incidence β S ρ I ζ) t)
    (hρ : ∀ t : ℝ, 0 ≤ t → HasDerivAt ρ (P (m (I t)) * (1 - ρ t)) t) :
    (∀ t : ℝ, 0 ≤ t →
      1 - ρ t = (1 - ρ₀) * Real.exp (-(∫ ζ in 0..t, P (m (I ζ))))) ∧
    (S₀ - Sf = ∫ t in Set.Ioi 0, incidence β S ρ I t) ∧
    (Real.log (S₀ / Sf) = β * ∫ t in Set.Ioi 0, (1 - ρ t) * I t) ∧
    (∀ k : ℝ, 0 < k → (∀ t : ℝ, 0 ≤ t → k ≤ P (m (I t))) →
      ∀ t : ℝ, 0 ≤ t → 1 - ρ t ≤ (1 - ρ₀) * Real.exp (-k * t)) ∧
    StrictAntiOn finalSizeFunction (Set.Ioo 0 1) ∧
    Tendsto finalSizeFunction (𝓝[>] 0) atTop ∧
    Tendsto finalSizeFunction (𝓝[<] 1) (𝓝 1) ∧
    (∀ k : ℝ, 0 < k → 1 < finalSizeLevel β ρ₀ S₀ k →
      ∃! x : ℝ, x ∈ Set.Ioo 0 1 ∧ finalSizeFunction x = finalSizeLevel β ρ₀ S₀ k) := by
  subst S₀
  subst ρ₀
  have hv t (ht : 0 ≤ t) := unvaccinated_eq ht (hP_integrable t ht) hρ
  obtain ⟨hinc, hlog⟩ := susceptible_identities hS_pos hSf_pos hSf hJ_integrable
    hexposure_integrable hS
  refine ⟨hv, hinc, hlog, ?_, finalSizeFunction_strictAntiOn, tendsto_finalSizeFunction_nhdsGT_zero,
    tendsto_finalSizeFunction_nhdsLT_one, fun _ _ hL => finalSizeFunction_root hL⟩
  intro k _ hk t ht
  rw [hv t ht, neg_mul]
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg ?_)) (sub_nonneg.mpr hρ₀_le_one)
  simpa [mul_comm] using intervalIntegral.integral_mono_on (f := fun _ => k) ht
    intervalIntegrable_const (hP_integrable t ht) (fun s hs => hk s hs.1)

end WantedExt.Biology.InformationDrivenVaccinationFinalSizeWanted
