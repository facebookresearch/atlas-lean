/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.InformationVaccinationFinalSize
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

@[expose] public section

namespace WantedExt.Biology.InformationDrivenVaccinationFinalSizeWanted

open Domains.Biology.Epidemiology.InformationVaccinationFinalSize
open Filter MeasureTheory
open scoped Topology

/-- The function $\mathcal G(x)=\ln x/(x-1)$, the auxiliary final-size function on $(0,1)$. -/
noncomputable def finalSizeFunction (x : ℝ) : ℝ :=
  Real.log x / (x - 1)

/-- The level $\Lambda=\beta(1-\rho_0)S_0/k$ determined by transmission, initial susceptibility and
the minimal vaccination propensity $k$. -/
noncomputable def finalSizeLevel (β ρ₀ S₀ k : ℝ) : ℝ :=
  β * (1 - ρ₀) * S₀ / k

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
public theorem_wanted final_size_information_driven_vaccination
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
      ∃! x : ℝ, x ∈ Set.Ioo 0 1 ∧ finalSizeFunction x = finalSizeLevel β ρ₀ S₀ k)

end WantedExt.Biology.InformationDrivenVaccinationFinalSizeWanted
