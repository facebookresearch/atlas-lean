/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Epidemiology.NextGenerationMatrix
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathlibExt.LinearAlgebra.Matrix.SpectralRadiusVecMulVec

/-!
# Community and hospital transmission in the SEIAHR model

The six mixing compartments are susceptible, exposed, symptomatic, asymptomatic, hospitalized
and recovered, in that order. Lockdown adds a nonmixing class. The reproduction number is the
spectral radius of the next-generation matrix on the four infected compartments. It is the same
sum of community and hospital contributions at the disease-free states of both models.

## References

* [T. Sardar and S. Rana, *Effective lockdown and role of hospital-based COVID-19 transmission in
  some Indian states: An outbreak risk analysis* (main text, model and reproduction-number
  decomposition) (not read; unverified)][sardarRana2020lockdown].
-/

public section

namespace Domains.Biology.Epidemiology.SEIAHRLockdown

open Matrix MathlibExt.Biology.Epidemiology.NextGenerationMatrix

/-- **Rates and fractions of the SEIAHR model.** Recruitment $\Lambda$ and natural mortality
$\mu$ are positive. The fraction $\rho$ of susceptibles exposed to hospital transmission and
the symptomatic fraction $\kappa$ lie in $[0,1]$. The remaining rates are nonnegative:
community and hospital transmission $\beta_1,\beta_2$, progression $\sigma$, admission $\tau$,
symptomatic, asymptomatic and hospital recovery $\gamma_1,\gamma_2,\gamma_3$, and disease
mortality in hospital $\delta$. -/
structure SEIAHRParameters where
  /-- **Recruitment.** The inflow of susceptibles. -/
  Λ : ℝ
  /-- **Natural mortality.** The per capita death rate in every class. -/
  μ : ℝ
  /-- **Community transmission rate.** Both symptomatic and asymptomatic cases transmit. -/
  β₁ : ℝ
  /-- **Hospital transmission rate.** The rate before restricting susceptible contacts. -/
  β₂ : ℝ
  /-- **Hospital contact fraction.** The share of susceptibles exposed to hospital cases. -/
  ρ : ℝ
  /-- **Progression rate.** The rate of leaving exposure for an infectious class. -/
  σ : ℝ
  /-- **Symptomatic fraction.** The share of progressing cases that become symptomatic. -/
  κ : ℝ
  /-- **Admission rate.** The hospitalization rate of symptomatic cases. -/
  τ : ℝ
  /-- **Symptomatic recovery rate.** Recovery before hospitalization. -/
  γ₁ : ℝ
  /-- **Asymptomatic recovery rate.** Recovery without symptoms. -/
  γ₂ : ℝ
  /-- **Hospital recovery rate.** Recovery after admission. -/
  γ₃ : ℝ
  /-- **Disease mortality rate.** Excess mortality in hospital. -/
  δ : ℝ
  recruit_pos : 0 < Λ
  death_pos : 0 < μ
  community_nonneg : 0 ≤ β₁
  hospital_nonneg : 0 ≤ β₂
  contact : ρ ∈ Set.Icc (0 : ℝ) 1
  progress_nonneg : 0 ≤ σ
  symptomatic : κ ∈ Set.Icc (0 : ℝ) 1
  admission_nonneg : 0 ≤ τ
  recovery₁ : 0 ≤ γ₁
  recovery₂ : 0 ≤ γ₂
  recovery₃ : 0 ≤ γ₃
  mortality_nonneg : 0 ≤ δ

namespace SEIAHRParameters

variable (p : SEIAHRParameters)

/-- **Six-compartment SEIAHR vector field.** In the order $(S,E,I_S,I_A,H,R)$ let $N$ be the
sum of the coordinates. Incidence $J=(S/N)(\beta_1(I_S+I_A)+\beta_2\rho H)$ is zero at
$N=0$. The six rates of change are $\Lambda-J-\mu S$, $J-(\mu+\sigma)E$,
$\kappa\sigma E-(\gamma_1+\mu+\tau)I_S$, $(1-\kappa)\sigma E-(\mu+\gamma_2)I_A$,
$\tau I_S-(\delta+\gamma_3+\mu)H$ and $\gamma_1 I_S+\gamma_2 I_A+\gamma_3 H-\mu R$. -/
noncomputable def seiahrField (x : Fin 6 → ℝ) : Fin 6 → ℝ :=
  let incidence := x 0 / (∑ i, x i) * (p.β₁ * (x 2 + x 3) + p.β₂ * p.ρ * x 4)
  ![p.Λ - incidence - p.μ * x 0,
    incidence - (p.μ + p.σ) * x 1,
    p.κ * p.σ * x 1 - (p.γ₁ + p.μ + p.τ) * x 2,
    (1 - p.κ) * p.σ * x 1 - (p.μ + p.γ₂) * x 3,
    p.τ * x 2 - (p.δ + p.γ₃ + p.μ) * x 4,
    p.γ₁ * x 2 + p.γ₂ * x 3 + p.γ₃ * x 4 - p.μ * x 5]

/-- **SEIAHR vector field with a nonmixing lockdown class.** The state is $((S,E,I_S,I_A,H,R),L)$.
Subtract $\ell S-\omega L$ from the susceptible rate of change and set
$\dot L=\ell S-(\omega+\mu)L$. The remaining equations are unchanged. Incidence uses the sum
of the six mixing coordinates, i.e. $N-L$ for total population $N$ including $L$, and vanishes
if this sum is zero. -/
noncomputable def lockdownField (ℓ ω : ℝ) (y : (Fin 6 → ℝ) × ℝ) : (Fin 6 → ℝ) × ℝ :=
  let flow := ℓ * y.1 0 - ω * y.2
  (p.seiahrField y.1 - ![flow, 0, 0, 0, 0, 0], flow - p.μ * y.2)

/-- **Disease-free state of SEIAHR without lockdown.** The susceptible population is
$\Lambda/\mu$ and all other compartments are empty. -/
noncomputable def diseaseFreeState : Fin 6 → ℝ := ![p.Λ / p.μ, 0, 0, 0, 0, 0]

/-- **Disease-free state of SEIAHR under lockdown.** For entry and return rates
$\ell,\omega\ge 0$, the share $\ell/(\mu+\omega+\ell)$ of the population $\Lambda/\mu$ is
locked down and all others are mixing susceptibles. -/
noncomputable def lockdownDFE (ℓ ω : ℝ) : (Fin 6 → ℝ) × ℝ :=
  let z := p.Λ / (p.μ * (p.μ + ω + ℓ))
  (![z * (p.μ + ω), 0, 0, 0, 0, 0], z * ℓ)

/-- **Transfer matrix for the four infected SEIAHR classes.** In the order $(E,I_S,I_A,H)$,
net outflows excluding new infections have diagonal rates $\mu+\sigma$, $\gamma_1+\mu+\tau$,
$\mu+\gamma_2$, $\delta+\gamma_3+\mu$. The only off-diagonal transfers are from $E$ to
$I_S,I_A$ at rates $\kappa\sigma,(1-\kappa)\sigma$ and from $I_S$ to $H$ at rate $\tau$;
they enter with negative sign in the receiving row and sending column. -/
def transferMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  !![p.μ + p.σ, 0, 0, 0;
     -(p.κ * p.σ), p.γ₁ + p.μ + p.τ, 0, 0;
     -((1 - p.κ) * p.σ), 0, p.μ + p.γ₂, 0;
     0, -p.τ, 0, p.δ + p.γ₃ + p.μ]

/-- **Next-generation reproduction number for SEIAHR.** For a mixing state $x$, let $q$ be
the susceptible share of this state (zero if the sum vanishes). The infection matrix $F$ has
exposed row $q(0,\beta_1,\beta_1,\beta_2\rho)$ and other rows zero. The number is the spectral
radius of $FV^{-1}$ for the transfer matrix $V$. At the disease-free equilibrium it gives the
basic reproduction number. No locked-down individual enters $q$. -/
noncomputable def reproductionNumber (x : Fin 6 → ℝ) : ℝ :=
  let q := x 0 / ∑ i, x i
  R0 (vecMulVec (Pi.single 0 1) ![0, q * p.β₁, q * p.β₁, q * (p.β₂ * p.ρ)]) p.transferMatrix

/-- **Community contribution to the SEIAHR reproduction number.** Add the terms from
symptomatic and asymptomatic cases, respectively
$\beta_1\kappa\sigma/((\mu+\sigma)(\gamma_1+\mu+\tau))$ and
$\beta_1(1-\kappa)\sigma/((\mu+\sigma)(\mu+\gamma_2))$. -/
noncomputable def communityContribution : ℝ :=
  p.β₁ * p.κ * p.σ / ((p.μ + p.σ) * (p.γ₁ + p.μ + p.τ)) +
    p.β₁ * (1 - p.κ) * p.σ / ((p.μ + p.σ) * (p.μ + p.γ₂))

/-- **Hospital contribution to the SEIAHR reproduction number.** The contribution from cases
admitted to hospital is
$\beta_2\kappa\rho\sigma\tau/((\mu+\sigma)(\gamma_1+\mu+\tau)(\delta+\gamma_3+\mu))$. -/
noncomputable def hospitalContribution : ℝ :=
  p.β₂ * p.κ * p.ρ * p.σ * p.τ / ((p.μ + p.σ) * (p.γ₁ + p.μ + p.τ) * (p.δ + p.γ₃ + p.μ))

/-- **SEIAHR reproduction number in an all-susceptible population.** At any positive
all-susceptible mixing population, the spectral radius of the SEIAHR next-generation matrix
equals the community contribution plus the hospital contribution.

Source: [T. Sardar and S. Rana, *Effective lockdown and role of hospital-based COVID-19
transmission in some Indian states: An outbreak risk analysis* (main text, reproduction-number
decomposition) (not read; unverified)][sardarRana2020lockdown]. -/
theorem reproduction_all_susceptible {s : ℝ} (hs : 0 < s) :
    p.reproductionNumber ![s, 0, 0, 0, 0, 0] =
      p.communityContribution + p.hospitalContribution := by
  have ha := add_pos_of_pos_of_nonneg p.death_pos p.progress_nonneg
  have hb := add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos p.recovery₁ p.death_pos)
    p.admission_nonneg
  have hc := add_pos_of_pos_of_nonneg p.death_pos p.recovery₂
  have hd := add_pos_of_nonneg_of_pos (add_nonneg p.mortality_nonneg p.recovery₃) p.death_pos
  have htri : p.transferMatrix.IsLowerTriangular := by
    intro i j hij
    change i < j at hij
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij (by decide)
  have hu : IsUnit p.transferMatrix.det := by
    rw [isUnit_iff_ne_zero, htri.det_ne_zero_iff]
    intro i
    fin_cases i
    · exact ha.ne'
    · exact hb.ne'
    · exact hc.ne'
    · exact hd.ne'
  -- Only the column of the inverse for a newly exposed individual is needed.
  let u : Fin 4 → ℝ := Pi.single 0 1
  let v : Fin 4 → ℝ := ![0, p.β₁, p.β₁, p.β₂ * p.ρ]
  let w : Fin 4 → ℝ := ![1 / (p.μ + p.σ),
    p.κ * p.σ / ((p.μ + p.σ) * (p.γ₁ + p.μ + p.τ)),
    (1 - p.κ) * p.σ / ((p.μ + p.σ) * (p.μ + p.γ₂)),
    p.κ * p.σ * p.τ / ((p.μ + p.σ) * (p.γ₁ + p.μ + p.τ) * (p.δ + p.γ₃ + p.μ))]
  have hw : p.transferMatrix *ᵥ w = u := by
    ext i
    fin_cases i <;> simp [transferMatrix, mulVec, dotProduct, Fin.sum_univ_succ, w, u]
      <;> field_simp <;> ring
  have hcol : p.transferMatrix⁻¹ *ᵥ u = w := by
    rw [← hw, mulVec_mulVec, nonsing_inv_mul _ hu, one_mulVec]
  have hdot : (v ᵥ* p.transferMatrix⁻¹) ⬝ᵥ u =
      p.communityContribution + p.hospitalContribution := by
    rw [← dotProduct_mulVec, hcol]
    simp [v, w, dotProduct, Fin.sum_univ_succ, communityContribution, hospitalContribution]
    ring
  have hn : 0 ≤ p.communityContribution + p.hospitalContribution := by
    have := p.community_nonneg
    have := p.hospital_nonneg
    have := p.contact.1
    have := p.progress_nonneg
    have := p.symptomatic.1
    have := sub_nonneg.mpr p.symptomatic.2
    have := p.admission_nonneg
    unfold communityContribution hospitalContribution
    positivity
  have hq : (![s, 0, 0, 0, 0, 0] : Fin 6 → ℝ) 0 / ∑ i, ![s, 0, 0, 0, 0, 0] i = 1 := by
    simp [Fin.sum_univ_succ, hs.ne']
  simp only [reproductionNumber, hq, one_mul, R0, vecMulVec_mul]
  have hmap : (vecMulVec u (v ᵥ* p.transferMatrix⁻¹)).map (algebraMap ℝ ℂ) =
      vecMulVec (fun i => (u i : ℂ)) (fun i => ((v ᵥ* p.transferMatrix⁻¹) i : ℂ)) := by
    ext i j
    simp [vecMulVec_apply]
  have hcplx : (fun i => ((v ᵥ* p.transferMatrix⁻¹) i : ℂ)) ⬝ᵥ (fun i => (u i : ℂ)) =
      ((p.communityContribution + p.hospitalContribution : ℝ) : ℂ) := by
    rw [← hdot]
    simp [dotProduct]
  rw [hmap, spectralRadius_vecMulVec, hcplx, ENNReal.coe_toReal, coe_nnNorm,
    Complex.norm_real, Real.norm_of_nonneg hn]

/-- **SEIAHR equilibria and reproduction numbers with and without lockdown.** With nonnegative
entry and return rates the two disease-free states are equilibria of their respective fields.
Both have the same reproduction number, the sum of the community and hospital contributions.

Source: [T. Sardar and S. Rana, *Effective lockdown and role of hospital-based COVID-19
transmission in some Indian states: An outbreak risk analysis* (main text, lockdown model and
reproduction-number decomposition) (not read; unverified)][sardarRana2020lockdown]. -/
theorem diseaseFree_comparison {ℓ ω : ℝ} (hℓ : 0 ≤ ℓ) (hω : 0 ≤ ω) :
    p.seiahrField p.diseaseFreeState = 0 ∧ p.lockdownField ℓ ω (p.lockdownDFE ℓ ω) = 0 ∧
    p.reproductionNumber p.diseaseFreeState = p.communityContribution + p.hospitalContribution ∧
    p.reproductionNumber (p.lockdownDFE ℓ ω).1 = p.reproductionNumber p.diseaseFreeState := by
  have hμ := p.death_pos
  have hΛ := p.recruit_pos
  have hsum : 0 < p.μ + ω + ℓ := by positivity
  have hbase := p.reproduction_all_susceptible (div_pos hΛ hμ)
  refine ⟨?_, ?_, hbase, ?_⟩
  · ext i
    fin_cases i <;> simp [seiahrField, diseaseFreeState]
    field_simp
    ring
  · refine Prod.ext ?_ ?_
    · ext i
      fin_cases i <;> simp [lockdownField, lockdownDFE, seiahrField]
      field_simp
      ring
    · simp [lockdownField, lockdownDFE]
      ring
  · rw [show p.reproductionNumber p.diseaseFreeState = _ from hbase]
    exact p.reproduction_all_susceptible (s := p.Λ / (p.μ * (p.μ + ω + ℓ)) * (p.μ + ω))
      (by positivity)

end SEIAHRParameters

end Domains.Biology.Epidemiology.SEIAHRLockdown
