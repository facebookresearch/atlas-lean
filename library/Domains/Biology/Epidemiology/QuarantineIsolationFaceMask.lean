/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Quarantine–isolation model with face-mask use

The population partition, infection force and nine equations of Ngonghala et al. (2020),
with the stated susceptible-only equilibrium line. Only disease-induced deaths change the living
population: summing the nine equations gives
`N' = -(δ_u I_u + δ_a I_a + δ_h I_h + δ_icu I_icu)`, with no recruitment or migration.

This module declares the nine-compartment structure `State`, nonnegativity
`State.Nonnegative`, the living population `population`, the parameter structure `Params` with
its admissibility predicate
`Params.Admissible`, the mixing population `mixingPopulation`, the force of infection
`forceOfInfection`, the nine right-hand sides `field`, the solution predicate `IsSolution`
and the susceptible-only state `diseaseFree`, and proves that the constant susceptible-only
trajectory is a solution (`diseaseFree_isSolution`).

Source: C. N. Ngonghala, E. Iboi, S. Eikenberry, M. Scotch, C. R. MacIntyre, M. H. Bonds and
A. B. Gumel, "Mathematical assessment of the impact of non-pharmaceutical interventions on
curtailing the 2019 novel Coronavirus", Mathematical Biosciences 325 (2020), 108364,
Section 2, Eq. (2.1) and the force of infection, https://doi.org/10.1016/j.mbs.2020.108364.
-/

@[expose] public section

namespace WantedExt.Biology.QuarantineIsolationFaceMaskWanted

/-- The nine living compartments, ordered as `(S_u, S_q, E_u, E_q, I_u, I_a, I_h, I_icu, R)`. -/
structure State where
  /-- Non-quarantined susceptibles. -/
  Su : ℝ
  /-- Quarantined susceptibles. -/
  Sq : ℝ
  /-- Non-quarantined exposed individuals. -/
  Eu : ℝ
  /-- Quarantined exposed individuals. -/
  Eq : ℝ
  /-- Symptomatic infectious individuals. -/
  Iu : ℝ
  /-- Asymptomatic or mildly symptomatic infectious individuals. -/
  Ia : ℝ
  /-- Hospitalized or isolated individuals. -/
  Ih : ℝ
  /-- Individuals in intensive care. -/
  Iicu : ℝ
  /-- Recovered individuals. -/
  R : ℝ

/-- The living population `N = S_u + S_q + E_u + E_q + I_u + I_a + I_h + I_icu + R`, the sum of
the nine compartments. -/
def population (x : State) : ℝ :=
  x.Su + x.Sq + x.Eu + x.Eq + x.Iu + x.Ia + x.Ih + x.Iicu + x.R

/-- Nonnegative sizes of all nine compartments. -/
def State.Nonnegative (x : State) : Prop :=
  0 ≤ x.Su ∧ 0 ≤ x.Sq ∧ 0 ≤ x.Eu ∧ 0 ≤ x.Eq ∧ 0 ≤ x.Iu ∧
    0 ≤ x.Ia ∧ 0 ≤ x.Ih ∧ 0 ≤ x.Iicu ∧ 0 ≤ x.R

/-- Parameters of the quarantine–isolation model with face-mask use: the contact rate `β`, mask
coverage `c_M` and efficacy `ε_M`, relative infectiousness `η_a` and `η_h`, quarantine efficacy
`θ_q`, infection probability `p`, fractions `q`, `r`, `f_1`, `f_2`, residual susceptibility `θ_j`,
and the rates `ψ_q`, `σ_u`, `σ_q`, `α_u`, `φ_u`, `σ_a`, `ν_h`, `γ_u`, `γ_h`, `γ_a`, `γ_icu`,
`δ_u`, `δ_h`, `δ_a` and `δ_icu`. -/
structure Params where
  /-- Effective contact rate. -/
  β : ℝ
  /-- Fraction of the public wearing masks. -/
  cM : ℝ
  /-- Mask efficacy. -/
  εM : ℝ
  /-- Relative infectiousness of asymptomatic cases. -/
  ηa : ℝ
  /-- Relative infectiousness of hospitalized or isolated cases. -/
  ηh : ℝ
  /-- Efficacy of quarantine, isolation and intensive care in removing individuals from mixing. -/
  θq : ℝ
  /-- Per-contact probability of infection. -/
  p : ℝ
  /-- Fraction of traced contacts infected when quarantined. -/
  q : ℝ
  /-- Fraction of quarantined exposed cases progressing to hospitalization or isolation. -/
  r : ℝ
  /-- Fraction of non-quarantined exposed cases progressing to symptomatic infection. -/
  f1 : ℝ
  /-- Fraction of non-quarantined exposed cases progressing to hospitalization or isolation. -/
  f2 : ℝ
  /-- Residual susceptibility of quarantined susceptibles. -/
  θj : ℝ
  /-- Release rate of quarantined susceptibles. -/
  ψq : ℝ
  /-- Progression rate of non-quarantined exposed cases. -/
  σu : ℝ
  /-- Progression rate of quarantined exposed cases. -/
  σq : ℝ
  /-- Contact-tracing rate moving exposed cases into quarantine. -/
  αu : ℝ
  /-- Hospitalization or isolation rate of symptomatic cases. -/
  φu : ℝ
  /-- Detection rate moving asymptomatic cases into isolation. -/
  σa : ℝ
  /-- Rate of admission from hospitalization to intensive care. -/
  νh : ℝ
  /-- Recovery rate of symptomatic cases. -/
  γu : ℝ
  /-- Recovery rate of hospitalized or isolated cases. -/
  γh : ℝ
  /-- Recovery rate of asymptomatic cases. -/
  γa : ℝ
  /-- Recovery rate of intensive-care cases. -/
  γicu : ℝ
  /-- Disease-induced mortality rate of symptomatic cases. -/
  δu : ℝ
  /-- Disease-induced mortality rate of hospitalized or isolated cases. -/
  δh : ℝ
  /-- Disease-induced mortality rate of asymptomatic cases. -/
  δa : ℝ
  /-- Disease-induced mortality rate of intensive-care cases. -/
  δicu : ℝ

/-- Admissible parameters: `c_M, ε_M, θ_q, p ∈ (0, 1]`; `η_a, η_h ∈ (0, 1)`;
`q, r, f_1, f_2, θ_j ∈ [0, 1]` with `f_1 + f_2 ≤ 1`, so that the three progression fractions
`f_1`, `f_2` and `1 - f_1 - f_2` are nonnegative; and the sixteen rates `β`, `ψ_q`, `σ_u`, `σ_q`,
`α_u`, `φ_u`, `σ_a`, `ν_h`, `γ_u`, `γ_h`, `γ_a`, `γ_icu`, `δ_u`, `δ_h`, `δ_a`, `δ_icu` are
nonnegative. -/
structure Params.Admissible (P : Params) : Prop where
  maskCoverage : P.cM ∈ Set.Ioc 0 1
  maskEfficacy : P.εM ∈ Set.Ioc 0 1
  asymptomaticInfectiousness : P.ηa ∈ Set.Ioo 0 1
  isolatedInfectiousness : P.ηh ∈ Set.Ioo 0 1
  quarantineEfficacy : P.θq ∈ Set.Ioc 0 1
  infectionProbability : P.p ∈ Set.Ioc 0 1
  infectedTracedFraction : P.q ∈ Set.Icc 0 1
  isolatedProgressionFraction : P.r ∈ Set.Icc 0 1
  symptomaticFraction : P.f1 ∈ Set.Icc 0 1
  hospitalizedFraction : P.f2 ∈ Set.Icc 0 1
  progressionFractions : P.f1 + P.f2 ≤ 1
  residualSusceptibility : P.θj ∈ Set.Icc 0 1
  rates : ∀ v ∈ [P.β, P.ψq, P.σu, P.σq, P.αu, P.φu, P.σa, P.νh,
    P.γu, P.γh, P.γa, P.γicu, P.δu, P.δh, P.δa, P.δicu], 0 ≤ v

/-- The population available for mixing, `N - θ_q (E_q + I_h + I_icu)`. -/
noncomputable def mixingPopulation (P : Params) (x : State) : ℝ :=
  population x - P.θq * (x.Eq + x.Ih + x.Iicu)

/-- The force of infection
`λ = β (1 - ε_M c_M) (I_u + η_a I_a + η_h I_h) / (N - θ_q (E_q + I_h + I_icu))`, with the
convention `a / 0 = 0` when the mixing population in the denominator is `0`. -/
noncomputable def forceOfInfection (P : Params) (x : State) : ℝ :=
  P.β * (1 - P.εM * P.cM) * (x.Iu + P.ηa * x.Ia + P.ηh * x.Ih) /
    mixingPopulation P x

/-- The nine right-hand sides of Ngonghala et al. (2020), Eq. (2.1), with `λ` the force of
infection: `S_u' = -((1 - p) + (1 - q) p + q p) λ S_u + ψ_q S_q`,
`S_q' = (1 - p) λ S_u - (θ_j λ + ψ_q) S_q`, `E_u' = (1 - q) p λ S_u - (σ_u + α_u) E_u`,
`E_q' = q p λ S_u + α_u E_u + θ_j λ S_q - σ_q E_q`, `I_u' = f_1 σ_u E_u - (γ_u + φ_u + δ_u) I_u`,
`I_a' = (1 - f_1 - f_2) σ_u E_u + (1 - r) σ_q E_q - (γ_a + σ_a + δ_a) I_a`,
`I_h' = f_2 σ_u E_u + r σ_q E_q + φ_u I_u + σ_a I_a - (γ_h + ν_h + δ_h) I_h`,
`I_icu' = ν_h I_h - (γ_icu + δ_icu) I_icu` and `R' = γ_u I_u + γ_h I_h + γ_a I_a + γ_icu I_icu`. -/
noncomputable def field (P : Params) (x : State) : State :=
  let infection :=  forceOfInfection P x
  { Su := -((1 - P.p) + (1 - P.q) * P.p + P.q * P.p) * infection * x.Su + P.ψq * x.Sq
    Sq := (1 - P.p) * infection * x.Su - (P.θj * infection + P.ψq) * x.Sq
    Eu := (1 - P.q) * P.p * infection * x.Su - (P.σu + P.αu) * x.Eu
    Eq := P.q * P.p * infection * x.Su + P.αu * x.Eu + P.θj * infection * x.Sq - P.σq * x.Eq
    Iu := P.f1 * P.σu * x.Eu - (P.γu + P.φu + P.δu) * x.Iu
    Ia := (1 - P.f1 - P.f2) * P.σu * x.Eu + (1 - P.r) * P.σq * x.Eq -
      (P.γa + P.σa + P.δa) * x.Ia
    Ih := P.f2 * P.σu * x.Eu + P.r * P.σq * x.Eq + P.φu * x.Iu + P.σa * x.Ia -
      (P.γh + P.νh + P.δh) * x.Ih
    Iicu := P.νh * x.Ih - (P.γicu + P.δicu) * x.Iicu
    R := P.γu * x.Iu + P.γh * x.Ih + P.γa * x.Ia + P.γicu * x.Iicu }

/-- A nonnegative trajectory satisfying Eq. (2.1) on `[0, ∞)`, with population
`N(t) = population (x t)` and positive mixing population. Derivatives at `0` are taken within
`[0, ∞)`. The domain restriction excludes states where the displayed infection force is
undefined as an ordinary quotient. -/
structure IsSolution (P : Params) (x : ℝ → State) : Prop where
  nonnegative : ∀ t, 0 ≤ t → (x t).Nonnegative
  mixing_pos : ∀ t, 0 ≤ t → 0 < mixingPopulation P (x t)
  susceptible_u : ∀ t, 0 ≤ t →
    HasDerivWithinAt (fun s => (x s).Su) (field P (x t)).Su (Set.Ici 0) t
  susceptible_q : ∀ t, 0 ≤ t →
    HasDerivWithinAt (fun s => (x s).Sq) (field P (x t)).Sq (Set.Ici 0) t
  exposed_u : ∀ t, 0 ≤ t →
    HasDerivWithinAt (fun s => (x s).Eu) (field P (x t)).Eu (Set.Ici 0) t
  exposed_q : ∀ t, 0 ≤ t →
    HasDerivWithinAt (fun s => (x s).Eq) (field P (x t)).Eq (Set.Ici 0) t
  infectious_u : ∀ t, 0 ≤ t →
    HasDerivWithinAt (fun s => (x s).Iu) (field P (x t)).Iu (Set.Ici 0) t
  infectious_h : ∀ t, 0 ≤ t →
    HasDerivWithinAt (fun s => (x s).Ih) (field P (x t)).Ih (Set.Ici 0) t
  infectious_a : ∀ t, 0 ≤ t →
    HasDerivWithinAt (fun s => (x s).Ia) (field P (x t)).Ia (Set.Ici 0) t
  intensiveCare : ∀ t, 0 ≤ t →
    HasDerivWithinAt (fun s => (x s).Iicu) (field P (x t)).Iicu (Set.Ici 0) t
  recovered : ∀ t, 0 ≤ t →
    HasDerivWithinAt (fun s => (x s).R) (field P (x t)).R (Set.Ici 0) t

/-- The susceptible-only state `(S_u(0), 0, …, 0)`. -/
def diseaseFree (s0 : ℝ) : State :=
  ⟨s0, 0, 0, 0, 0, 0, 0, 0, 0⟩

/-- The quarantine–isolation model with face-mask use has a line of disease-free equilibria
`(S_u(0), 0, …, 0)`: for every parameter set `P : Params` (no admissibility inequalities on `P`
are needed along the disease-free line) and `S_u(0) > 0`, all nine rates vanish
there and the constant trajectory satisfies the nine equations. The model is `field` with
the population partition `population` and the force `forceOfInfection`; `IsSolution` specifies
the epidemiological domain and the differential equations. Fractions `q`, `r`, `f1`, `f2` lie
in `[0, 1]`, and `f1 + f2 ≤ 1` makes the complementary progression fraction nonnegative.
The positive mixing-domain restriction makes the displayed quotient meaningful; on this line
it reduces to `S_u(0) > 0`. No uniqueness or stability of equilibria is asserted.

Ngonghala et al. (2020) assume epidemiological admissibility inequalities on the parameters; the
more general statement for every parameter tuple `P` is derived here.

Source: C. N. Ngonghala, E. Iboi, S. Eikenberry, M. Scotch, C. R. MacIntyre, M. H. Bonds and
A. B. Gumel, "Mathematical assessment of the impact of non-pharmaceutical interventions on
curtailing the 2019 novel Coronavirus", Mathematical Biosciences 325 (2020), 108364,
Section 2, Eq. (2.1) and the force of infection, https://doi.org/10.1016/j.mbs.2020.108364. -/
public theorem diseaseFree_isSolution (P : Params)
    (s0 : ℝ) (hs0 : 0 < s0) :
    field P (diseaseFree s0) = diseaseFree 0 ∧ IsSolution P (fun _ => diseaseFree s0) := by
  have hforce : forceOfInfection P (diseaseFree s0) = 0 := by
    simp [forceOfInfection, diseaseFree]
  have hfield : field P (diseaseFree s0) = diseaseFree 0 := by
    simp only [field, hforce]
    simp [diseaseFree]
  have hsol : IsSolution P (fun _ => diseaseFree s0) :=
    { nonnegative := fun _ _ => by
        simp only [State.Nonnegative, diseaseFree]
        exact ⟨hs0.le, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩
      mixing_pos := fun _ _ => by
        simpa [mixingPopulation, population, diseaseFree] using hs0
      susceptible_u := fun t _ => by
        change HasDerivWithinAt (fun _ : ℝ => s0) (field P (diseaseFree s0)).Su
          (Set.Ici 0) t
        rw [hfield]
        exact hasDerivWithinAt_const t (Set.Ici 0) s0
      susceptible_q := fun t _ => by
        change HasDerivWithinAt (fun _ : ℝ => (0 : ℝ)) (field P (diseaseFree s0)).Sq
          (Set.Ici 0) t
        rw [hfield]
        exact hasDerivWithinAt_const t (Set.Ici 0) (0 : ℝ)
      exposed_u := fun t _ => by
        change HasDerivWithinAt (fun _ : ℝ => (0 : ℝ)) (field P (diseaseFree s0)).Eu
          (Set.Ici 0) t
        rw [hfield]
        exact hasDerivWithinAt_const t (Set.Ici 0) (0 : ℝ)
      exposed_q := fun t _ => by
        change HasDerivWithinAt (fun _ : ℝ => (0 : ℝ)) (field P (diseaseFree s0)).Eq
          (Set.Ici 0) t
        rw [hfield]
        exact hasDerivWithinAt_const t (Set.Ici 0) (0 : ℝ)
      infectious_u := fun t _ => by
        change HasDerivWithinAt (fun _ : ℝ => (0 : ℝ)) (field P (diseaseFree s0)).Iu
          (Set.Ici 0) t
        rw [hfield]
        exact hasDerivWithinAt_const t (Set.Ici 0) (0 : ℝ)
      infectious_h := fun t _ => by
        change HasDerivWithinAt (fun _ : ℝ => (0 : ℝ)) (field P (diseaseFree s0)).Ih
          (Set.Ici 0) t
        rw [hfield]
        exact hasDerivWithinAt_const t (Set.Ici 0) (0 : ℝ)
      infectious_a := fun t _ => by
        change HasDerivWithinAt (fun _ : ℝ => (0 : ℝ)) (field P (diseaseFree s0)).Ia
          (Set.Ici 0) t
        rw [hfield]
        exact hasDerivWithinAt_const t (Set.Ici 0) (0 : ℝ)
      intensiveCare := fun t _ => by
        change HasDerivWithinAt (fun _ : ℝ => (0 : ℝ)) (field P (diseaseFree s0)).Iicu
          (Set.Ici 0) t
        rw [hfield]
        exact hasDerivWithinAt_const t (Set.Ici 0) (0 : ℝ)
      recovered := fun t _ => by
        change HasDerivWithinAt (fun _ : ℝ => (0 : ℝ)) (field P (diseaseFree s0)).R
          (Set.Ici 0) t
        rw [hfield]
        exact hasDerivWithinAt_const t (Set.Ici 0) (0 : ℝ) }
  exact ⟨hfield, hsol⟩

end WantedExt.Biology.QuarantineIsolationFaceMaskWanted
