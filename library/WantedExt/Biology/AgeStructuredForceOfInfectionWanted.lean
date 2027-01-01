/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.NextGenerationMatrix

/-!
# Age-structured force of infection and next-generation matrix

An age-structured epidemic transmission model separates social mixing (`contacts`) from
biological susceptibility, transmissibility and infectious duration. Its next-generation
matrix records the expected infections in each recipient age group caused by one infective in
each source age group.
-/

@[expose] public section

open Matrix
open scoped BigOperators

namespace WantedExt.Biology.AgeStructuredForceOfInfectionWanted

open MathlibExt.Biology.Epidemiology.NextGenerationMatrix

/-- Parameters of an age-structured epidemic transmission model. The rows of `contacts` index
the age group making contacts and the columns index the age group contacted. -/
structure Model (ι : Type*) where
  /-- Population size in each age group. -/
  population : ι → ℝ
  /-- Epidemiologically relevant contacts per individual and unit time. -/
  contacts : Matrix ι ι ℝ
  /-- Relative susceptibility of each recipient age group. -/
  susceptibility : ι → ℝ
  /-- Transmissibility parameter, interpreted by the cited models as transmission probability per
  contact at unit susceptibility. -/
  transmissibility : ℝ
  /-- Expected infectious duration in each source age group. -/
  infectiousDuration : ι → ℝ

namespace Model

/-- Replace the per-contact transmissibility while retaining the other model parameters. -/
def withTransmissibility {ι : Type*} (m : Model ι) (q : ℝ) : Model ι :=
  { m with transmissibility := q }

/-- Replace the contact matrix while retaining the other model parameters. -/
def withContacts {ι : Type*} (m : Model ι) (contacts : Matrix ι ι ℝ) : Model ι :=
  { m with contacts := contacts }

end Model

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Force of infection on one susceptible in age group `i`, from infectious counts `I`. -/
noncomputable def forceOfInfection (m : Model ι) (I : ι → ℝ) (i : ι) : ℝ :=
  m.transmissibility * m.susceptibility i *
    ∑ j, m.contacts i j * I j / m.population j

/-- Rate of new infections in age group `i` when `S i` members remain susceptible. -/
noncomputable def newInfectionRate (m : Model ι) (S I : ι → ℝ) (i : ι) : ℝ :=
  S i * forceOfInfection m I i

/-- Linearized new-infection matrix at susceptible profile `S`. Rows index newly infected
recipient groups and columns index infectious source groups. -/
noncomputable def infectionMatrix (m : Model ι) (S : ι → ℝ) : Matrix ι ι ℝ :=
  fun i j => m.transmissibility * m.susceptibility i * m.contacts i j * S i /
    m.population j

/-- Removal matrix: an infective in group `i` leaves infection at rate
`1 / infectiousDuration i`. -/
noncomputable def transitionMatrix (m : Model ι) : Matrix ι ι ℝ :=
  diagonal fun i => (m.infectiousDuration i)⁻¹

/-- Next-generation matrix at susceptible profile `S`. -/
noncomputable def nextGenerationMatrix (m : Model ι) (S : ι → ℝ) : Matrix ι ι ℝ :=
  infectionMatrix m S * (transitionMatrix m)⁻¹

/-- Reproduction number at susceptible profile `S`. -/
noncomputable def reproductionNumber (m : Model ι) (S : ι → ℝ) : ℝ :=
  R0 (infectionMatrix m S) (transitionMatrix m)

/-- Laplace-transformed next-generation matrix at calendar-time growth rate `r`. For
exponentially distributed infectious durations, its entries discount transmission by
`1 / (1 + r * infectiousDuration j)` in source group `j`. -/
noncomputable def laplaceNextGenerationMatrix (m : Model ι) (S : ι → ℝ) (r : ℝ) :
    Matrix ι ι ℝ :=
  infectionMatrix m S * (transitionMatrix m + r • 1)⁻¹

/-- Contact matrix acting from infectious source groups to susceptible recipient groups, after
scaling recipient row `i` by the susceptible fraction `S i / population i`. -/
noncomputable def contactProfileMatrix (m : Model ι) (S : ι → ℝ) (contacts : Matrix ι ι ℝ) :
    Matrix ι ι ℝ :=
  fun i j => contacts j i * (S i / m.population i)

/-- New-infection matrix for an SEIR realization, in coordinates `exposed ⊕ infectious`.
New infections enter the exposed group; only infectious groups transmit. -/
noncomputable def seirInfectionMatrix (m : Model ι) (S : ι → ℝ) :
    Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  fun row col => match row, col with
    | Sum.inl i, Sum.inr j =>
        m.transmissibility * m.susceptibility i * m.contacts i j * S i / m.population j
    | _, _ => 0

/-- Transition matrix for an SEIR realization. `latentRate i` is the rate at which exposed
members of group `i` become infectious. -/
noncomputable def seirTransitionMatrix (m : Model ι) (latentRate : ι → ℝ) :
    Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  fun row col => match row, col with
    | Sum.inl i, Sum.inl j => if i = j then latentRate i else 0
    | Sum.inr i, Sum.inl j => if i = j then -(latentRate i) else 0
    | Sum.inr i, Sum.inr j => if i = j then (m.infectiousDuration i)⁻¹ else 0
    | Sum.inl _, Sum.inr _ => 0

/-- A nonnegative matrix is irreducible when every ordered pair of indices is connected by a
positive entry of some positive power. -/
def IsIrreducible (K : Matrix ι ι ℝ) : Prop :=
  (∀ i j, 0 ≤ K i j) ∧ ∀ i j, ∃ n : ℕ, 0 < n ∧ 0 < (K ^ n) i j

/-- **Age-structured force of infection and next-generation matrix.** Let a nonempty finite set
of age groups have positive population sizes `N`, nonnegative contact rates and susceptibilities,
positive transmissibility parameter `q`, and positive mean infectious durations `D`. Assume
reciprocal contacts, `N i * c i j = N j * c j i`.

For infectious counts `I`, the force of infection on group `i` is
`q σᵢ ∑ j, cᵢⱼ Iⱼ / Nⱼ`, and new infections occur at that force times `S i`. At full
susceptibility, the next-generation entry is
`K i j = q σᵢ cᵢⱼ (Nᵢ / Nⱼ) Dⱼ = q σᵢ cⱼᵢ Dⱼ`; its spectral radius is the basic reproduction
number. The linearized infected subsystem is Hurwitz exactly below one, both in the direct
infectious-compartment realization and after adding positive-rate nontransmitting latent stages.
A susceptible fraction scales the corresponding recipient row, so immunity `π i` scales row `i`
by `1 - π i`.

The result also records the source's consequences: transmissibility and nonnegative scaling of
the contact matrix scale the reproduction number linearly; transmissibility can be calibrated
from a target value; with common susceptibility and infectious duration, `K` is similar to the
contact matrix times `q σ D`, and the ratio under two reciprocal contact matrices depends only on
the corresponding contact-profile matrices. An irreducible `K` has a strictly positive Perron
mode. With common infectious duration this same mode gives the dominant calendar-time growth
rate. With group-specific durations, a dominant mode of `F - V` induces a positive unit mode of
the Laplace-transformed next-generation matrix at that growth rate. Positive latent rates do not
change the reproduction number at any susceptible profile.

Sources:
* M. Baguelin et al., *Assessing optimal target populations for influenza vaccination
  programmes*, PLoS Medicine 10 (2013), e1001527, Methods, Eqs. (3)--(4). Their symmetric
  per-pair contacts are equivalently rescaled here to Eames's per-capita contact convention.
* K. T. Eames et al., *Measured dynamic social contact patterns explain the spread of H1N1v
  influenza*, PLoS Computational Biology 8 (2012), e1002425, Methods, "Dynamic Disease Model".
* P. van den Driessche and J. Watmough, *Reproduction numbers and sub-threshold endemic
  equilibria for compartmental models of disease transmission*, Mathematical Biosciences 180
  (2002), 29--48, Eq. (4) and the proof of Theorem 2 (pp. 33--34).
* L. Di Domenico et al., *Impact of lockdown on COVID-19 epidemic in Île-de-France and possible
  exit strategies*, BMC Medicine 18 (2020), 240, Methods, "Mixing" and "Compartmental model and
  transmission", and Results, "Reproduction number, start of the epidemic, population infected".
-/
public theorem_wanted ageStructured_forceOfInfection_and_nextGenerationMatrix
    [Nonempty ι] (m : Model ι)
    (hN : ∀ i, 0 < m.population i)
    (hc : ∀ i j, 0 ≤ m.contacts i j)
    (hσ : ∀ i, 0 ≤ m.susceptibility i)
    (hq : 0 < m.transmissibility)
    (hD : ∀ i, 0 < m.infectiousDuration i)
    (hreciprocal : ∀ i j,
      m.population i * m.contacts i j = m.population j * m.contacts j i) :
    let N := m.population
    let F := infectionMatrix m N
    let V := transitionMatrix m
    let K := nextGenerationMatrix m N
    let R₀ := reproductionNumber m N
    (∀ (S I : ι → ℝ) i,
      (infectionMatrix m S *ᵥ I) i = newInfectionRate m S I i) ∧
    (∀ i j, K i j = m.transmissibility * m.susceptibility i * m.contacts i j *
        (N i / N j) * m.infectiousDuration j ∧
      K i j = m.transmissibility * m.susceptibility i * m.contacts j i *
        m.infectiousDuration j) ∧
    R₀ = (spectralRadius ℂ (K.map (algebraMap ℝ ℂ))).toReal ∧
    ((F - V).IsHurwitz ↔ R₀ < 1) ∧
    (∀ (S : ι → ℝ), (∀ i, 0 ≤ S i ∧ S i ≤ N i) → ∀ i j,
      nextGenerationMatrix m S i j = S i / N i * K i j) ∧
    (∀ (π : ι → ℝ), (∀ i, π i ∈ Set.Icc (0 : ℝ) 1) → ∀ i j,
      nextGenerationMatrix m (fun k => N k * (1 - π k)) i j = (1 - π i) * K i j) ∧
    reproductionNumber m N = m.transmissibility *
      reproductionNumber (m.withTransmissibility 1) N ∧
    (∀ r : ℝ, 0 ≤ r → 0 < reproductionNumber (m.withTransmissibility 1) N →
      reproductionNumber
        (m.withTransmissibility (r / reproductionNumber (m.withTransmissibility 1) N)) N = r) ∧
    (∀ σ D : ℝ, (∀ i, m.susceptibility i = σ) →
      (∀ i, m.infectiousDuration i = D) →
      K = (m.transmissibility * σ * D) •
        (diagonal N * m.contacts * diagonal fun i => (N i)⁻¹) ∧
      R₀ = m.transmissibility * σ * D *
        (spectralRadius ℂ (m.contacts.map (algebraMap ℝ ℂ))).toReal) ∧
    (IsIrreducible K → ∃ v : ι → ℝ, (∀ i, 0 < v i) ∧ K *ᵥ v = R₀ • v) ∧
    (∀ D : ℝ, (∀ i, m.infectiousDuration i = D) → IsIrreducible K →
      ∃ v : ι → ℝ, (∀ i, 0 < v i) ∧ K *ᵥ v = R₀ • v ∧
        (F - V) *ᵥ v = ((R₀ - 1) / D) • v ∧
        ∀ μ ∈ spectrum ℂ ((F - V).map (algebraMap ℝ ℂ)), μ.re ≤ (R₀ - 1) / D) ∧
    (IsIrreducible K →
      ∃ r : ℝ, ∃ u w : ι → ℝ,
        (∀ i, 0 < u i) ∧ (∀ i, 0 < w i) ∧
        (F - V) *ᵥ u = r • u ∧
        (∀ μ ∈ spectrum ℂ ((F - V).map (algebraMap ℝ ℂ)), μ.re ≤ r) ∧
        laplaceNextGenerationMatrix m N r *ᵥ w = w ∧ w = F *ᵥ u) ∧
    (∀ latentRate : ι → ℝ, (∀ i, 0 < latentRate i) →
      (∀ S : ι → ℝ,
        R0 (seirInfectionMatrix m S) (seirTransitionMatrix m latentRate) =
          reproductionNumber m S) ∧
      ((seirInfectionMatrix m N - seirTransitionMatrix m latentRate).IsHurwitz ↔ R₀ < 1)) ∧
    (∀ (S : ι → ℝ) (c : Matrix ι ι ℝ) (t : ℝ), 0 ≤ t →
      reproductionNumber (m.withContacts (t • c)) S =
        t * reproductionNumber (m.withContacts c) S) ∧
    (∀ (S : ι → ℝ) (c₁ c₂ : Matrix ι ι ℝ),
      reproductionNumber (m.withContacts c₂) S ≠ 0 →
      reproductionNumber (m.withContacts c₁) S /
          reproductionNumber (m.withContacts c₂) S =
        reproductionNumber ((m.withContacts c₁).withTransmissibility 1) S /
          reproductionNumber ((m.withContacts c₂).withTransmissibility 1) S) ∧
    (∀ σ D : ℝ, (∀ i, m.susceptibility i = σ) →
      (∀ i, m.infectiousDuration i = D) →
      ∀ (S : ι → ℝ) (c₁ c₂ : Matrix ι ι ℝ),
        (∀ i j, N i * c₁ i j = N j * c₁ j i) →
        (∀ i j, N i * c₂ i j = N j * c₂ j i) →
        reproductionNumber (m.withContacts c₂) S ≠ 0 →
        reproductionNumber (m.withContacts c₁) S /
            reproductionNumber (m.withContacts c₂) S =
          (spectralRadius ℂ ((contactProfileMatrix m S c₁).map (algebraMap ℝ ℂ))).toReal /
            (spectralRadius ℂ ((contactProfileMatrix m S c₂).map (algebraMap ℝ ℂ))).toReal)

end WantedExt.Biology.AgeStructuredForceOfInfectionWanted
