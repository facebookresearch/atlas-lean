/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import Mathlib.LinearAlgebra.Matrix.Notation
import MathlibExt.LinearAlgebra.Matrix.TriangularHurwitz
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-!
# The convex-incidence SEIQR model and its infected linearization

The coordinates are susceptible, exposed, infectious, quarantined and recovered, in that
order. The vector field uses the plus sign in Khan et al.'s Eq. (1). The minus sign in their
later endemic calculations describes a different field.
-/

@[expose] public section

namespace Domains.Biology.Epidemiology.ConvexIncidenceSEIQR

open Matrix
open MathlibExt.Biology.Epidemiology.NextGenerationMatrix

/-- The real parameters of the convex-incidence SEIQR model, with sign conditions recorded
separately in `Rates.Admissible`.

Source: Khan et al. (2021), [§2, Eq. (1)](https://doi.org/10.1016/j.rinp.2020.103703). -/
structure Rates where
  /-- Recruitment into the susceptible class. -/
  b : ℝ
  /-- Transmission coefficient. -/
  β : ℝ
  /-- Coefficient of the nonlinear incidence term. -/
  δ : ℝ
  /-- Natural death rate. -/
  μ : ℝ
  /-- Transfer rate from susceptible to recovered. -/
  η : ℝ
  /-- Progression rate from exposed to infectious. -/
  progression : ℝ
  /-- Recovery rate of infectious individuals. -/
  γ : ℝ
  /-- Disease-induced death rate of infectious individuals. -/
  ε : ℝ
  /-- Quarantine rate of infectious individuals. -/
  d₁ : ℝ
  /-- Quarantine rate of exposed individuals. -/
  d₂ : ℝ
  /-- Quarantine rate of susceptible individuals. -/
  d₃ : ℝ
  /-- Release rate from quarantine to recovered. -/
  τ : ℝ

namespace Rates

/-- The rate convention for the local stability statement: `b`, `β`, `δ` and `μ` are positive;
all other transfer and death rates are nonnegative.

Source: Khan et al. (2021), [§2, Eq. (1)](https://doi.org/10.1016/j.rinp.2020.103703), for the
model rates.

The complete sign convention, including permitting zero for the other rates, is this
formalization's convention. -/
structure Admissible (p : Rates) : Prop where
  /-- Recruitment is positive. -/
  b_pos : 0 < p.b
  /-- Transmission coefficient is positive. -/
  beta_pos : 0 < p.β
  /-- Nonlinear incidence coefficient is positive. -/
  delta_pos : 0 < p.δ
  /-- Natural mortality is positive. -/
  mu_pos : 0 < p.μ
  /-- The susceptible-to-recovered transfer rate is nonnegative. -/
  eta_nonneg : 0 ≤ p.η
  /-- Progression is nonnegative. -/
  lambda_nonneg : 0 ≤ p.progression
  /-- Recovery is nonnegative. -/
  gamma_nonneg : 0 ≤ p.γ
  /-- Disease mortality is nonnegative. -/
  epsilon_nonneg : 0 ≤ p.ε
  /-- Infectious quarantine is nonnegative. -/
  d₁_nonneg : 0 ≤ p.d₁
  /-- Exposed quarantine is nonnegative. -/
  d₂_nonneg : 0 ≤ p.d₂
  /-- Susceptible quarantine is nonnegative. -/
  d₃_nonneg : 0 ≤ p.d₃
  /-- Release from quarantine is nonnegative. -/
  tau_nonneg : 0 ≤ p.τ

/-- Linear exit rate `η + μ + d₃` from the susceptible class, excluding incidence.

Source: Khan et al. (2021), [§2, Eq. (1)](https://doi.org/10.1016/j.rinp.2020.103703). -/
def susceptibleExit (p : Rates) : ℝ := p.η + p.μ + p.d₃

/-- Exit rate `λ + μ + d₂` from the exposed class.

Source: Khan et al. (2021), [§2, Eq. (1)](https://doi.org/10.1016/j.rinp.2020.103703). -/
def exposedExit (p : Rates) : ℝ := p.progression + p.μ + p.d₂

/-- Exit rate `μ + ε + γ + d₁` from the infectious class.

Source: Khan et al. (2021), [§2, Eq. (1)](https://doi.org/10.1016/j.rinp.2020.103703). -/
def infectiousExit (p : Rates) : ℝ := p.μ + p.ε + p.γ + p.d₁

/-- The polynomial field of Eq. (1), in coordinates `(S,E,I,Q,R)`. With `f = βSI(1+δI)`,
its entries are `b − f − (η+μ+d₃)S`, `f − (λ+μ+d₂)E`, `λE − (μ+ε+γ+d₁)I`,
`d₃S + d₂E + d₁I − (μ+τ)Q`, and `ηS + τQ + γI − μR`.

Source: A. Khan et al., [*Stability analysis and optimal control of covid-19 with convex incidence rate in Khyber Pakhtunkhawa (Pakistan)*](https://doi.org/10.1016/j.rinp.2020.103703),
Results in Physics 20 (2021), §2, Eq. (1). -/
def field (p : Rates) (x : Fin 5 → ℝ) : Fin 5 → ℝ :=
  let incidence := p.β * x 0 * x 2 * (1 + p.δ * x 2)
  ![p.b - incidence - p.susceptibleExit * x 0,
    incidence - p.exposedExit * x 1,
    p.progression * x 1 - p.infectiousExit * x 2,
    p.d₃ * x 0 + p.d₂ * x 1 + p.d₁ * x 2 - (p.μ + p.τ) * x 3,
    p.η * x 0 + p.τ * x 3 + p.γ * x 2 - p.μ * x 4]

/-- The disease-free state `(S₀, 0, 0, Q₀, R₀)`, where `S₀ = b/(η+μ+d₃)`,
`Q₀ = d₃S₀/(μ+τ)`, and `R₀ = (ηS₀+τQ₀)/μ`. Division by zero is totalized to zero.

Source: Khan et al. (2021), [§2.1](https://doi.org/10.1016/j.rinp.2020.103703). -/
noncomputable def diseaseFree (p : Rates) : Fin 5 → ℝ :=
  let s := p.b / p.susceptibleExit
  let q := p.d₃ * s / (p.μ + p.τ)
  ![s, 0, 0, q, (p.η * s + p.τ * q) / p.μ]

/-- The new-infection matrix in the `(E,I)` coordinates has only one possibly nonzero
entry, `βS₀`, in row `E` and column `I`.

Source: Khan et al. (2021), [§2.1](https://doi.org/10.1016/j.rinp.2020.103703). -/
noncomputable def newInfectionMatrix (p : Rates) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, p.β * p.diseaseFree 0; 0, 0]

/-- The transfer matrix in coordinates `(E,I)`: exposed and infectious exit rates on the
 diagonal, `−λ` in row `I` and column `E`, and zero in row `E` and column `I`.

Source: Khan et al. (2021), [§2.1](https://doi.org/10.1016/j.rinp.2020.103703). -/
def transferMatrix (p : Rates) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![p.exposedExit, 0; -p.progression, p.infectiousExit]

/-- The basic reproduction number `ρ(F V⁻¹)` of the two infected compartments, using the
library's next-generation matrix definition. The reproduction-number interpretation uses an
invertible `V`; the Lean definition uses the library's totalized matrix inverse for all rates.

Source: Khan et al. (2021), [§2.1](https://doi.org/10.1016/j.rinp.2020.103703), for this model's
next-generation calculation. -/
noncomputable def R0 (p : Rates) : ℝ :=
  MathlibExt.Biology.Epidemiology.NextGenerationMatrix.R0 p.newInfectionMatrix p.transferMatrix

private theorem newInfectionMatrix_nonneg {p : Rates} (hp : p.Admissible) (i j : Fin 2) :
    0 ≤ p.newInfectionMatrix i j := by
  have hb := hp.b_pos.le
  have hβ := hp.beta_pos.le
  have hμ := hp.mu_pos.le
  have hη := hp.eta_nonneg
  have hd := hp.d₃_nonneg
  have h : 0 ≤ p.β * (p.b / p.susceptibleExit) := by
    unfold susceptibleExit
    positivity
  fin_cases i <;> fin_cases j <;> simp [newInfectionMatrix, diseaseFree, h]

private theorem transferMatrix_isNonsingularMMatrix {p : Rates} (hp : p.Admissible) :
    p.transferMatrix.IsNonsingularMMatrix := by
  have hprog := hp.lambda_nonneg
  have hμ := hp.mu_pos
  have hd₂ := hp.d₂_nonneg
  have hd₁ := hp.d₁_nonneg
  have hε := hp.epsilon_nonneg
  have hγ := hp.gamma_nonneg
  have he : 0 < p.exposedExit := by
    unfold exposedExit
    positivity
  have hi : 0 < p.infectiousExit := by
    unfold infectiousExit
    positivity
  refine ⟨?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [transferMatrix]
  · have htri : (-p.transferMatrix).IsLowerTriangular := by
      intro i j hij
      change i < j at hij
      fin_cases i <;> fin_cases j <;> simp_all [transferMatrix]
    apply htri.isHurwitz_iff.mpr
    intro i
    fin_cases i
    · simpa [transferMatrix] using he
    · simpa [transferMatrix] using hi

/-- The infected linearization `F − V` is Hurwitz exactly when the reproduction number
is less than one, for admissible rates. This spectral threshold is derived here by applying
`NextGenerationMatrix.isHurwitz_sub_iff_R0_lt_one` to the matrices of §2.1. -/
theorem infectedBlock_isHurwitz_iff {p : Rates} (hp : p.Admissible) :
    (p.newInfectionMatrix - p.transferMatrix).IsHurwitz ↔ p.R0 < 1 :=
  isHurwitz_sub_iff_R0_lt_one (newInfectionMatrix_nonneg hp)
    (transferMatrix_isNonsingularMMatrix hp)

/-- The infected linearization `F − V` has an eigenvalue with positive real part exactly when
the reproduction number exceeds one, for admissible rates. This spectral threshold is derived
here by applying `NextGenerationMatrix.exists_re_pos_iff_one_lt_R0` to the matrices of §2.1. -/
theorem infectedBlock_exists_re_pos_iff {p : Rates} (hp : p.Admissible) :
    (∃ z ∈ spectrum ℂ ((p.newInfectionMatrix - p.transferMatrix).map (algebraMap ℝ ℂ)),
      0 < z.re) ↔ 1 < p.R0 :=
  exists_re_pos_iff_one_lt_R0 (newInfectionMatrix_nonneg hp)
    (transferMatrix_isNonsingularMMatrix hp)

end Rates

end Domains.Biology.Epidemiology.ConvexIncidenceSEIQR
