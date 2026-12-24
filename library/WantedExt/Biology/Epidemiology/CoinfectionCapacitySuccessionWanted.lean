/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.Calculus.Jacobian
public import MathlibExt.LinearAlgebra.Matrix.MMatrix

/-!
# Equilibrium succession in a density-dependent coinfection model

Andersson, Ghersheen, Kozlov, Tkachev and Wennergren study susceptible hosts `S`, hosts infected
only by strain 1 or 2 (`I₁`, `I₂`), and coinfected hosts `I₁₂`. Carrying capacity `K` controls the
Ricker-type density dependence in continuous time. The theorem below states the locally stable
branch members established by the source's Corollaries 3 and 6 as `K` increases; it does not claim
that no other stable equilibrium exists.

The source defines local stability spectrally: every characteristic root of the Jacobian has
negative real part. Here this is `Matrix.IsHurwitz`. At the threshold values the displayed
branches coincide, but no strict Hurwitz conclusion is made there. In Theorem 1 the final bound is
printed once as `K > K₃`; Corollary 6 and all formulas give `K > K₂`, as stated below and on the
Atlas page.

Source: J. Andersson, S. Ghersheen, V. Kozlov, V. G. Tkachev and U. Wennergren, *Effect of density
dependence on coinfection dynamics*, Analysis and Mathematical Physics 11 (2021), 127,
<https://doi.org/10.1007/s13324-021-00570-9>, Eqs. (1)–(13), (22), Proposition 1, Theorem 1,
Corollaries 3 and 6.
-/

@[expose] public section

open Set
open scoped Matrix

namespace WantedExt.Biology.Epidemiology.CoinfectionCapacitySuccessionWanted

/-- Fixed parameters of the density-dependent two-strain coinfection model. Carrying capacity is
kept separate because the theorem varies it while holding these parameters fixed. -/
structure Params where
  /-- Intrinsic rate of natural increase of the susceptible hosts. -/
  r : ℝ
  /-- Transmission rate of strain 1. -/
  α₁ : ℝ
  /-- Transmission rate of strain 2. -/
  α₂ : ℝ
  /-- Simultaneous transmission rate of both strains from coinfected hosts. -/
  α₃ : ℝ
  /-- Total recovery-plus-death removal rate from the strain-1 infected class. -/
  μ₁ : ℝ
  /-- Total recovery-plus-death removal rate from the strain-2 infected class. -/
  μ₂ : ℝ
  /-- Total recovery-plus-death removal rate from the coinfected class. -/
  μ₃ : ℝ
  /-- Rate at which strain-1 infected hosts acquire strain 2 and become coinfected. -/
  γ₁ : ℝ
  /-- Rate at which strain-2 infected hosts acquire strain 1 and become coinfected. -/
  γ₂ : ℝ
  /-- Rate at which strain-1 infected hosts acquire infection from coinfected hosts. -/
  η₁ : ℝ
  /-- Rate at which strain-2 infected hosts acquire infection from coinfected hosts. -/
  η₂ : ℝ

/-- Transmission rates `(α₁, α₂, α₃)` of primary strain 1, primary strain 2 and coinfection. -/
def Params.transmission (p : Params) : Fin 3 → ℝ := ![p.α₁, p.α₂, p.α₃]

/-- Removal rates `(μ₁, μ₂, μ₃)` of the three infected classes. -/
def Params.removal (p : Params) : Fin 3 → ℝ := ![p.μ₁, p.μ₂, p.μ₃]

/-- Critical susceptible densities `σᵢ = μᵢ / αᵢ`. -/
noncomputable def Params.sigma (p : Params) (i : Fin 3) : ℝ :=
  p.removal i / p.transmission i

/-- Nondegeneracy determinant `Δα = η₁ α₂ - η₂ α₁`. -/
noncomputable def Params.deltaAlpha (p : Params) : ℝ := p.η₁ * p.α₂ - p.η₂ * p.α₁

/-- The standing assumptions of the source: `0 < r`; `0 < αᵢ` and `0 < μᵢ`;
`0 ≤ γ₁, γ₂`; `0 < η₁, η₂`; `σ₁ < σ₂ < σ₃`; and `Δα ≠ 0`. -/
def Params.Admissible (p : Params) : Prop :=
  0 < p.r ∧ (∀ i, 0 < p.transmission i) ∧ (∀ i, 0 < p.removal i) ∧
    0 ≤ p.γ₁ ∧ 0 ≤ p.γ₂ ∧ 0 < p.η₁ ∧ 0 < p.η₂ ∧
    p.sigma 0 < p.sigma 1 ∧ p.sigma 1 < p.sigma 2 ∧ p.deltaAlpha ≠ 0

/-- The state `(S, I₁, I₂, I₁₂)`. -/
abbrev State := Fin 4 → ℝ

/-- The vector field of Eq. (3), at carrying capacity `K`. -/
noncomputable def Params.field (p : Params) (K : ℝ) (x : State) : State :=
  ![(p.r * (1 - x 0 / K) - p.α₁ * x 1 - p.α₂ * x 2 - p.α₃ * x 3) * x 0,
    (p.α₁ * x 0 - p.η₁ * x 3 - p.γ₁ * x 2 - p.μ₁) * x 1,
    (p.α₂ * x 0 - p.η₂ * x 3 - p.γ₂ * x 1 - p.μ₂) * x 2,
    (p.α₃ * x 0 + p.η₁ * x 1 + p.η₂ * x 2 - p.μ₃) * x 3 +
      (p.γ₁ + p.γ₂) * x 1 * x 2]

/-- The Jacobian matrix of the four-compartment field. -/
noncomputable def Params.jacobian (p : Params) (K : ℝ) (x : State) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  MetaMathlibExt.jacobianMatrix (p.field K) x

/-- A nonnegative equilibrium with a Hurwitz Jacobian, exactly the source's “locally stable
nonnegative equilibrium point”. -/
def Params.IsStableNonnegativeEquilibrium (p : Params) (K : ℝ) (x : State) : Prop :=
  (∀ i, 0 ≤ x i) ∧ p.field K x = 0 ∧ (p.jacobian K x).IsHurwitz

/-- All locally stable nonnegative equilibria at carrying capacity `K`. -/
def Params.stableEquilibria (p : Params) (K : ℝ) : Set State :=
  {x | p.IsStableNonnegativeEquilibrium K x}

/-- The single-infected-class reduction on `(S, Iᵢ)`. -/
noncomputable def Params.singleField (p : Params) (K : ℝ) (i : Fin 3)
    (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![(p.r * (1 - x 0 / K) - p.transmission i * x 1) * x 0,
    p.transmission i * (x 0 - p.sigma i) * x 1]

/-- The Jacobian of the single-infected-class reduction. -/
noncomputable def Params.singleJacobian (p : Params) (K : ℝ) (i : Fin 3)
    (x : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  MetaMathlibExt.jacobianMatrix (p.singleField K i) x

/-- All nonnegative Hurwitz equilibria of the single-infected-class reduction. -/
def Params.singleStableEquilibria (p : Params) (K : ℝ) (i : Fin 3) : Set (Fin 2 → ℝ) :=
  {x | (∀ j, 0 ≤ x j) ∧ p.singleField K i x = 0 ∧ (p.singleJacobian K i x).IsHurwitz}

/-- The single-class reproduction number `R₀(Iᵢ) = K / σᵢ`. -/
noncomputable def Params.singleReproductionNumber (p : Params) (K : ℝ) (i : Fin 3) : ℝ :=
  K / p.sigma i

/-- The disease-free state of a single-infected-class reduction. -/
def singleDiseaseFree (K : ℝ) : Fin 2 → ℝ := ![K, 0]

/-- The endemic state `(σᵢ, (r / αᵢ)(1 - σᵢ/K))` of a single-class reduction. -/
noncomputable def Params.singleEndemic (p : Params) (K : ℝ) (i : Fin 3) : Fin 2 → ℝ :=
  ![p.sigma i, p.r / p.transmission i * (1 - p.sigma i / K)]

/-- `A₁ = α₁ α₃ (σ₃ - σ₁) / r`. -/
noncomputable def Params.A1 (p : Params) : ℝ :=
  p.α₁ * p.α₃ * (p.sigma 2 - p.sigma 0) / p.r

/-- `A₂ = α₂ α₃ (σ₃ - σ₂) / r`. -/
noncomputable def Params.A2 (p : Params) : ℝ :=
  p.α₂ * p.α₃ * (p.sigma 2 - p.sigma 1) / p.r

/-- The normalized coinfection rate `η₁* = η₁ / A₁`. -/
noncomputable def Params.eta1Star (p : Params) : ℝ := p.η₁ / p.A1

/-- The normalized coinfection rate `η₂* = η₂ / A₂`. -/
noncomputable def Params.eta2Star (p : Params) : ℝ := p.η₂ / p.A2

/-- First branch threshold `K₁ = σ₁ η₁* / (η₁* - 1)`. -/
noncomputable def Params.K1 (p : Params) : ℝ :=
  p.sigma 0 * p.eta1Star / (p.eta1Star - 1)

/-- Second branch threshold `K₂ = (σ₃ / σ₁) K₁`. -/
noncomputable def Params.K2 (p : Params) : ℝ := p.sigma 2 / p.sigma 0 * p.K1

/-- The disease-free equilibrium `G₀₀₀ = (K, 0, 0, 0)`. -/
def G000 (K : ℝ) : State := ![K, 0, 0, 0]

/-- The strain-1-only equilibrium
`G₁₀₀ = (σ₁, (r / α₁)(1 - σ₁ / K), 0, 0)`. -/
noncomputable def Params.G100 (p : Params) (K : ℝ) : State :=
  ![p.sigma 0, p.r / p.α₁ * (1 - p.sigma 0 / K), 0, 0]

/-- The strain-1/coinfection equilibrium
`G₁₀₁ = (σ₁ K / K₁, (μ₃ / η₁)(1 - K / K₂), 0, (μ₁ / η₁)(K / K₁ - 1))`,
Eq. (32). -/
noncomputable def Params.G101 (p : Params) (K : ℝ) : State :=
  ![p.sigma 0 * K / p.K1,
    p.μ₃ / p.η₁ * (1 - K / p.K2),
    0,
    p.μ₁ / p.η₁ * (K / p.K1 - 1)]

/-- The coinfection-only equilibrium
`G₀₀₁ = (σ₃, 0, 0, (r / α₃)(1 - σ₃ / K))`. Equation (31) prints `r / α₂`; the
field equation and Proposition 6 give `r / α₃`, used here. -/
noncomputable def Params.G001 (p : Params) (K : ℝ) : State :=
  ![p.sigma 2, 0, 0, p.r / p.α₃ * (1 - p.sigma 2 / K)]

/-- **Equilibrium succession with carrying capacity.** For admissible fixed rates:

* in each primary single-infected-class reduction (`i = 0, 1`), the reproduction number
  `K / σᵢ` is the threshold: below one the disease-free state is the unique nonnegative Hurwitz
  equilibrium, and above one the displayed endemic state is;
* if `0 < η₁* < max 1 η₂*`, the source identifies stable members of two equilibrium branches;
  this statement does not exclude additional stable equilibria (the source's Theorem 1 claims
  uniqueness, but by its Proposition 5 the strain-2-only equilibrium `G₀₁₀` is also stable when
  `γ₁ > A₃`);
* for `η₁* < 1`, `G₀₀₀` is stable below `σ₁` and `G₁₀₀` above it, and they coincide at `σ₁`;
* for `1 < η₁* < η₂*`, `σ₁ < K₁ < K₂`, and `G₀₀₀`, `G₁₀₀`, `G₁₀₁`, and `G₀₀₁` are stable on
  the successive open intervals cut out by `σ₁`, `K₁`, and `K₂`, with the displayed equilibria
  coinciding at each threshold.

Source: Andersson et al. (2021), Proposition 1 and Corollaries 3 and 6. -/
theorem_wanted equilibrium_succession (p : Params) (hp : p.Admissible) :
    (∀ i : Fin 3, i ≠ 2 → ∀ K > 0,
      (p.singleReproductionNumber K i < 1 →
        p.singleStableEquilibria K i = {singleDiseaseFree K}) ∧
      (1 < p.singleReproductionNumber K i →
        p.singleStableEquilibria K i = {p.singleEndemic K i})) ∧
    (0 < p.eta1Star → p.eta1Star < max 1 p.eta2Star →
      (p.eta1Star < 1 →
        G000 (p.sigma 0) = p.G100 (p.sigma 0) ∧
        ∀ K > 0,
          (K < p.sigma 0 → G000 K ∈ p.stableEquilibria K) ∧
          (p.sigma 0 < K → p.G100 K ∈ p.stableEquilibria K)) ∧
      (1 < p.eta1Star ∧ p.eta1Star < p.eta2Star →
        p.sigma 0 < p.K1 ∧ p.K1 < p.K2 ∧
        G000 (p.sigma 0) = p.G100 (p.sigma 0) ∧
        p.G100 p.K1 = p.G101 p.K1 ∧ p.G101 p.K2 = p.G001 p.K2 ∧
        ∀ K > 0,
          (K < p.sigma 0 → G000 K ∈ p.stableEquilibria K) ∧
          (p.sigma 0 < K → K < p.K1 → p.G100 K ∈ p.stableEquilibria K) ∧
          (p.K1 < K → K < p.K2 → p.G101 K ∈ p.stableEquilibria K) ∧
          (p.K2 < K → p.G001 K ∈ p.stableEquilibria K)))

end WantedExt.Biology.Epidemiology.CoinfectionCapacitySuccessionWanted
