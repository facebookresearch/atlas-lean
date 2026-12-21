/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Analysis.Calculus.Deriv.Basic

open scoped BigOperators

namespace MathlibExt.Biology.Epidemiology.SIRVaccination

/-- The SIR vector field with infection-blocking newborn coverage `w` and disease-blocking
newborn coverage `a`. Coordinates are ordered `(S, I_s, I_a, V, R)`. All coordinates describe
population fractions; physical states are nonnegative and have sum one. The vector field
is specified on the ambient real space, and preserves total population one when `μ = ν`.

Source: Althouse BM and Scarpino SV, "Asymptomatic transmission and the resurgence of
Bordetella pertussis" (2015), Methods, "The model", Equations (1)–(5),
https://doi.org/10.1186/s12916-015-0382-8 (PMCID PMC4482312).

The infection-free state and reproduction-number identities are auxiliary properties
derived from these equations by the next-generation method in the ATLAS Expansion.
Their positive-denominator hypotheses are separate from the definition of the vector
field, so zero birth, death, recovery, or waning rates are allowed in the model.
The infected ordering is `(I_s, I_a)`; infections of `V` contribute to `I_a`, including
the vaccinated contribution omitted by Equation (28) of the source's Additional file 1.

The nonlinear threshold additionally uses the source's positive birth/death convention
(`μ = ν = 1/75` per year), stated here as `0 < ν`. Below one, the infection-free equilibrium
is Lyapunov stable on every finite forward solution segment and nearby initial states
admit solutions on all nonnegative times converging to it. Above one, arbitrarily close
initial states admit finite solution segments reaching a fixed positive distance from it.
These stability claims use the ambient space with its sup norm. -/
def_wanted sirVaccinationModel (μ ν β γ_s γ_a ω w a σ : ℝ)
    (hμν : μ = ν) (hν : 0 ≤ ν) (hβ : 0 ≤ β)
    (hγ_s : 0 ≤ γ_s) (hγ_a : 0 ≤ γ_a) (hω : 0 ≤ ω)
    (hw : 0 ≤ w) (ha : 0 ≤ a) (hwa : w + a ≤ 1)
    (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1) :
    let S₀ := 1 - a - ν * w / (ω + ν)
    let R₀ := ν * w / (ω + ν)
    let F : Matrix (Fin 2) (Fin 2) ℝ :=
      !![β * σ * S₀, β * σ * S₀;
         β * ((1 - σ) * S₀ + a), β * ((1 - σ) * S₀ + a)]
    let T : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![γ_s + ν, γ_a + ν]
    { f : (Fin 5 → ℝ) → Fin 5 → ℝ //
      (∀ x : Fin 5 → ℝ,
        f x = ![
          μ * (1 - w - a) - β * (x 1 + x 2) * x 0 + ω * x 4 - ν * x 0,
          β * σ * (x 1 + x 2) * x 0 - (γ_s + ν) * x 1,
          β * (1 - σ) * (x 1 + x 2) * x 0 + β * (x 1 + x 2) * x 3 -
            (γ_a + ν) * x 2,
          μ * a - β * (x 1 + x 2) * x 3 - ν * x 3,
          μ * w + γ_s * x 1 + γ_a * x 2 - ω * x 4 - ν * x 4]) ∧
      (∀ x : Fin 5 → ℝ, (∑ i, x i) = 1 → (∑ i, f x i) = 0) ∧
      (∀ (hων : 0 < ω + ν) (hγ_sν : 0 < γ_s + ν) (hγ_aν : 0 < γ_a + ν),
        f ![S₀, 0, 0, a, R₀] = 0 ∧
        NextGenerationMatrix.R0 F T =
          β * (σ * S₀ / (γ_s + ν) + ((1 - σ) * S₀ + a) / (γ_a + ν)) ∧
        (γ_s = γ_a → NextGenerationMatrix.R0 F T =
          β / (γ_s + ν) * (1 - ν * w / (ω + ν))) ∧
        (∀ (hνpos : 0 < ν),
          let xstar : Fin 5 → ℝ := ![S₀, 0, 0, a, R₀]
          (NextGenerationMatrix.R0 F T < 1 →
            (∀ ε > 0, ∃ δ > 0, ∀ (Tend : ℝ), 0 ≤ Tend →
              ∀ x : ℝ → Fin 5 → ℝ, ‖x 0 - xstar‖ < δ →
                (∀ t ∈ Set.Icc 0 Tend, HasDerivAt x (f (x t)) t) →
                ∀ t ∈ Set.Icc 0 Tend, ‖x t - xstar‖ < ε) ∧
            (∃ δ > 0, ∀ x₀ : Fin 5 → ℝ, ‖x₀ - xstar‖ < δ →
              ∃ x : ℝ → Fin 5 → ℝ, x 0 = x₀ ∧
                (∀ t : ℝ, 0 ≤ t → HasDerivAt x (f (x t)) t) ∧
                Filter.Tendsto x Filter.atTop (nhds xstar))) ∧
          (1 < NextGenerationMatrix.R0 F T →
            ∃ ε > 0, ∀ δ > 0, ∃ x₀ : Fin 5 → ℝ, ‖x₀ - xstar‖ < δ ∧
              ∃ Tend : ℝ, 0 < Tend ∧ ∃ x : ℝ → Fin 5 → ℝ, x 0 = x₀ ∧
                (∀ t ∈ Set.Icc 0 Tend, HasDerivAt x (f (x t)) t) ∧
                ε ≤ ‖x Tend - xstar‖))) }

end MathlibExt.Biology.Epidemiology.SIRVaccination
