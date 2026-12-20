/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section

namespace WantedExt.Biology.PhageTherapyWanted

open MeasureTheory Set

/-- Dimensionless coordinates `(S/K_D, R/K_D, P_S/P_C, I/K_I, P_R/P_C)`. -/
abbrev State := Fin 5 → ℝ

/-- Normalized injection rates `(ρ_S/ρ_max, ρ_R/ρ_max)`. -/
abbrev Control := Fin 2 → ℝ

/-- The fourteen real parameters `r`, `r_R`, `μ`, `φ`, `β`, `ω`, `ε`, `α`, `K_C`, `K_D`, `P_C`,
`K_I`, `K_N` and `ρ_max` of the phage therapy model. -/
structure Params where
  r : ℝ
  rRes : ℝ
  mu : ℝ
  phi : ℝ
  beta : ℝ
  omega : ℝ
  epsilon : ℝ
  alpha : ℝ
  KC : ℝ
  KD : ℝ
  PC : ℝ
  KI : ℝ
  KN : ℝ
  rhoMax : ℝ

/-- The parameter conditions `r, r_R, φ, β, ε, α ≥ 0`, `0 ≤ μ ≤ 1`, and
`ω, K_C, K_D, P_C, K_I, K_N, ρ_max > 0`. -/
def Params.IsValid (p : Params) : Prop :=
  0 ≤ p.r ∧ 0 ≤ p.rRes ∧ p.mu ∈ Icc 0 1 ∧ 0 ≤ p.phi ∧ 0 ≤ p.beta ∧
    0 < p.omega ∧ 0 ≤ p.epsilon ∧ 0 ≤ p.alpha ∧ 0 < p.KC ∧ 0 < p.KD ∧
    0 < p.PC ∧ 0 < p.KI ∧ 0 < p.KN ∧ 0 < p.rhoMax

/-- Bacterial carrying capacity in units of `K_D`. -/
noncomputable def Params.kCD (p : Params) : ℝ := p.KC / p.KD

/-- Scaled adsorption coefficient `ψ = φ K_D`. -/
noncomputable def Params.psi (p : Params) : ℝ := p.phi * p.KD

/-- Maximal injection rate in units of `P_C`. -/
noncomputable def Params.q (p : Params) : ℝ := p.rhoMax / p.PC

/-- Scaled infection rate `ℐ(z) = ψ z / (1 + z)`. -/
noncomputable def Params.infectionRate (p : Params) (z : ℝ) : ℝ :=
  p.psi * z / (1 + z)

/-- The five scaled equations, in the coordinate order of `State`, with unscaled time. With
`b = x₀ + x₁`, `g = 1 - b / k_CD` and `m = ε K_I x₃ / (1 + b)`:
`x₀' = r x₀ g (1 - μ) - x₀ φ P_C x₂ / (1 + x₂) - m x₀`,
`x₁' = r_R x₁ g + μ r x₀ g - x₁ φ P_C x₄ / (1 + x₄) - m x₁`,
`x₂' = β x₀ ℐ(x₂) - ψ x₀ x₂ - ω x₂ + q u₀`,
`x₃' = α x₃ (1 - x₃) b / (b + K_N / K_D)`, and
`x₄' = β x₁ ℐ(x₄) - ψ x₁ x₄ - ω x₄ + q u₁`. -/
noncomputable def Params.field (p : Params) (u : Control) (x : State) : State :=
  let b := x 0 + x 1
  let g := 1 - b / p.kCD
  let immune := p.epsilon * p.KI * x 3 / (1 + b)
  ![p.r * x 0 * g * (1 - p.mu) - x 0 * (p.phi * p.PC * x 2 / (1 + x 2))
      - immune * x 0,
    p.rRes * x 1 * g + p.mu * p.r * x 0 * g
      - x 1 * (p.phi * p.PC * x 4 / (1 + x 4)) - immune * x 1,
    p.beta * x 0 * p.infectionRate (x 2) - p.psi * x 0 * x 2 - p.omega * x 2 + p.q * u 0,
    p.alpha * x 3 * (1 - x 3) * b / (b + p.KN / p.KD),
    p.beta * x 1 * p.infectionRate (x 4) - p.psi * x 1 * x 4 - p.omega * x 4 + p.q * u 1]

/-- The nonnegative control simplex: the combined injection rate is at most `ρ_max`. -/
def U : Set Control := {u | 0 ≤ u 0 ∧ 0 ≤ u 1 ∧ u 0 + u 1 ≤ 1}

/-- The number `B = (q + β ψ k_CD) / ω`. -/
noncomputable def Params.phageBound (p : Params) : ℝ :=
  (p.q + p.beta * p.psi * p.kCD) / p.omega

/-- The set `Ω` of states `x` with every `xᵢ ≥ 0`, `x₀ + x₁ ≤ k_CD`, `x₂ ≤ B`, `x₃ ≤ 1` and
`x₄ ≤ B`, where `B = phageBound`. -/
def Params.omegaSet (p : Params) : Set State :=
  {x | (∀ i, 0 ≤ x i) ∧ x 0 + x 1 ≤ p.kCD ∧ x 2 ≤ p.phageBound ∧
    x 3 ≤ 1 ∧ x 4 ≤ p.phageBound}

/-- Integral solution on `[0, T]`: `s ↦ F(u(s), x(s))` is integrable on `[0, T]`, and
`x(t) = x(0) + ∫₀ᵗ F(u(s), x(s)) ds` for all `t ∈ [0, T]`, where `F = field`. -/
def Params.IsSolution (p : Params) (u : ℝ → Control) (x : ℝ → State) (T : ℝ) : Prop :=
  IntervalIntegrable (fun s => p.field (u s) (x s)) volume 0 T ∧
    ∀ t ∈ Icc 0 T, x t = x 0 + ∫ s in 0..t, p.field (u s) (x s)

/-- **Positive invariance for phage therapy with resistance and innate immunity.** Every
measurable control valued in `U` preserves `omegaSet`: every solution starting in this region
remains nonnegative, its total bacterial density stays at most `kCD`, each phage density stays
at most `(q + β ψ kCD)/ω`, and its normalized immune response stays at most `1`.

The biological sign assumptions are explicit in `IsValid`: kinetic rates are nonnegative,
capacities, maximal dosing and phage decay are positive, and the mutation probability lies in
`[0,1]`. Controls are represented up to Lebesgue null sets. The integral solution formulation
allows measurable controls. Arbitrary finite horizons express
invariance throughout a solution's lifetime.

Source: G. Li, C. Y. Leung, Y. Wardi et al., "Optimizing the timing and composition of therapeutic
phage cocktails: a control-theoretic approach", Bulletin of Mathematical Biology 82 (2020),
article 75, https://doi.org/10.1007/s11538-020-00751-w, §2.1, equations (1)–(13), and §3.1,
Proposition 1. -/
public theorem_wanted omegaSet_posInvariant (p : Params) (hp : p.IsValid)
    (u : ℝ → Control) (hu : AEMeasurable u (volume.restrict (Ici 0)))
    (hU : ∀ᵐ t ∂(volume.restrict (Ici 0)), u t ∈ U)
    (T : ℝ) (hT : 0 ≤ T) (x : ℝ → State) (hx : p.IsSolution u x T)
    (hx₀ : x 0 ∈ p.omegaSet) :
    ∀ t ∈ Icc 0 T, x t ∈ p.omegaSet

end WantedExt.Biology.PhageTherapyWanted
