/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Fin.VecNotation

/-!
# The human–snail schistosomiasis model

The six-compartment schistosomiasis-only model of Mushayabasa and Bhunu: humans `S_H`, `I_B`,
miracidia `M`, snails `S_S`, `I_S` and cercariae `P`, with its disease-free equilibrium, its
threshold quantities and the stability notions used to state the threshold theorem.

Source: S. Mushayabasa and C. P. Bhunu, "Modeling schistosomiasis and HIV/AIDS codynamics",
Computational and Mathematical Methods in Medicine (2011), article 846174, Section 3.2,
Equations (24)–(27), https://doi.org/10.1155/2011/846174. The feasible region here bounds `M`
without the factor `1 + σ` of the source's Eq. (25), which comes from its co-infection model.
-/

@[expose] public section

namespace Domains.Biology.Epidemiology.SchistosomiasisCycle

open Filter Topology

/-- A state of the model is a point `(S_H, I_B, M, S_S, I_S, P)` of `ℝ⁶`: susceptible and
infected humans, miracidia, susceptible and infected snails, and cercariae. -/
abbrev State := Fin 6 → ℝ

/-- The parameters of the model: human and snail recruitment rates `Λ_H`, `Λ_S`; natural
mortality rates `μ_H`, `μ_S`, `μ_M`, `μ_P` of humans, snails, miracidia and cercariae;
disease-induced mortality rates `d_B`, `d_S` of infected humans and snails; the treatment rate
`ω`; the transmission rates `β_P`, `β_M`; the half-saturation constants `P_0`, `M_0`; the
saturation constant `ε`; the miracidial output `N_E γ` of an infected human, as the product of
`N_E` and `γ`; and the cercarial output `θ` of an infected snail. -/
structure Params where
  ΛH : ℝ
  ΛS : ℝ
  μH : ℝ
  μS : ℝ
  μM : ℝ
  μP : ℝ
  dB : ℝ
  dS : ℝ
  ω : ℝ
  βP : ℝ
  βM : ℝ
  P₀ : ℝ
  M₀ : ℝ
  ε : ℝ
  NE : ℝ
  γ : ℝ
  θ : ℝ

/-- The parameters are positive when each of `Λ_H, Λ_S, μ_H, μ_S, μ_M, μ_P, d_B, d_S, ω, β_P,
β_M, P_0, M_0, ε, N_E, γ, θ` is strictly positive. -/
def Params.Positive (p : Params) : Prop :=
  0 < p.ΛH ∧ 0 < p.ΛS ∧ 0 < p.μH ∧ 0 < p.μS ∧ 0 < p.μM ∧ 0 < p.μP ∧
    0 < p.dB ∧ 0 < p.dS ∧ 0 < p.ω ∧ 0 < p.βP ∧ 0 < p.βM ∧ 0 < p.P₀ ∧
    0 < p.M₀ ∧ 0 < p.ε ∧ 0 < p.NE ∧ 0 < p.γ ∧ 0 < p.θ

/-- The force of infection of humans by cercariae, `λ_P(P) = β_P P / (P_0 + ε P)`. -/
noncomputable def lambdaP (p : Params) (P : ℝ) : ℝ :=
  p.βP * P / (p.P₀ + p.ε * P)

/-- The force of infection of snails by miracidia, `λ_M(M) = β_M M / (M_0 + ε M)`. -/
noncomputable def lambdaM (p : Params) (M : ℝ) : ℝ :=
  p.βM * M / (p.M₀ + p.ε * M)

/-- The vector field of the model at `x = (S_H, I_B, M, S_S, I_S, P)`:
`S_H' = Λ_H + ω I_B - (λ_P(P) + μ_H) S_H`, `I_B' = λ_P(P) S_H - (μ_H + ω + d_B) I_B`,
`M' = N_E γ I_B - μ_M M`, `S_S' = Λ_S - (λ_M(M) + μ_S) S_S`,
`I_S' = λ_M(M) S_S - (μ_S + d_S) I_S` and `P' = θ I_S - μ_P P`. The infection term
`λ_P(P) S_H` agrees with the source's Eq. (31) and Jacobian (33); its Eq. (24) prints
`λ_H I_B`. -/
noncomputable def field (p : Params) (x : State) : State :=
  ![p.ΛH + p.ω * x 1 - (lambdaP p (x 5) + p.μH) * x 0,
    lambdaP p (x 5) * x 0 - (p.μH + p.ω + p.dB) * x 1,
    p.NE * p.γ * x 1 - p.μM * x 2,
    p.ΛS - (lambdaM p (x 2) + p.μS) * x 3,
    lambdaM p (x 2) * x 3 - (p.μS + p.dS) * x 4,
    p.θ * x 4 - p.μP * x 5]

/-- The disease-free state `(Λ_H / μ_H, 0, 0, Λ_S / μ_S, 0, 0)`. -/
noncomputable def diseaseFree (p : Params) : State :=
  ![p.ΛH / p.μH, 0, 0, p.ΛS / p.μS, 0, 0]

/-- The human factor `R_H = β_P N_E γ Λ_H / (μ_M μ_H P_0 (μ_H + ω + d_B))`. -/
noncomputable def RH (p : Params) : ℝ :=
  p.βP * p.NE * p.γ * p.ΛH / (p.μM * p.μH * p.P₀ * (p.μH + p.ω + p.dB))

/-- The snail factor `R_S = β_M θ Λ_S / (μ_P μ_S M_0 (μ_S + d_S))`. -/
noncomputable def RS (p : Params) : ℝ :=
  p.βM * p.θ * p.ΛS / (p.μP * p.μS * p.M₀ * (p.μS + p.dS))

/-- The threshold `R_B = √(R_H R_S)`. -/
noncomputable def RB (p : Params) : ℝ := Real.sqrt (RH p * RS p)

/-- The states all of whose six coordinates are nonnegative. -/
def nonnegative : Set State := {x | ∀ i, 0 ≤ x i}

/-- The nonnegative states with `S_H + I_B ≤ Λ_H / μ_H`, `S_S + I_S ≤ Λ_S / μ_S`,
`M ≤ N_E γ Λ_H / (μ_M μ_H)` and `P ≤ θ Λ_S / (μ_P μ_S)`. The bound on `M` differs from the
source's Eq. (25), `M ≤ γ Λ_H N_E (1 + σ) / (μ_M μ_H)`, which carries the co-infection factor
`1 + σ`. -/
noncomputable def feasibleRegion (p : Params) : Set State :=
  {x | x ∈ nonnegative ∧ x 0 + x 1 ≤ p.ΛH / p.μH ∧ x 3 + x 4 ≤ p.ΛS / p.μS ∧
    x 2 ≤ p.NE * p.γ * p.ΛH / (p.μM * p.μH) ∧
    x 5 ≤ p.θ * p.ΛS / (p.μP * p.μS)}

/-- A forward solution is a curve `x : ℝ → State` with `x'(t) = field(x(t))` for every
`t ≥ 0`, the derivative taken within `[0, ∞)`, so one-sided at `0`. -/
def ForwardSolution (p : Params) (x : ℝ → State) : Prop :=
  IsIntegralCurveOn x (fun _ => field p) (Set.Ici 0)

/-- A state `e` is Lyapunov stable relative to `D` when for every `ε > 0` there is `δ > 0` such
that every forward solution `x` with `x(0) ∈ D` and `dist (x(0), e) < δ` satisfies
`dist (x(t), e) < ε` for all `t ≥ 0`. -/
def LyapunovStable (p : Params) (D : Set State) (e : State) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x : ℝ → State, ForwardSolution p x → x 0 ∈ D →
    dist (x 0) e < δ → ∀ t, 0 ≤ t → dist (x t) e < ε

/-- A state `e` is locally asymptotically stable relative to `D` when it is Lyapunov stable
relative to `D` and there is `δ > 0` such that every `x₀ ∈ D` with `dist (x₀, e) < δ` starts
a forward solution, and every forward solution starting at such an `x₀` tends to `e`. -/
def LocallyAsymptoticallyStable (p : Params) (D : Set State) (e : State) : Prop :=
  LyapunovStable p D e ∧
    ∃ δ > 0, ∀ x₀ ∈ D, dist x₀ e < δ →
      (∃ x : ℝ → State, ForwardSolution p x ∧ x 0 = x₀) ∧
      ∀ x : ℝ → State, ForwardSolution p x → x 0 = x₀ → Tendsto x atTop (𝓝 e)

/-- A state `e` is globally asymptotically stable on `D` when it is Lyapunov stable relative
to `D`, every `x₀ ∈ D` starts a forward solution that stays in `D` for all `t ≥ 0`, and every
forward solution starting in `D` tends to `e`. -/
def GloballyAsymptoticallyStable (p : Params) (D : Set State) (e : State) : Prop :=
  LyapunovStable p D e ∧
    (∀ x₀ ∈ D, ∃ x : ℝ → State, ForwardSolution p x ∧ x 0 = x₀ ∧
      ∀ t, 0 ≤ t → x t ∈ D) ∧
    ∀ x : ℝ → State, ForwardSolution p x → x 0 ∈ D → Tendsto x atTop (𝓝 e)

end Domains.Biology.Epidemiology.SchistosomiasisCycle
