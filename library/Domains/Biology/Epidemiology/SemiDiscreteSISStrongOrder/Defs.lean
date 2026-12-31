/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.SemiDiscreteSISScheme
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import MathlibExt.Probability.ItoIntegral
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The stochastic SIS equation and its Itô transformation: definitions

The definitions that `strongOrder_one` in
`Domains.Biology.Epidemiology.SemiDiscreteSISStrongOrder` uses: the drift `F̂` of the transformed
SDE (`sisFhat`), the transformed process `ẑ = I / (K - I)` (`transZ`) and the solutions of the
stochastic SIS equation (`IsSISSolution`).

Source: Y. Kiouvrekis and I. S. Stamatiou, "Domain preserving and strongly converging explicit
scheme for the stochastic SIS epidemic model", Journal of Computational and Applied Mathematics 456
(2025), 116219, https://doi.org/10.1016/j.cam.2024.116219; preprint arXiv:2307.14404 (2023),
Introduction and Section 1, https://doi.org/10.48550/arXiv.2307.14404 (not read; unverified). This
reference is copied from `Domains.Biology.Epidemiology.SemiDiscreteSISScheme` as a pointer only.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.SemiDiscreteSISStrongOrderWanted

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory

/-- `F̂(x) = x * φ(x)`: the drift of the Itô-transformed SDE
`dẑ_t = F̂(ẑ_t) dt + σK ẑ_t dW_t`. -/
noncomputable def sisFhat (K β b γ σ : ℝ) (x : ℝ) : ℝ :=
  x * sisPhi K β b γ σ x

/-- `ẑ_t = V(I_t) = I_t / (K - I_t)`: the Itô-transformed infectives process, where
`V(x) = x / (K - x)`. For `I_t ∈ (0, K)` this is strictly positive. -/
noncomputable def transZ {Ω : Type*} (K : ℝ) (I : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  I t ω / (K - I t ω)

/-- A process `I` solves the stochastic SIS equation of Gray et al. with parameters
`K, β, b, γ, σ` and initial value `I₀`: it is adapted with continuous paths, starts at `I₀`
almost surely, stays in `(0, K)` almost surely, at every time `t` its diffusion integrand
`σ (K - I_u) I_u` is jointly measurable on `(0, t] × Ω` and an `L²(P ⊗ du)`-limit of
elementary predictable integrands (so the stochastic integral below is the genuine Itô
integral), and for every `t ≥ 0`, almost surely,
`I_t = I₀ + ∫_0^t (η I_s - (β / K) I_s^2) ds + ∫_0^t σ (K - I_s) I_s dW_s`
with `η = β - b - γ`, where the stochastic integral is the `L²` Itô integral.
Gray et al. take `K > 0`, `β > 0`, `γ > 0`, `b ≥ 0`, `σ > 0` and `I₀ ∈ (0, K)`; there the
solution exists, is unique and stays in `(0, K)` almost surely. -/
structure IsSISSolution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (B : ℝ≥0 → Ω → ℝ)
    (K β b γ σ I₀ : ℝ) (I : ℝ≥0 → Ω → ℝ) : Prop where
  /-- The solution is adapted to the filtration. -/
  adapted : Adapted F I
  /-- Every path is continuous. -/
  continuous : ∀ ω, Continuous fun t => I t ω
  /-- The solution starts at `I₀` almost surely. -/
  init : ∀ᵐ ω ∂P, I 0 ω = I₀
  /-- The solution stays in `(0, K)` for all times almost surely. -/
  mem_Ioo : ∀ᵐ ω ∂P, ∀ t, I t ω ∈ Set.Ioo 0 K
  /-- The diffusion integrand is Itô-approximable at every time. -/
  ito_approx : ∀ t : ℝ≥0,
    IsItoApproximable P F (fun u ω => σ * (K - I u ω) * I u ω) t
  /-- The SIS integral equation with the `L²` Itô integral. -/
  equation : ∀ t : ℝ≥0, ∀ᵐ ω ∂P, I t ω = I₀
    + (∫ u in (0 : ℝ)..t, (sisEta β b γ * I u.toNNReal ω - β / K * (I u.toNNReal ω) ^ 2))
    + itoIntegral P F B (fun u ω => σ * (K - I u ω) * I u ω) t ω

namespace Internal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {B : ℝ≥0 → Ω → ℝ} {K β b γ σ I₀ : ℝ}

/-- The hypotheses of `strongOrder_one` on the driver: `B` is a Brownian motion with continuous
paths, adapted to `F`, and for `s ≤ t` the increment `B_t - B_s` is independent of `F s`. -/
structure BM (P : Measure Ω) (F : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (B : ℝ≥0 → Ω → ℝ) :
    Prop where
  brownian : IsBrownianReal B P
  cont : ∀ ω, Continuous fun t => B t ω
  adapted : Adapted F B
  indep : ∀ s t : ℝ≥0, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (F s) P

/-- The parameter conditions of `strongOrder_one`: `K`, `β`, `γ` and `σ` are positive, `b ≥ 0`, and
`I₀ ∈ (0, K)`. -/
structure Params (K β b γ σ I₀ : ℝ) : Prop where
  K_pos : 0 < K
  β_pos : 0 < β
  γ_pos : 0 < γ
  b_nonneg : 0 ≤ b
  σ_pos : 0 < σ
  I₀_mem : I₀ ∈ Set.Ioo 0 K

/-- The log-odds `log (x / (K - x))`. -/
noncomputable def logOdds (K x : ℝ) : ℝ := Real.log (x / (K - x))

/-- The drift of the log-odds of the SIS solution: `φ(e^y) - σ² K² / 2`. -/
noncomputable def logDrift (K β b γ σ y : ℝ) : ℝ :=
  sisPhi K β b γ σ (Real.exp y) - σ ^ 2 * K ^ 2 / 2

/-- The drift `η x - (β / K) x²` of the stochastic SIS equation. -/
noncomputable def sisDrift (K β b γ x : ℝ) : ℝ := sisEta β b γ * x - β / K * x ^ 2

/-- The diffusion coefficient `σ (K - x) x` of the stochastic SIS equation. -/
noncomputable def sisDiff (K σ x : ℝ) : ℝ := σ * (K - x) * x

end Internal

end WantedExt.Biology.Epidemiology.SemiDiscreteSISStrongOrderWanted
