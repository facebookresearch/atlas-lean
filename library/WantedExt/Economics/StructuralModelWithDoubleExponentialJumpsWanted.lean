/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Process.HittingTime

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal Topology

namespace WantedExt.Economics.StructuralModelWithDoubleExponentialJumpsWanted

structure ModelData (Ω : Type*) where
  r : ℝ
  δ : ℝ
  σ : ℝ
  rate : ℝ≥0
  ηu : ℝ
  ηd : ℝ
  pu : ℝ
  pd : ℝ
  m : ℝ
  ρ : ℝ
  κ : ℝ
  α : ℝ
  W : ℝ≥0 → Ω → ℝ
  N : ℝ≥0 → Ω → ℕ
  Y : ℕ → Ω → ℝ

noncomputable def jumpDensity (Ω : Type*) (d : ModelData Ω) (y : ℝ) : ℝ :=
  if 0 ≤ y then d.pu * d.ηu * Real.exp (-d.ηu * y)
  else d.pd * d.ηd * Real.exp (d.ηd * y)

noncomputable def jumpLaw (Ω : Type*) (d : ModelData Ω) : Measure ℝ :=
  volume.withDensity fun y ↦ ENNReal.ofReal (jumpDensity Ω d y)

noncomputable def jumpMultiplier (Ω : Type*) (d : ModelData Ω) (i : ℕ) (ω : Ω) : ℝ :=
  Real.exp (d.Y i ω)

noncomputable def jumpCompensator (Ω : Type*) [MeasurableSpace Ω]
    (Q : Measure Ω) (d : ModelData Ω) : ℝ :=
  ∫ ω, jumpMultiplier Ω d 0 ω - 1 ∂Q

def IsModelData (Ω : Type*) [MeasurableSpace Ω] (Q : Measure Ω)
    (d : ModelData Ω) : Prop :=
  0 < d.r ∧ 0 ≤ d.δ ∧ 0 < d.σ ∧ 1 < d.ηu ∧ 0 < d.ηd ∧
  0 ≤ d.pu ∧ 0 ≤ d.pd ∧ d.pu + d.pd = 1 ∧
  0 < d.m ∧ 0 ≤ d.κ ∧ d.κ < 1 ∧ 0 ≤ d.α ∧ d.α ≤ 1 ∧
  IsBrownianReal d.W Q ∧
  HasIndepIncrements d.N Q ∧
  (∀ᵐ ω ∂Q, d.N 0 ω = 0 ∧ Monotone (fun t ↦ d.N t ω) ∧
    ∀ t, ContinuousWithinAt (fun s ↦ d.N s ω) (Set.Ici t) t) ∧
  (∀ s t : ℝ≥0, s ≤ t →
    HasLaw (fun ω ↦ d.N t ω - d.N s ω) (poissonMeasure (d.rate * (t - s))) Q) ∧
  iIndepFun d.Y Q ∧ (∀ i : ℕ, HasLaw (d.Y i) (jumpLaw Ω d) Q) ∧
  IndepFun (fun ω t ↦ d.W t ω) (fun ω t ↦ d.N t ω) Q ∧
  IndepFun (fun ω ↦ ((fun t ↦ d.W t ω), (fun t ↦ d.N t ω)))
    (fun ω i ↦ d.Y i ω) Q ∧
  Integrable (fun ω ↦ jumpMultiplier Ω d 0 ω - 1) Q

noncomputable def asset (Ω : Type*) [MeasurableSpace Ω] (Q : Measure Ω)
    (d : ModelData Ω) (x : ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  x * Real.exp ((d.r - d.δ - (d.rate : ℝ) * jumpCompensator Ω Q d - d.σ ^ 2 / 2) *
    (t : ℝ) + d.σ * d.W t ω + ∑ i ∈ Finset.range (d.N t ω), d.Y i ω)

noncomputable def defaultTime (Ω : Type*) [MeasurableSpace Ω] (Q : Measure Ω)
    (d : ModelData Ω) (x B : ℝ) : Ω → WithTop ℝ≥0 :=
  hittingAfter (asset Ω Q d x) (Set.Iic B) 0

noncomputable def discountedDefaultAsset (Ω : Type*) [MeasurableSpace Ω]
    (Q : Measure Ω) (d : ModelData Ω) (x B q : ℝ) (ω : Ω) : ℝ :=
  let τ := defaultTime Ω Q d x B ω
  if τ = ⊤ then 0
  else Real.exp (-q * (τ.untopD 0 : ℝ≥0)) * asset Ω Q d x (τ.untopD 0) ω

noncomputable def defaultAnnuity (Ω : Type*) [MeasurableSpace Ω] (Q : Measure Ω)
    (d : ModelData Ω) (x B q : ℝ) (ω : Ω) : ℝ :=
  let τ := defaultTime Ω Q d x B ω
  if τ = ⊤ then 1 / q else (1 - Real.exp (-q * (τ.untopD 0 : ℝ≥0))) / q

def HasFiniteValues (Ω : Type*) [MeasurableSpace Ω] (Q : Measure Ω)
    (d : ModelData Ω) : Prop :=
  ∀ x B : ℝ, 0 < B → B ≤ x →
    AEMeasurable (defaultTime Ω Q d x B) Q ∧
    ∀ q ∈ ({d.r, d.r + d.m} : Set ℝ),
      Integrable (defaultAnnuity Ω Q d x B q) Q ∧
      Integrable (discountedDefaultAsset Ω Q d x B q) Q

noncomputable def remainingPrincipal (Ω : Type*) (d : ModelData Ω)
    (P : ℝ) (t : ℝ≥0) : ℝ :=
  P * Real.exp (-d.m * (t : ℝ))

def issuanceRate (Ω : Type*) (d : ModelData Ω) (P : ℝ) : ℝ := P * d.m

noncomputable def firmValue (Ω : Type*) [MeasurableSpace Ω] (Q : Measure Ω)
    (d : ModelData Ω) (P x B : ℝ) : ℝ :=
  x + d.κ * d.ρ * P * (∫ ω, defaultAnnuity Ω Q d x B d.r ω ∂Q) -
    (1 - d.α) * (∫ ω, discountedDefaultAsset Ω Q d x B d.r ω ∂Q)

noncomputable def debtValue (Ω : Type*) [MeasurableSpace Ω] (Q : Measure Ω)
    (d : ModelData Ω) (P x B : ℝ) : ℝ :=
  (d.ρ + d.m) * P * (∫ ω, defaultAnnuity Ω Q d x B (d.r + d.m) ω ∂Q) +
    d.α * (∫ ω, discountedDefaultAsset Ω Q d x B (d.r + d.m) ω ∂Q)

noncomputable def equityValue (Ω : Type*) [MeasurableSpace Ω] (Q : Measure Ω)
    (d : ModelData Ω) (P x B : ℝ) : ℝ :=
  firmValue Ω Q d P x B - debtValue Ω Q d P x B

def limitedLiability (Ω : Type*) [MeasurableSpace Ω] (Q : Measure Ω)
    (d : ModelData Ω) (P B : ℝ) : Prop :=
  ∀ x : ℝ, B ≤ x → 0 ≤ equityValue Ω Q d P x B

def endogenousBarriers (Ω : Type*) [MeasurableSpace Ω] (Q : Measure Ω)
    (d : ModelData Ω) (P x : ℝ) : Set ℝ :=
  {B | 0 < P ∧ 0 < B ∧ B < x ∧ limitedLiability Ω Q d P B ∧
    ∀ B' : ℝ, 0 < B' → B' < x → limitedLiability Ω Q d P B' →
      equityValue Ω Q d P x B' ≤ equityValue Ω Q d P x B}

def optimalCapitalStructures (Ω : Type*) [MeasurableSpace Ω] (Q : Measure Ω)
    (d : ModelData Ω) (x : ℝ) : Set ℝ :=
  {P | ∃ B ∈ endogenousBarriers Ω Q d P x,
    ∀ P' : ℝ, ∀ B' ∈ endogenousBarriers Ω Q d P' x,
      firmValue Ω Q d P' x B' ≤ firmValue Ω Q d P x B}

structure StructuralModel (Ω : Type*) where
  asset : ℝ → ℝ≥0 → Ω → ℝ
  maturityLaw : Measure ℝ
  remainingPrincipal : ℝ → ℝ≥0 → ℝ
  issuanceRate : ℝ → ℝ
  defaultTime : ℝ → ℝ → Ω → WithTop ℝ≥0
  firmValue : ℝ → ℝ → ℝ → ℝ
  debtValue : ℝ → ℝ → ℝ → ℝ
  equityValue : ℝ → ℝ → ℝ → ℝ
  limitedLiability : ℝ → ℝ → Prop
  endogenousBarriers : ℝ → ℝ → Set ℝ
  optimalCapitalStructures : ℝ → Set ℝ

/-- **Structural model with double exponential jumps and endogenous default.**
Under the risk-neutral probability measure `Q`, the admissible data have
`r > 0`, `δ ≥ 0`, `σ > 0`, `λ ≥ 0`, `ηu > 1`, `ηd > 0`, nonnegative
`pu, pd` summing to one, `m > 0`, `κ ∈ [0, 1)` and `α ∈ [0, 1]`.
The Brownian motion `W`, the rate-`λ` Poisson process `N`, and the iid sequence `Y`
are mutually independent. Almost surely, the paths of `N` start at zero, are nondecreasing
and right continuous; its increments are independent and Poisson. The density of `Y` is
`pu * ηu * exp (-ηu * y)` for `y ≥ 0`, and `pd * ηd * exp (ηd * y)` for `y < 0`.
Indexing jumps from zero, put `Zᵢ = exp Yᵢ` and `ξ = E[Z₀ - 1]`.
The asset is the exponential solution
`Vₜ = x * exp ((r - δ - λ * ξ - σ² / 2) * t + σ * Wₜ + ∑_{i < Nₜ} Yᵢ)`
of the compensated jump-diffusion in the page.

For every principal `P > 0`, maturities have law `expMeasure m`, of mean `1 / m`;
the initial debt cohort has remaining principal `P * exp (-m * t)`, replaced by
issuance at rate `m * P`, keeping total principal constant. Coupons and the tax
shield have rates `ρ * P` and `κ * ρ * P`. For `0 < B < x`, default is the first
time `Vₜ ≤ B`. Recovery and bankruptcy loss are `α * Vτ` and `(1 - α) * Vτ`.
The default time is infinite if the barrier is never hit, and discounted terminal
payments are then zero. For `q > 0` let `Aq = ∫₀^τ exp (-q * t) dt`, represented by
`(1 - exp (-q * τ)) / q` at finite default and `1 / q` otherwise. The values are
`v = x + κ * ρ * P * E[Ar] - (1 - α) * E[exp (-r * τ) * Vτ]`,
`D = (ρ + m) * P * E[A(r+m)] + α * E[exp (-(r+m) * τ) * Vτ]`, and `S = v - D`.
The debt formula aggregates coupons, maturity principal and shared default recovery
over the exponentially distributed outstanding maturities. Default times are
AE measurable and these expectations are integrable for every `0 < B ≤ x`;
the finite-mean jump condition is also explicit.

Limited liability means `S(x'; B) ≥ 0` for every `x' ≥ B`. Endogenous barriers
maximize `S(x; B)` among `0 < B < x` satisfying limited liability at fixed `P > 0`.
Optimal capital structures are the positive principals with an endogenous barrier
maximizing `v(x; B)` over all positive-principal/endogenous-barrier pairs.
This convention retains all ties and specifies comparison when endogenous barriers
are nonunique; neither set is required to be nonempty.

Sources: N. Chen and S. G. Kou, "Credit spreads, optimal capital structure, and
implied volatility with endogenous default and jump risk", Mathematical Finance
19(3) (2009), 343–378, Sections 2 and 3.1,
https://doi.org/10.1111/j.1467-9965.2009.00375.x;
H. E. Leland and K. B. Toft, "Optimal capital structure, endogenous bankruptcy,
and the term structure of credit spreads", The Journal of Finance 51(3) (1996),
987–1019, https://doi.org/10.1111/j.1540-6261.1996.tb02714.x. -/
def_wanted structuralModelWithDoubleExponentialJumpsAndEndogenousDefault
    (Ω : Type*) [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
    (d : ModelData Ω) (hd : IsModelData Ω Q d) (hfinite : HasFiniteValues Ω Q d) :
    {model : StructuralModel Ω //
      model.asset = asset Ω Q d ∧
      model.maturityLaw = expMeasure d.m ∧
      model.remainingPrincipal = remainingPrincipal Ω d ∧
      model.issuanceRate = issuanceRate Ω d ∧
      model.defaultTime = defaultTime Ω Q d ∧
      model.firmValue = firmValue Ω Q d ∧
      model.debtValue = debtValue Ω Q d ∧
      model.equityValue = equityValue Ω Q d ∧
      model.limitedLiability = limitedLiability Ω Q d ∧
      model.endogenousBarriers = endogenousBarriers Ω Q d ∧
      model.optimalCapitalStructures = optimalCapitalStructures Ω Q d}

end WantedExt.Economics.StructuralModelWithDoubleExponentialJumpsWanted
