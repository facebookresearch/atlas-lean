/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Algebra.Support

/-!
# Tree–grass biomass under random fires: the piecewise-deterministic model

Let `w(t), g(t) ∈ [0,1]` be tree and grass biomass relative to their carrying capacities.
Between fires they follow the competition system `w' = r_w w (1-w)`, `g' = r_g g (1-g-w)`.
Fires occur at random times `t_{n+1} = t_n + τ_{n+1}` with state-dependent intensity
`Pr(τ_{n+1} > t | (w,g)(t_n)) = exp(-∫_0^t λ(π_s(w(t_n), g(t_n))) ds)`, where `π` is the flow
of the competition system and `λ : [0,1]^2 → [0,∞)` is bounded and continuous with
`λ(w,0) = 0` and `λ(w,g) > 0` for `g > 0`. At a fire, biomass drops by fixed fractions,
`(w,g) ↦ S(w,g) = ((1-M_w) w, (1-M_g) g)` with `M_w, M_g ∈ (0,1)`.

This module defines the parameters and the state space of the model, the competition field, the
solutions and flows of the competition system, the fire jump map, the piecewise-deterministic
Markov process with its pre-fire histories, stochastic semigroups on densities, and the weak form
of the Fokker–Planck equation.

Sources: Paweł Klimasara, Marta Tyran-Kamińska, "A model for random fire induced
tree-grass coexistence in savannas", Mathematica Applicanda 46 (2018),
doi:10.14708/ma.v46i1.6382; arXiv:1806.03533, doi:10.48550/arXiv.1806.03533, Section 2
(model, equation (7), Theorem 1 and Remark 1) and Section 3 (the stochastic semigroup,
conditions (K), (WI), (WT) and the proof of Theorem 1).
-/

@[expose] public section

namespace WantedExt.Biology.Ecology.TreeGrassFireWanted

open MeasureTheory Filter Topology
open scoped NNReal ENNReal

/-- **Biomass state space.** The square `[0,1]^2` of tree and grass biomass. -/
def stateSpace : Set (ℝ × ℝ) := Set.Icc 0 1 ×ˢ Set.Icc 0 1

/-- **Density space.** The set `(0,1]^2` on which the stochastic semigroup acts. -/
def densitySpace : Set (ℝ × ℝ) := Set.Ioc 0 1 ×ˢ Set.Ioc 0 1

/-- **Lebesgue measure on the density space.** Two-dimensional Lebesgue measure restricted to
`(0,1]^2`, the reference measure of the stochastic semigroup. -/
noncomputable def densityMeasure : Measure (ℝ × ℝ) := volume.restrict densitySpace

/-- **Probability density.** A nonnegative `L^1` function of norm one (the source's
Section 3 set `D`). -/
def IsDensity (μ : Measure (ℝ × ℝ)) (f : Lp ℝ 1 μ) : Prop :=
  (∀ᵐ z ∂μ, 0 ≤ ⇑f z) ∧ ‖f‖ = 1

/-- **Stochastic (Markov) operator.** A linear map `L^1 → L^1` preserving densities
(the source's Section 3). -/
def IsStochasticOperator (μ : Measure (ℝ × ℝ))
    (P : Lp ℝ 1 μ →ₗ[ℝ] Lp ℝ 1 μ) : Prop :=
  ∀ f, IsDensity μ f → IsDensity μ (P f)

/-- **Stochastic semigroup.** A family `{P(t)}_{t ≥ 0}` of stochastic operators with
`P(0) = id`, `P(t+s) = P(t)P(s)`, and `t ↦ P(t)f` continuous for each `f`
(the source's Section 3). -/
def IsStochasticSemigroup (μ : Measure (ℝ × ℝ))
    (Pops : ℝ≥0 → (Lp ℝ 1 μ →ₗ[ℝ] Lp ℝ 1 μ)) : Prop :=
  (∀ t, IsStochasticOperator μ (Pops t)) ∧ Pops 0 = LinearMap.id ∧
    (∀ s t, Pops (s + t) = (Pops s).comp (Pops t)) ∧
    ∀ f, Continuous fun t => Pops t f

/-- **Test function.** A `C^1` function with compact support that vanishes outside the open
square `(0,1)^2`, against which the Fokker–Planck equation is tested in the weak formulation. -/
def IsTestFunction (φ : ℝ × ℝ → ℝ) : Prop :=
  ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧
    Function.support φ ⊆ Set.Ioo 0 1 ×ˢ Set.Ioo 0 1

/-- **Savanna fire-model parameters.** Growth rates `r_w, r_g > 0`; a fire intensity `λ` that
is bounded, continuous and nonnegative on `[0,1]^2`, with `λ(w,0) = 0` and `λ(w,g) > 0` for
`g > 0`; and fire losses `M_w, M_g ∈ (0,1)`. -/
structure Params where
  /-- Tree growth rate. -/
  rw : ℝ
  /-- Grass growth rate. -/
  rg : ℝ
  /-- Fire intensity as a function of the state. -/
  lam : ℝ × ℝ → ℝ
  /-- Fraction of tree biomass destroyed by a fire. -/
  Mw : ℝ
  /-- Fraction of grass biomass destroyed by a fire. -/
  Mg : ℝ
  /-- The tree growth rate is positive. -/
  rw_pos : 0 < rw
  /-- The grass growth rate is positive. -/
  rg_pos : 0 < rg
  /-- The fire intensity is continuous on the state square. -/
  lam_cont : ContinuousOn lam stateSpace
  /-- The fire intensity is bounded on the state square. -/
  lam_bounded : ∃ C, ∀ w g : ℝ, 0 ≤ w → w ≤ 1 → 0 ≤ g → g ≤ 1 → |lam (w, g)| ≤ C
  /-- The fire intensity is nonnegative on the state square. -/
  lam_nonneg : ∀ w g : ℝ, 0 ≤ w → w ≤ 1 → 0 ≤ g → g ≤ 1 → 0 ≤ lam (w, g)
  /-- No fire starts without grass fuel. -/
  lam_zero : ∀ w : ℝ, 0 ≤ w → w ≤ 1 → lam (w, 0) = 0
  /-- Fire intensity is positive whenever grass is present. -/
  lam_pos : ∀ w g : ℝ, 0 ≤ w → w ≤ 1 → 0 < g → g ≤ 1 → 0 < lam (w, g)
  /-- Fire destroys a proper fraction of tree biomass. -/
  Mw_mem : 0 < Mw ∧ Mw < 1
  /-- Fire destroys a proper fraction of grass biomass. -/
  Mg_mem : 0 < Mg ∧ Mg < 1

namespace Params

variable (p : Params)

/-- **Competition vector field.** `(r_w w (1-w), r_g g (1-g-w))` at `(w, g)`. -/
def field (z : ℝ × ℝ) : ℝ × ℝ :=
  (p.rw * z.1 * (1 - z.1), p.rg * z.2 * (1 - z.2 - z.1))

/-- **Solution of the competition system.** `z` solves the system on `[0, ∞)`. -/
def IsSolution (z : ℝ → ℝ × ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → HasDerivAt z (p.field (z t)) t

/-- **Flow of the competition system.** The semigroup `π` of solution maps, preserving
the state square. -/
def IsFlow (π : ℝ → ℝ × ℝ → ℝ × ℝ) : Prop :=
  (∀ z, π 0 z = z) ∧
  (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → ∀ z, π (s + t) z = π s (π t z)) ∧
  (∀ z ∈ stateSpace, p.IsSolution (fun t => π t z)) ∧
  (∀ s : ℝ, 0 ≤ s → ∀ z ∈ stateSpace, π s z ∈ stateSpace)

/-- **Fire jump map.** `S(w,g) = ((1-M_w) w, (1-M_g) g)` (the source's equation (6)). -/
def jump (z : ℝ × ℝ) : ℝ × ℝ := ((1 - p.Mw) * z.1, (1 - p.Mg) * z.2)

/-- **Weak (adjoint) generator on a test function.** `⟨b, ∇φ⟩ + λ(φ∘S − φ)`: the transport
term paired by parts plus the jump term, whose integral against `P(t)f` drives the weak
Fokker–Planck equation (the source's equation (7) tested against `φ`). -/
noncomputable def weakOp (φ : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  (fderiv ℝ φ z) (p.field z) + p.lam z * (φ (p.jump z) - φ z)

/-- **Weak solution of the Fokker–Planck equation.** For every test function `φ`, the pairing
`∫ φ P(t)f` starts at `∫ φ f` and accumulates `∫ (weakOp φ) P(s)f` over time: the source's
equation (7) in the weak (integral) sense of its Section 3. -/
def IsWeakFokkerPlanckSolution
    (Pops : ℝ≥0 → (Lp ℝ 1 densityMeasure →ₗ[ℝ] Lp ℝ 1 densityMeasure))
    (f : Lp ℝ 1 densityMeasure) : Prop :=
  ∀ φ : ℝ × ℝ → ℝ, IsTestFunction φ → ∀ t : ℝ≥0,
    (∫ z, φ z * ⇑(Pops t f) z ∂densityMeasure) - (∫ z, φ z * ⇑f z ∂densityMeasure)
      = ∫ s in Set.Ioc 0 (t : ℝ),
        (∫ z, p.weakOp φ z * ⇑(Pops s.toNNReal f) z ∂densityMeasure) ∂volume

/-- **Position at the `n`-th fire.** The post-fire position (`Sum.inl`), or `Sum.inr ()`
if fewer than `n` fires occur. -/
noncomputable def posAt {Ω : Type*} [MeasurableSpace Ω] (ξ : ℝ≥0 → Ω → ℝ × ℝ)
    (fire : ℕ → Ω → ℝ≥0∞) (n : ℕ) (ω : Ω) : (ℝ × ℝ) ⊕ Unit := by
  classical
  exact if fire n ω = ∞ then Sum.inr () else Sum.inl (ξ (fire n ω).toNNReal ω)

/-- **Pre-fire history through the `n`-th fire.** The initial state, the fire times
`0, …, n` and the post-fire positions `0, …, n`, which together determine the path up to the
`n`-th fire. The waiting-time law is conditioned on the σ-algebra this generates. -/
noncomputable def histAt {Ω : Type*} [MeasurableSpace Ω] (ξ : ℝ≥0 → Ω → ℝ × ℝ)
    (fire : ℕ → Ω → ℝ≥0∞) (n : ℕ) (ω : Ω) :
    (ℝ × ℝ) × (Fin (n + 1) → ℝ≥0∞) × (Fin (n + 1) → (ℝ × ℝ) ⊕ Unit) :=
  (ξ 0 ω, fun i => fire i.val ω, fun i => posAt ξ fire i.val ω)

/-- **The savanna piecewise-deterministic Markov process.** The process `ξ` starts from
`μ₀`, stays in `[0,1]^2`, follows the competition flow `π` between fires, jumps by `S`
at fires, and the waiting time to the next fire has, conditionally on the full pre-fire
history (the σ-algebra generated by the initial state, the fire times and the post-fire
positions through the last fire), the survival function `exp(-∫_0^t λ(π_s z) ds)` of the
source's equation (3), depending only on the current post-fire position `z`: the Markov
renewal property, with standard measurability regularity on `ξ` and the fire times. -/
def IsSavannaPDMP {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : ℝ≥0 → Ω → ℝ × ℝ) (fire : ℕ → Ω → ℝ≥0∞)
    (π : ℝ → ℝ × ℝ → ℝ × ℝ) (μ₀ : Measure (ℝ × ℝ)) : Prop :=
  p.IsFlow π ∧
  (∀ t, AEMeasurable (ξ t) P) ∧
  Measurable (Function.uncurry ξ) ∧
  (∀ n, Measurable (fire n)) ∧
  Measure.map (ξ 0) P = μ₀ ∧
  (∀ᵐ ω ∂P, ∀ t : ℝ≥0, ξ t ω ∈ stateSpace) ∧
  (∀ᵐ ω ∂P, fire 0 ω = 0 ∧
    ∀ n, fire n ω ≤ fire (n + 1) ω ∧ (fire n ω < ∞ → fire n ω < fire (n + 1) ω)) ∧
  (∀ᵐ ω ∂P, ∀ n : ℕ, ∀ t : ℝ≥0, fire n ω < (t : ℝ≥0∞) →
    (t : ℝ≥0∞) < fire (n + 1) ω →
    ξ t ω = π ((t : ℝ) - (fire n ω).toReal) (ξ (fire n ω).toNNReal ω)) ∧
  (∀ᵐ ω ∂P, ∀ n : ℕ, fire (n + 1) ω < ∞ →
    ξ (fire (n + 1) ω).toNNReal ω =
      p.jump (π ((fire (n + 1) ω).toReal - (fire n ω).toReal)
        (ξ (fire n ω).toNNReal ω))) ∧
  ∀ n : ℕ, ∀ t : ℝ≥0, ∀ᵐ ω ∂P,
    P[Set.indicator {ω' | fire n ω' + (t : ℝ≥0∞) < fire (n + 1) ω'} (1 : Ω → ℝ) |
      MeasurableSpace.comap (histAt ξ fire n) inferInstance] ω
    = match posAt ξ fire n ω with
      | Sum.inr () => 0
      | Sum.inl z => Real.exp (-(intervalIntegral (fun s => p.lam (π s z)) 0 (t : ℝ) volume))

end Params

end WantedExt.Biology.Ecology.TreeGrassFireWanted
