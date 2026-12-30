/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Half-time of a reaction driven by flux-limited chemotaxis

Rescaled planar Keller-Segel system with a flux limiter: chemotactic density `ρ1 ≥ 0` and
stationary attractant-producing density `ρ2 ≥ 0` satisfy `∂t ρ1 - Δρ1 + ∇·(ρ1 V) = -ε ρ1 ρ2`
and `∂t ρ2 = -ε ρ1 ρ2`, with chemotactic velocity `V = (∇c / |∇c|) Ψ(|∇c|)` for a smooth
non-decreasing flux limiter `Ψ : R+ → R+` that equals `χ z` on `[0, β - δ]`, stays at least
`χ z` on the buffer `(β - δ, β)` and saturates at `v0` for `z ≥ β` (`χβ = v0`). The chemical
is the Newtonian potential `c = σ⁻¹(-Δ)⁻¹ρ2`, pinned through its gradient. Initially `ρ2(·,0)`
lies between `2θ 1_{B(0,1-δ0)}` and
`2θ 1_{B(0,1)}` with `7πθ/4 ≤ ‖ρ2(·,0)‖1 ≤ 2πθ`, while `ρ1` has mass `M0` in `{|x| ≤ L}`
with only a negligible fraction in `{|x| ≤ L/2}` (no radial symmetry is assumed). With
`γ = θχ/σ` and half-time `τ = sup{t ≥ 0 : ∫ ρ2(x,t) dx ≥ πθ}`, under `v0 ≤ 1`, `γ`
sufficiently large and `M0 v0^2` sufficiently large compared to `θ`, with
`R0 = γ/(2v0) - 1`, there are universal thresholds and a universal constant `C` with
`τ ≤ C(1/v0^2 + 1/(εv0^2M0))` for `L ≤ v0^{-1}`,
`τ ≤ C(L/v0 + 1/(εv0^2M0))` for `v0^{-1} ≤ L ≤ R0`, and
`τ ≤ C(L^2/γ + γ/v0^2 + 1/(εv0^2M0))` for `R0 ≤ L`.

Sources: J. An, A. Kiselev, Y. Yao, "Reaction enhancement by flux-limited chemotaxis",
arXiv:2508.13704 (2025), Sections 1.2-1.3 (rescaling, initial conditions, half-time,
Theorem 1.1 and remarks), https://doi.org/10.48550/arXiv.2508.13704. Published version:
Journal of Mathematical Biology 92(4) (2026), article 57,
https://doi.org/10.1007/s00285-026-02383-5; locators refer to the arXiv version.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PatternFormation.ShearFlowChemotacticSearch
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Order.Interval.Set.Basic

@[expose] public section

namespace WantedExt.Biology.FluxLimitedChemotaxisHalftimeWanted

open MeasureTheory Filter Topology Set
open scoped ENNReal ContDiff

/-- Chemotactic velocity `(∇c / |∇c|) Ψ(|∇c|)`, set to `0` where `∇c = 0`: the value of the
continuous extension there for a limiter continuous at `0` with `Ψ(0) = 0`.
Sources: An, Kiselev and Yao, *Reaction enhancement by flux-limited chemotaxis*,
arXiv:2508.13704, §1.2. -/
noncomputable def chemotaxisVelocity (Ψ : ℝ → ℝ) (g : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  ShearFlowSearch.chemotaxisVelocity Ψ g

/-- Divergence of a planar vector field as the trace of its Fréchet derivative, with value `0`
at points where the field is not differentiable. -/
noncomputable def divergence2 (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ i : Fin 2, ((fderiv ℝ F x) (EuclideanSpace.single i 1)) i

/-- Flux limiter `Ψ : R+ → R+`: smooth and non-decreasing on `[0, ∞)`, vanishing at `0`,
linear `Ψ(z) = χz` on `[0, β - δ]` for some buffer `0 < δ < β`, bounded below by `χz` on the
buffer interval `(β - δ, β)`, and saturated `Ψ(z) = v0` on `[β, ∞)`, with `χβ = v0`. An, Kiselev
and Yao take `Ψ` smooth across the buffer with `δ ≪ β` ((1.4)).

Consequently `Ψ(z) ≥ min(χz, v0)` for `z ≥ 0`, by the linear, buffer and saturated ranges. -/
def IsFluxLimiter (Ψ : ℝ → ℝ) (χ v0 β : ℝ) : Prop :=
  ContDiffOn ℝ ∞ Ψ (Ici 0) ∧
  MonotoneOn Ψ (Ici 0) ∧
  Ψ 0 = 0 ∧
  (∀ z, 0 ≤ z → 0 ≤ Ψ z) ∧
  (∃ δ, 0 < δ ∧ δ < β ∧
    (∀ z, 0 ≤ z → z ≤ β - δ → Ψ z = χ * z) ∧
    (∀ z, β - δ < z → z < β → χ * z ≤ Ψ z)) ∧
  (∀ z, β ≤ z → Ψ z = v0) ∧
  χ * β = v0

/-- Classical solution of the rescaled flux-limited chemotaxis system on `R^2` for `t ≥ 0`:
nonnegative densities, `C^2` spatial regularity, time differentiability within `[0, ∞)`, the
pointwise equations `∂t ρ1 - Δρ1 + ∇·(ρ1 V) = -ε ρ1 ρ2` and `∂t ρ2 = -ε ρ1 ρ2` (with `V` the
velocity `(∇c / |∇c|) Ψ(|∇c|)`, set to `0` where `∇c = 0`, and the one-sided time derivative at
`t = 0`), and the
chemical pinned to the Newtonian potential `c = σ⁻¹(-Δ)⁻¹ρ2` through its gradient
`∇c = (2πσ)⁻¹ ∫ (ρ2 t y / ‖x - y‖²) (y - x) dy`, which fixes `c` up to an irrelevant
spatially constant term. Spatial continuity gives measurability, so the mass integrals are
meaningful. -/
def IsChemotaxisSolution (ε σ : ℝ) (Ψ : ℝ → ℝ)
    (ρ1 ρ2 c : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  (∀ t, 0 ≤ t → ∀ x, 0 ≤ ρ1 t x) ∧
  (∀ t, 0 ≤ t → ∀ x, 0 ≤ ρ2 t x) ∧
  (∀ t, 0 ≤ t → ContDiff ℝ 2 (ρ1 t)) ∧
  (∀ t, 0 ≤ t → ContDiff ℝ 2 (ρ2 t)) ∧
  (∀ t, 0 ≤ t → ContDiff ℝ 2 (c t)) ∧
  (∀ t, 0 ≤ t → ∀ x, DifferentiableWithinAt ℝ (fun s => ρ1 s x) (Ici 0) t) ∧
  (∀ t, 0 ≤ t → ∀ x, DifferentiableWithinAt ℝ (fun s => ρ2 s x) (Ici 0) t) ∧
  (∀ t, 0 ≤ t → ∀ x,
    derivWithin (fun s => ρ1 s x) (Ici 0) t - Laplacian.laplacian (ρ1 t) x +
    divergence2 (fun y => (ρ1 t y) • chemotaxisVelocity Ψ (gradient (c t) y)) x
    = -ε * ρ1 t x * ρ2 t x) ∧
  (∀ t, 0 ≤ t → ∀ x, derivWithin (fun s => ρ2 s x) (Ici 0) t = -ε * ρ1 t x * ρ2 t x) ∧
  (∀ t, 0 ≤ t → ∀ x, gradient (c t) x
    = (1 / (2 * Real.pi * σ)) • ∫ y, (ρ2 t y / ‖x - y‖ ^ 2) • (y - x))

/-- Initial condition for `ρ2`: `2θ 1_{B(0,1-δ0)} ≤ ρ2(·,0) ≤ 2θ 1_{B(0,1)}` pointwise with
`0 < δ0 < 1`, and `7πθ/4 ≤ ‖ρ2(·,0)‖1 ≤ 2πθ`. An, Kiselev and Yao assume `δ0` sufficiently
small to ensure the lower mass bound ((1.5)); here the mass bound itself is assumed. The masses
are integrals of nonnegative functions, with values in `[0, ∞]`. -/
def IsInitialRho2 (ρ2 : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (θ δ0 : ℝ) : Prop :=
  0 < δ0 ∧ δ0 < 1 ∧
  (∀ x, Set.indicator (Metric.ball 0 (1 - δ0)) (fun _ => 2 * θ) x ≤ ρ2 0 x ∧
    ρ2 0 x ≤ Set.indicator (Metric.ball 0 1) (fun _ => 2 * θ) x) ∧
  ENNReal.ofReal (7 * Real.pi * θ / 4) ≤ ∫⁻ x, ENNReal.ofReal (ρ2 0 x) ∧
  ∫⁻ x, ENNReal.ofReal (ρ2 0 x) ≤ ENNReal.ofReal (2 * Real.pi * θ)

/-- Initial condition for `ρ1`: mass `M0` in `{|x| ≤ L}` and at most a fraction `κ` of it in
`{|x| ≤ L/2}`. An, Kiselev and Yao state `∫_{|x|≤L/2} ρ1(·,0) ≪ M0` (negligible) ((1.5)); the
fraction `κ > 0` is one of the universal thresholds of the half-time theorem. No radial symmetry
is assumed. -/
def IsInitialRho1 (ρ1 : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (M0 L κ : ℝ) : Prop :=
  (∫⁻ x in Metric.closedBall 0 L, ENNReal.ofReal (ρ1 0 x) = ENNReal.ofReal M0) ∧
  (∫⁻ x in Metric.closedBall 0 (L / 2), ENNReal.ofReal (ρ1 0 x) ≤ ENNReal.ofReal (κ * M0))

/-- **Half-time of a reaction driven by flux-limited chemotaxis** (An-Kiselev-Yao, Theorem 1.1).
With `γ = θχ/σ` and `R0 = γ/(2v0) - 1`, under `v0 ≤ 1`, `γ` sufficiently large (source:
`γ ≫ 1`) and `M0 v0^2` sufficiently large compared to `θ` (source: `M0 v0^2 ≫ θ`), there
are universal thresholds `γ0, K, κ` (with `0 < κ`) and a universal constant `C > 0`,
independent of all parameters and solutions, such that whenever the mass `∫ ρ2(·,t)` is
still at least `πθ` at time `t ≥ 0`, `t ≤ C(1/v0^2 + 1/(εv0^2M0))` for `L ≤ v0^{-1}`,
`t ≤ C(L/v0 + 1/(εv0^2M0))` for `v0^{-1} ≤ L ≤ R0`, and
`t ≤ C(L^2/γ + γ/v0^2 + 1/(εv0^2M0))` for `R0 ≤ L`; in particular the half-time
`τ = sup{t ≥ 0 : ∫ ρ2(x,t) dx ≥ πθ}` is finite and satisfies these bounds. The hypotheses
are that the physical parameters are positive, `Ψ` is a flux limiter (`IsFluxLimiter`),
`(ρ1, ρ2, c)` is a classical solution (`IsChemotaxisSolution`), and the initial data satisfy
`IsInitialRho2` and `IsInitialRho1`; the source states no regularity class, and classical
regularity is assumed here. The comparison with the diffusion-only
half-time `τ_D` (Remarks after Theorem 1.1, citing prior work) is context and is not
formalized here.

Sources: J. An, A. Kiselev, Y. Yao, "Reaction enhancement by flux-limited chemotaxis",
arXiv:2508.13704 (2025), Section 1.2 (rescaling, initial conditions (1.5), rescaled system) and
Section 1.3 (half-time, Theorem 1.1 and remarks),
https://doi.org/10.48550/arXiv.2508.13704. Published version: Journal of Mathematical Biology
92(4) (2026), article 57, https://doi.org/10.1007/s00285-026-02383-5. -/
public theorem_wanted halfTime_le :
    ∃ (γ0 K κ C : ℝ), 0 < C ∧ 0 < κ ∧
    ∀ (v0 χ σ θ ε β M0 L γ R0 δ0 : ℝ) (Ψ : ℝ → ℝ)
      (ρ1 ρ2 c : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ),
      0 < v0 → v0 ≤ 1 → 0 < χ → 0 < σ → 0 < θ → 0 < ε → 0 < β → 0 < M0 → 0 < L →
      γ = θ * χ / σ → R0 = γ / (2 * v0) - 1 →
      γ0 ≤ γ → K * θ ≤ M0 * v0 ^ 2 →
      IsFluxLimiter Ψ χ v0 β → IsChemotaxisSolution ε σ Ψ ρ1 ρ2 c →
      IsInitialRho2 ρ2 θ δ0 → IsInitialRho1 ρ1 M0 L κ →
      (L ≤ v0⁻¹ → ∀ t, 0 ≤ t →
        ENNReal.ofReal (Real.pi * θ) ≤ ∫⁻ x, ENNReal.ofReal (ρ2 t x) →
        t ≤ C * (1 / v0 ^ 2 + 1 / (ε * v0 ^ 2 * M0))) ∧
      ((v0⁻¹ ≤ L ∧ L ≤ R0) → ∀ t, 0 ≤ t →
        ENNReal.ofReal (Real.pi * θ) ≤ ∫⁻ x, ENNReal.ofReal (ρ2 t x) →
        t ≤ C * (L / v0 + 1 / (ε * v0 ^ 2 * M0))) ∧
      (R0 ≤ L → ∀ t, 0 ≤ t →
        ENNReal.ofReal (Real.pi * θ) ≤ ∫⁻ x, ENNReal.ofReal (ρ2 t x) →
        t ≤ C * (L ^ 2 / γ + γ / v0 ^ 2 + 1 / (ε * v0 ^ 2 * M0)))

end WantedExt.Biology.FluxLimitedChemotaxisHalftimeWanted
