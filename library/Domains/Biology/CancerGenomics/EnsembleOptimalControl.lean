/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import MathlibExt.Analysis.ODE.GronwallIntegral

/-!
# Ensemble optimal control of drug dosing in a multi-clone tumour

The multi-clone drug-resistance model of Scagliotti, Scagliotti, Locati and Sottotetti. A tumour
consists of `n` clones `X = (X₁, …, Xₙ)` with total size `N = ∑ᵢ Xᵢ`; under a dose
`D(t) ∈ [0, D_max]`,

`Ẋᵢ = rᵢ (1 - N/K) (1 - 2 dᴵᵢ D / D_max) Xᵢ - dᵀᵢ Xᵢ + ∑ⱼ (Aᵢⱼ + Aᴵᵢⱼ D / D_max) Xⱼ`,

with `Xᵢ(0) = fᵢ N₀`. The model is control-affine, `Ẋ = F₀(X) + F₁(X) D`. Parameters
`θ = (r, K, dᴵ, dᵀ, A, Aᴵ, f, N₀)` are `Params n`; an uncertain parameter is a family
`P : Θ → Params n` over a compact space `Θ` carrying a probability measure `μ`, and the averaged
ensemble cost of a dose is `𝒥(D) = ∫_Θ ∫₀ᵀ ℓ(N_D^θ(t)) dt dμ(θ)` (`ensembleCost`).

Solutions are Carathéodory solutions (`IsSolution`): the integral equation on `[0, T]` with an
integrable right-hand side, for doses that are only measurable.

## Main results

* `field_apply`: the vector field `F₀ + D F₁` written out clone by clone.
* `total_field`: when the switching matrices have columns summing to zero, switching cancels in
  `Ṅ = ∑ᵢ (rᵢ (1 - N/K) (1 - 2 dᴵᵢ D / D_max) - dᵀᵢ) Xᵢ`.
* `IsSolution.mapsTo_stateSet`: for `K > 0`, nonnegative turnover rates, switching matrices with
  nonnegative off-diagonal entries and columns summing to zero, and a dose with values in
  `[0, D_max]` almost everywhere, every solution that starts in
  `Δ^θ = {X ≥ 0, ∑ᵢ Xᵢ ≤ K}` stays in `Δ^θ` on `[0, T]` (Lemma 2.1).
* `clip_sub_eq` and `projDoses_sub_ae_eq`: for an admissible dose `D`, any gradient `∇` and a
  step `η > 0`, projecting `D - η ∇` onto the admissible doses equals projecting `D + η v`, where
  `v` is the tangent-cone projection of `-∇` (Proposition 2.8), with the explicit projection
  formulas (2.26) and (2.27).
* `eLpNorm_sub_projDoses_le` and `eLpNorm_sub_projTangent_le`: for `v` square integrable on
  `[0, T]`, formula (2.26) (with `D_max ≥ 0`) gives a nearest admissible dose to `v` in
  `L²(0, T)`, and formula (2.27) (with `D_max > 0` and `D` admissible) gives a nearest point of
  the sign cone (2.25) of `D`.
* `ae_minimum_of_isMinOn`: for `T ≥ 0`, at a minimiser `D⋆` of a functional over the admissible
  doses whose one-sided directional derivatives are `∫₀ᵀ ψ (D' - D⋆)` for a `ψ` integrable on
  `[0, T]`, the dose minimises `ψ(t) v` over `v ∈ [0, D_max]` for almost every `t`, so that
  `D⋆ = 0` where `ψ > 0` and `D⋆ = D_max` where `ψ < 0` (`bangBang_of_minimum`).

`Domains.Biology.CancerGenomics.EnsembleOptimalControlGradient` proves the adjoint formula for the
cost derivative (`hasDerivAt_ensembleCost`). Three results remain in
`WantedExt.Biology.CancerGenomics.EnsembleOptimalControlWanted`: existence of an optimal dose,
convergence of optimal values and optimality of weak limit points of minimizers under weak-*
convergence of the parameter measures, and the bang-bang condition for an optimal dose.

## References

* A. Scagliotti, F. Scagliotti, L. D. Locati and F. Sottotetti, "Ensemble optimal control for
  managing drug resistance in cancer therapies", arXiv:2503.08927v3 (2026), Section 2:
  equations (1.3) and (2.1)–(2.8), (2.17), (2.23) and (2.25)–(2.27), Lemma 2.1,
  Proposition 2.5, Lemma 2.7, Proposition 2.8 and Remark 4,
  <https://doi.org/10.48550/arXiv.2503.08927>. Published as Bull. Math. Biol. 88 (2026), 92,
  <https://doi.org/10.1007/s11538-026-01661-z>.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology

namespace Domains.Biology.CancerGenomics.EnsembleOptimalControl

variable {n : ℕ}

/-- **Parameter vector of the multi-clone model.** `θ = (r, K, dᴵ, dᵀ, A, Aᴵ, f, N₀)`: the
logistic growth rates `rᵢ` (`r`), the common carrying capacity `K`, the drug sensitivities `dᴵᵢ`
(`dI`), the turnover rates `dᵀᵢ` (`dT`), the spontaneous and drug-induced switching matrices `A`
and `Aᴵ` (`AI`), whose entry `(i, j)` is the rate of switching from clone `j` to clone `i`, the
initial clone fractions `fᵢ` (`f`) and the initial tumour size `N₀`.

Source: A. Scagliotti, F. Scagliotti, L. D. Locati and F. Sottotetti, "Ensemble optimal control for
managing drug resistance in cancer therapies", arXiv:2503.08927v3, equation (1.3) and Section 2.1.
-/
structure Params (n : ℕ) where
  /-- Logistic growth rate of each clone before dosing. -/
  r : Fin n → ℝ
  /-- Carrying capacity shared by all clones. -/
  K : ℝ
  /-- Sensitivity of each clone's logistic growth term to the dose. -/
  dI : Fin n → ℝ
  /-- Turnover rate of each clone. -/
  dT : Fin n → ℝ
  /-- Spontaneous switching matrix: column `j` gives the contribution from clone `j`. -/
  A : Matrix (Fin n) (Fin n) ℝ
  /-- Drug-induced switching matrix, multiplied by the fraction of the maximum dose. -/
  AI : Matrix (Fin n) (Fin n) ℝ
  /-- Initial fraction of the tumour belonging to each clone. -/
  f : Fin n → ℝ
  /-- Total tumour size at time zero. -/
  N₀ : ℝ

/-- **Switching matrix.** A real `n × n` matrix `M` whose off-diagonal entries are nonnegative,
`0 ≤ M i j` for `i ≠ j`, and each of whose columns sums to zero, `∑ᵢ M i j = 0`.

Source: A. Scagliotti, F. Scagliotti, L. D. Locati and F. Sottotetti, "Ensemble optimal control for
managing drug resistance in cancer therapies", arXiv:2503.08927v3, equation (2.3). -/
def IsSwitchingMatrix (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i j, i ≠ j → 0 ≤ M i j) ∧ ∀ j, ∑ i, M i j = 0

/-- **Admissible parameter vector.** For bounds `K_min` and `K_max`, the parameter vector `θ`
has `rᵢ > 0`, `dᴵᵢ ≥ 0` and `dᵀᵢ ≥ 0` for every clone, switching matrices `A` and `Aᴵ`
(`IsSwitchingMatrix`), `fᵢ ≥ 0` with `∑ᵢ fᵢ = 1`, `K ∈ [K_min, K_max]` and `N₀ ∈ [0, K]`.

Source: A. Scagliotti, F. Scagliotti, L. D. Locati and F. Sottotetti, "Ensemble optimal control for
managing drug resistance in cancer therapies", arXiv:2503.08927v3, Section 2.1. -/
def Params.IsAdmissible (Kmin Kmax : ℝ) (p : Params n) : Prop :=
  (∀ i, 0 < p.r i) ∧ (∀ i, 0 ≤ p.dI i) ∧ (∀ i, 0 ≤ p.dT i) ∧ IsSwitchingMatrix p.A ∧
    IsSwitchingMatrix p.AI ∧ (∀ i, 0 ≤ p.f i) ∧ ∑ i, p.f i = 1 ∧ p.K ∈ Icc Kmin Kmax ∧
    p.N₀ ∈ Icc 0 p.K

/-- **Continuous parameter family.** A map `P : Θ → Params n` on a topological space all of
whose eight components `θ ↦ r`, `K`, `dᴵ`, `dᵀ`, `A`, `Aᴵ`, `f`, `N₀` are continuous.

Source: A. Scagliotti, F. Scagliotti, L. D. Locati and F. Sottotetti, "Ensemble optimal control for
managing drug resistance in cancer therapies", arXiv:2503.08927v3, Section 1, where the dynamics and
the initial condition depend continuously on the parameter `θ`. -/
def IsContinuousFamily {Θ : Type*} [TopologicalSpace Θ] (P : Θ → Params n) : Prop :=
  Continuous (fun θ => (P θ).r) ∧ Continuous (fun θ => (P θ).K) ∧
    Continuous (fun θ => (P θ).dI) ∧ Continuous (fun θ => (P θ).dT) ∧
    Continuous (fun θ => (P θ).A) ∧ Continuous (fun θ => (P θ).AI) ∧
    Continuous (fun θ => (P θ).f) ∧ Continuous (fun θ => (P θ).N₀)

/-- **Total tumour size.** `N = ∑ᵢ Xᵢ` for a state `X ∈ ℝⁿ`.

Source: A. Scagliotti, F. Scagliotti, L. D. Locati and F. Sottotetti, "Ensemble optimal control for
managing drug resistance in cancer therapies", arXiv:2503.08927v3, equation (1.3). -/
def total (x : Fin n → ℝ) : ℝ := ∑ i, x i

/-- **Drift field.** The dose-free part of the model,
`F₀(X)ᵢ = rᵢ (1 - N/K) Xᵢ - dᵀᵢ Xᵢ + ∑ⱼ Aᵢⱼ Xⱼ` with `N = ∑ⱼ Xⱼ`; Lean's `x / 0 = 0` makes
`1 - N/K = 1` when `K = 0`.

Source: A. Scagliotti, F. Scagliotti, L. D. Locati and F. Sottotetti, "Ensemble optimal control for
managing drug resistance in cancer therapies", arXiv:2503.08927v3, equation (2.1). -/
noncomputable def drift (p : Params n) (x : Fin n → ℝ) : Fin n → ℝ := fun i =>
  p.r i * (1 - total x / p.K) * x i - p.dT i * x i + ∑ j, p.A i j * x j

/-- **Control field.** The part of the model multiplying the dose,
`F₁(X)ᵢ = -rᵢ (1 - N/K) (2 dᴵᵢ / D_max) Xᵢ + ∑ⱼ (Aᴵᵢⱼ / D_max) Xⱼ` with `N = ∑ⱼ Xⱼ`; Lean's
`x / 0 = 0` applies to `N/K` and to the divisions by `D_max`.

Source: A. Scagliotti, F. Scagliotti, L. D. Locati and F. Sottotetti, "Ensemble optimal control for
managing drug resistance in cancer therapies", arXiv:2503.08927v3, equation (2.1). -/
noncomputable def controlField (Dmax : ℝ) (p : Params n) (x : Fin n → ℝ) : Fin n → ℝ := fun i =>
  -(p.r i * (1 - total x / p.K) * (2 * p.dI i / Dmax) * x i) + ∑ j, p.AI i j / Dmax * x j

/-- **Controlled vector field.** `F(X, d) = F₀(X) + d F₁(X)` for a state `X` and a dose value
`d`.

Source: A. Scagliotti, F. Scagliotti, L. D. Locati and F. Sottotetti, "Ensemble optimal control for
managing drug resistance in cancer therapies", arXiv:2503.08927v3, equation (2.1). -/
noncomputable def field (Dmax : ℝ) (p : Params n) (x : Fin n → ℝ) (d : ℝ) : Fin n → ℝ :=
  drift p x + d • controlField Dmax p x

/-- **Initial state.** `Xᵢ(0) = fᵢ N₀`.

Source: A. Scagliotti, F. Scagliotti, L. D. Locati and F. Sottotetti, "Ensemble optimal control for
managing drug resistance in cancer therapies", arXiv:2503.08927v3, equation (2.2). -/
def initialState (p : Params n) : Fin n → ℝ := fun i => p.f i * p.N₀

/-- **State set.** `Δ^θ = {X ∈ ℝⁿ : Xᵢ ≥ 0 for every i, ∑ᵢ Xᵢ ≤ K}`.

Source: A. Scagliotti, F. Scagliotti, L. D. Locati and F. Sottotetti, "Ensemble optimal control for
managing drug resistance in cancer therapies", arXiv:2503.08927v3, equation (2.4). -/
def stateSet (p : Params n) : Set (Fin n → ℝ) := {x | (∀ i, 0 ≤ x i) ∧ total x ≤ p.K}

/-- **Admissible doses.** `𝒰 = {D ∈ L²(0, T) : 0 ≤ D ≤ D_max a.e.}`: functions `D : ℝ → ℝ`
that are square integrable on `[0, T]` with `D t ∈ [0, D_max]` for almost every `t ∈ [0, T]`.

Source: A. Scagliotti, F. Scagliotti, L. D. Locati and F. Sottotetti, "Ensemble optimal control for
managing drug resistance in cancer therapies", arXiv:2503.08927v3, equation (2.6). -/
def admissibleDoses (T Dmax : ℝ) : Set (ℝ → ℝ) :=
  {D | MemLp D 2 (volume.restrict (Icc 0 T)) ∧
    ∀ᵐ t ∂(volume.restrict (Icc 0 T)), D t ∈ Icc 0 Dmax}

/-- **Carathéodory solution on `[0, T]`.** `X` solves `Ẋ = F(X, D)`, `X(0) = x₀` on `[0, T]`:
for each clone `i` the function `s ↦ F(X s, D s)ᵢ` is integrable on `[0, T]` and
`Xᵢ(t) = x₀ᵢ + ∫₀ᵗ F(X s, D s)ᵢ ds` for every `t ∈ [0, T]`.

Source: A. Scagliotti, F. Scagliotti, L. D. Locati and F. Sottotetti, "Ensemble optimal control for
managing drug resistance in cancer therapies", arXiv:2503.08927v3, equations (2.1) and (2.2). -/
def IsSolution (Dmax : ℝ) (p : Params n) (T : ℝ) (D : ℝ → ℝ) (x₀ : Fin n → ℝ)
    (X : ℝ → Fin n → ℝ) : Prop :=
  ∀ i, IntegrableOn (fun s => field Dmax p (X s) (D s) i) (Icc 0 T) ∧
    ∀ t ∈ Icc 0 T, X t i = x₀ i + ∫ s in (0 : ℝ)..t, field Dmax p (X s) (D s) i

/-- **Trajectory of a dose.** `X_D^θ`: Hilbert's choice
`ε X, IsSolution D_max p T D (initialState p) X`, a solution of `Ẋ = F(X, D)` on `[0, T]` from
`initialState` whenever one exists, and an unspecified function otherwise.

Source: A. Scagliotti, F. Scagliotti, L. D. Locati and F. Sottotetti, "Ensemble optimal control for
managing drug resistance in cancer therapies", arXiv:2503.08927v3, equations (2.1) and (2.2). -/
noncomputable def trajectory (Dmax : ℝ) (p : Params n) (T : ℝ) (D : ℝ → ℝ) :
    ℝ → Fin n → ℝ :=
  Classical.epsilon fun X => IsSolution Dmax p T D (initialState p) X

/-- **Averaged ensemble cost.** `𝒥(D) = ∫_Θ ∫₀ᵀ ℓ(N_D^θ(t)) dt dμ(θ)` for a measure `μ` on the
parameter space `Θ`, a parameter family `P`, a penalty `ℓ`, and `N_D^θ` the total size of
`trajectory D_max (P θ) T D`.

Source: A. Scagliotti, F. Scagliotti, L. D. Locati and F. Sottotetti, "Ensemble optimal control for
managing drug resistance in cancer therapies", arXiv:2503.08927v3, equation (2.8). -/
noncomputable def ensembleCost {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    (P : Θ → Params n) (Dmax T : ℝ) (ℓ : ℝ → ℝ) (D : ℝ → ℝ) : ℝ :=
  ∫ θ, (∫ t in (0 : ℝ)..T, ℓ (total (trajectory Dmax (P θ) T D t))) ∂μ

/-- **Adjoint right-hand side.** For a state `x`, a dose value `d` and a covector `g`
(written as `Fin n → ℝ`), the covector `ℓ'(N) 𝟏ᵀ + g ∂ₓF(x, d)` with components
`ℓ'(∑ᵢ xᵢ) + ∑ᵢ gᵢ (∂ₓF(x, d) eⱼ)ᵢ`, where `ℓ' = deriv ℓ` and `∂ₓF(x, d)` is the Fréchet
derivative at `x` of `y ↦ F(y, d) = F₀(y) + d F₁(y)`.

Source: A. Scagliotti, F. Scagliotti, L. D. Locati and F. Sottotetti, "Ensemble optimal control for
managing drug resistance in cancer therapies", arXiv:2503.08927v3, equation (2.17). -/
noncomputable def adjointRHS (Dmax : ℝ) (p : Params n) (ℓ : ℝ → ℝ) (x : Fin n → ℝ) (d : ℝ)
    (g : Fin n → ℝ) : Fin n → ℝ := fun j =>
  deriv ℓ (total x) + ∑ i, g i * fderiv ℝ (fun y => field Dmax p y d) x (Pi.single j 1) i

/-- **Backward adjoint equation.** `g` solves `ġ = -ℓ'(N) 𝟏ᵀ - g ∂ₓF(X, D)`, `g(T) = 0` along
`X` on `[0, T]` in integral form: each component of `s ↦ adjointRHS (X s) (D s) (g s)` is
integrable on `[0, T]` and `g(t) = ∫ₜᵀ adjointRHS (X s) (D s) (g s) ds` for `t ∈ [0, T]`.

Source: A. Scagliotti, F. Scagliotti, L. D. Locati and F. Sottotetti, "Ensemble optimal control for
managing drug resistance in cancer therapies", arXiv:2503.08927v3, equation (2.17). -/
def IsAdjoint (Dmax : ℝ) (p : Params n) (T : ℝ) (ℓ : ℝ → ℝ) (D : ℝ → ℝ)
    (X g : ℝ → Fin n → ℝ) : Prop :=
  ∀ j, IntegrableOn (fun s => adjointRHS Dmax p ℓ (X s) (D s) (g s) j) (Icc 0 T) ∧
    ∀ t ∈ Icc 0 T, g t j = ∫ s in t..T, adjointRHS Dmax p ℓ (X s) (D s) (g s) j

/-- **Ensemble switching function.** `ψ(t) = ∫_Θ g^θ(t) F₁^θ(X_D^θ(t)) dμ(θ)` for a family of
covectors `g : Θ → ℝ → (Fin n → ℝ)`, where `X_D^θ = trajectory D_max (P θ) T D` and the pairing
is `∑ᵢ g^θ(t)ᵢ F₁^θ(X_D^θ(t))ᵢ`.

Source: A. Scagliotti, F. Scagliotti, L. D. Locati and F. Sottotetti, "Ensemble optimal control for
managing drug resistance in cancer therapies", arXiv:2503.08927v3, equation (2.23) and Remark 4. -/
noncomputable def switchingFunction {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    (P : Θ → Params n) (Dmax T : ℝ) (D : ℝ → ℝ) (g : Θ → ℝ → Fin n → ℝ) (t : ℝ) : ℝ :=
  ∫ θ, ∑ i, g θ t i * controlField Dmax (P θ) (trajectory Dmax (P θ) T D t) i ∂μ

/-- **Weak convergence in `L²(0, T)`.** `Dₖ ⇀ D`: `D` is square integrable on `[0, T]` and
`∫₀ᵀ Dₖ φ → ∫₀ᵀ D φ` for every `φ` square integrable on `[0, T]`.

Source: A. Scagliotti, F. Scagliotti, L. D. Locati and F. Sottotetti, "Ensemble optimal control for
managing drug resistance in cancer therapies", arXiv:2503.08927v3, Theorem 2.2. -/
def WeakL2Tendsto (T : ℝ) (Ds : ℕ → ℝ → ℝ) (D : ℝ → ℝ) : Prop :=
  MemLp D 2 (volume.restrict (Icc 0 T)) ∧
    ∀ φ : ℝ → ℝ, MemLp φ 2 (volume.restrict (Icc 0 T)) →
      Tendsto (fun k => ∫ t in Icc 0 T, Ds k t * φ t) atTop (𝓝 (∫ t in Icc 0 T, D t * φ t))

/-- **Clipping to the dose range.** `max(min(v, D_max), 0)` for `v ∈ ℝ`.

Source: A. Scagliotti, F. Scagliotti, L. D. Locati and F. Sottotetti, "Ensemble optimal control for
managing drug resistance in cancer therapies", arXiv:2503.08927v3, equation (2.26). -/
def clip (Dmax v : ℝ) : ℝ := max (min v Dmax) 0

/-- **Tangent-cone formula at one time.** For a dose value `d` and `v ∈ ℝ`,
`max(v, 0) 𝟙{d = 0} + min(v, 0) 𝟙{d = D_max} + v 𝟙{0 < d < D_max}`.

Source: A. Scagliotti, F. Scagliotti, L. D. Locati and F. Sottotetti, "Ensemble optimal control for
managing drug resistance in cancer therapies", arXiv:2503.08927v3, equation (2.27). -/
noncomputable def tangentProj (Dmax d v : ℝ) : ℝ :=
  (if d = 0 then max v 0 else 0) + (if d = Dmax then min v 0 else 0) +
    (if 0 < d ∧ d < Dmax then v else 0)

/-- **Clipped control.** The pointwise formula (2.26), `t ↦ max(min(v(t), D_max), 0)`
(`clip`).

Source: A. Scagliotti, F. Scagliotti, L. D. Locati and F. Sottotetti, "Ensemble optimal control for
managing drug resistance in cancer therapies", arXiv:2503.08927v3, equation (2.26). -/
def projDoses (Dmax : ℝ) (v : ℝ → ℝ) : ℝ → ℝ := fun t => clip Dmax (v t)

/-- **Tangent-cone formula for a control.** The pointwise formula (2.27),
`t ↦ tangentProj D_max (D t) (v t)`.

Source: A. Scagliotti, F. Scagliotti, L. D. Locati and F. Sottotetti, "Ensemble optimal control for
managing drug resistance in cancer therapies", arXiv:2503.08927v3, equation (2.27). -/
noncomputable def projTangent (Dmax : ℝ) (D v : ℝ → ℝ) : ℝ → ℝ := fun t =>
  tangentProj Dmax (D t) (v t)

/-- **Sign cone at a dose.** The set (2.25): functions `v` square integrable on `[0, T]` with
`v t ≤ 0` where `D t = D_max` and `v t ≥ 0` where `D t = 0`, for almost every `t ∈ [0, T]`.

Source: A. Scagliotti, F. Scagliotti, L. D. Locati and F. Sottotetti, "Ensemble optimal control for
managing drug resistance in cancer therapies", arXiv:2503.08927v3, equation (2.25). -/
def signCone (T Dmax : ℝ) (D : ℝ → ℝ) : Set (ℝ → ℝ) :=
  {v | MemLp v 2 (volume.restrict (Icc 0 T)) ∧
    ∀ᵐ t ∂(volume.restrict (Icc 0 T)), (D t = Dmax → v t ≤ 0) ∧ (D t = 0 → 0 ≤ v t)}

/-! ### The vector field -/

/-- **The controlled field clone by clone.** For every state `X`, dose value `d` and clone `i`,
`F(X, d)ᵢ = rᵢ (1 - N/K) (1 - 2 dᴵᵢ d / D_max) Xᵢ - dᵀᵢ Xᵢ + ∑ⱼ (Aᵢⱼ + Aᴵᵢⱼ d / D_max) Xⱼ`
with `N = ∑ⱼ Xⱼ`.

Source: A. Scagliotti, F. Scagliotti, L. D. Locati and F. Sottotetti, "Ensemble optimal control for
managing drug resistance in cancer therapies", arXiv:2503.08927v3, equations (1.3) and (2.1). -/
theorem field_apply (Dmax : ℝ) (p : Params n) (x : Fin n → ℝ) (d : ℝ) (i : Fin n) :
    field Dmax p x d i = p.r i * (1 - total x / p.K) * (1 - 2 * p.dI i / Dmax * d) * x i -
      p.dT i * x i + ∑ j, (p.A i j + p.AI i j / Dmax * d) * x j := by
  have h : ∑ j, (p.A i j + p.AI i j / Dmax * d) * x j =
      ∑ j, p.A i j * x j + d * ∑ j, p.AI i j / Dmax * x j := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h]
  simp only [field, drift, controlField, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- **Switching conserves cells.** If every column of `M` sums to zero, then
`∑ᵢ ∑ⱼ Mᵢⱼ xⱼ = 0` for every `x ∈ ℝⁿ`.

Source: A. Scagliotti, F. Scagliotti, L. D. Locati and F. Sottotetti, "Ensemble optimal control for
managing drug resistance in cancer therapies", arXiv:2503.08927v3, equation (2.3) and the proof of
Lemma 2.1. -/
theorem sum_mulVec_eq_zero {M : Matrix (Fin n) (Fin n) ℝ} (hM : ∀ j, ∑ i, M i j = 0)
    (x : Fin n → ℝ) : ∑ i, ∑ j, M i j * x j = 0 := by
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun j _ => by rw [← Finset.sum_mul, hM j, zero_mul]

/-- **Total-size equation.** If the columns of `A` and of `Aᴵ` sum to zero, then for every
state `X` and dose value `d` the total `∑ᵢ F(X, d)ᵢ` equals
`∑ᵢ (rᵢ (1 - N/K) (1 - 2 dᴵᵢ d / D_max) - dᵀᵢ) Xᵢ` with `N = ∑ⱼ Xⱼ`.

Source: A. Scagliotti, F. Scagliotti, L. D. Locati and F. Sottotetti, "Ensemble optimal control for
managing drug resistance in cancer therapies", arXiv:2503.08927v3, proof of Lemma 2.1 (Appendix A).
-/
theorem total_field {Dmax : ℝ} {p : Params n} (hA : ∀ j, ∑ i, p.A i j = 0)
    (hAI : ∀ j, ∑ i, p.AI i j = 0) (x : Fin n → ℝ) (d : ℝ) :
    total (field Dmax p x d) =
      ∑ i, (p.r i * (1 - total x / p.K) * (1 - 2 * p.dI i / Dmax * d) - p.dT i) * x i := by
  have hc : ∀ j, ∑ i, (p.A i j + p.AI i j / Dmax * d) = 0 := fun j => by
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div, hA j, hAI j]
    ring
  have hz : ∑ i, ∑ j, (p.A i j + p.AI i j / Dmax * d) * x j = 0 :=
    sum_mulVec_eq_zero (M := fun i j => p.A i j + p.AI i j / Dmax * d) hc x
  have : total (field Dmax p x d) = ∑ i, ((p.r i * (1 - total x / p.K) *
      (1 - 2 * p.dI i / Dmax * d) - p.dT i) * x i) +
      ∑ i, ∑ j, (p.A i j + p.AI i j / Dmax * d) * x j := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [field_apply]
    ring
  rw [this, hz, add_zero]

/-! ### Invariance of the state set -/

/-- A dose value in `[0, D_max]` divided by `D_max` lies in `[0, 1]`. -/
private theorem div_mem_unit {d Dmax : ℝ} (hd : d ∈ Icc 0 Dmax) : d / Dmax ∈ Icc 0 1 :=
  ⟨div_nonneg hd.1 (hd.1.trans hd.2), div_le_one_of_le₀ hd.2 (hd.1.trans hd.2)⟩

private theorem neg_mul_le_abs_mul {c x : ℝ} (h : 0 ≤ c ∨ x ≤ 0) :
    -(c * x) ≤ |c| * max (-x) 0 := by
  rcases le_or_gt x 0 with hx | hx
  · rw [max_eq_left (by linarith)]
    nlinarith [le_abs_self c]
  · rcases h with hc | hc
    · rw [max_eq_right (by linarith)]
      nlinarith
    · linarith

/-- Gronwall's inequality for negative parts: functions given by integral equations whose
right-hand sides are at least minus a multiple of the total negative part where they are
negative stay nonnegative. -/
private theorem nonneg_of_negPart_bound {m : ℕ} {T C : ℝ} {u v : Fin m → ℝ → ℝ} (hC : 0 ≤ C)
    (hv : ∀ i, IntegrableOn (v i) (Icc 0 T))
    (hu : ∀ i, ∀ t ∈ Icc 0 T, u i t = u i 0 + ∫ s in (0 : ℝ)..t, v i s)
    (h0 : ∀ i, 0 ≤ u i 0)
    (hb : ∀ᵐ s, s ∈ Ioo 0 T → ∀ i, u i s < 0 → -v i s ≤ C * ∑ j, max (-u j s) 0) :
    ∀ t ∈ Icc 0 T, ∀ i, 0 ≤ u i t := by
  intro t ht
  have hT : 0 ≤ T := ht.1.trans ht.2
  have h0T : (0 : ℝ) ∈ uIcc 0 T := by rw [uIcc_of_le hT]; exact ⟨le_rfl, hT⟩
  set φ : Fin m → ℝ → ℝ := fun i x => max (-u i x) 0 with hφ
  have hvi : ∀ i, IntervalIntegrable (v i) volume 0 T := fun i =>
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr (hv i)
  have hφac : ∀ i, AbsolutelyContinuousOnInterval (φ i) 0 T := by
    intro i
    have hL : LipschitzWith 1 (fun x : ℝ => max (-(u i 0 + x)) 0) := by
      refine LipschitzWith.of_dist_le_mul fun x y => ?_
      simp only [Real.dist_eq, NNReal.coe_one, one_mul]
      calc |max (-(u i 0 + x)) 0 - max (-(u i 0 + y)) 0|
          ≤ |-(u i 0 + x) - -(u i 0 + y)| := abs_max_sub_max_le_abs _ _ _
        _ = |x - y| := by rw [show -(u i 0 + x) - -(u i 0 + y) = -(x - y) by ring, abs_neg]
    refine (hL.comp_absolutelyContinuousOnInterval
      ((hvi i).absolutelyContinuousOnInterval_intervalIntegral h0T)).congr ?_
    intro x hx
    rw [uIcc_of_le hT] at hx
    simp only [Function.comp_apply, φ, hu i x hx]
  have hφcont : ∀ i, ContinuousOn (φ i) (Icc 0 T) := fun i => by
    simpa [uIcc_of_le hT] using (hφac i).continuousOn
  have hwcont : ContinuousOn (fun x => ∑ j, φ j x) (Icc 0 T) :=
    continuousOn_finsetSum _ fun j _ => hφcont j
  have hwnn : ∀ x, 0 ≤ ∑ j, φ j x := fun x => Finset.sum_nonneg fun j _ => le_max_right _ _
  have hder : ∀ i, ∀ᵐ s, s ∈ Ioo 0 T → deriv (φ i) s ≤ C * ∑ j, φ j s := by
    intro i
    filter_upwards [(hvi i).ae_hasDerivAt_integral, hb] with s hs hbs hsT
    have hsI : s ∈ uIcc 0 T := by rw [uIcc_of_le hT]; exact Ioo_subset_Icc_self hsT
    have hu' : HasDerivAt (u i) (v i s) s := by
      have hev : u i =ᶠ[𝓝 s] fun x => u i 0 + ∫ y in (0 : ℝ)..x, v i y := by
        filter_upwards [Ioo_mem_nhds hsT.1 hsT.2] with x hx
        exact hu i x (Ioo_subset_Icc_self hx)
      exact ((hs hsI 0 h0T).const_add (u i 0)).congr_of_eventuallyEq hev
    have hsum : 0 ≤ C * ∑ j, φ j s := mul_nonneg hC (hwnn s)
    rcases lt_trichotomy (u i s) 0 with hneg | hzero | hpos
    · have hev : φ i =ᶠ[𝓝 s] fun x => -u i x := by
        filter_upwards [hu'.continuousAt.eventually (gt_mem_nhds hneg)] with x hx
        exact max_eq_left (by linarith)
      rw [(hu'.neg.congr_of_eventuallyEq hev).deriv]
      exact hbs hsT i hneg
    · have hmin : IsLocalMin (φ i) s := Eventually.of_forall fun x => by
        simp only [φ, hzero, neg_zero, max_self]
        exact le_max_right _ _
      rw [hmin.deriv_eq_zero]
      exact hsum
    · have hev : φ i =ᶠ[𝓝 s] fun _ => (0 : ℝ) := by
        filter_upwards [hu'.continuousAt.eventually (lt_mem_nhds hpos)] with x hx
        exact max_eq_right (by linarith)
      rw [hev.deriv_eq, deriv_const]
      exact hsum
  have hne : ∀ᵐ x : ℝ, x ≠ T := by simp [ae_iff, measure_singleton]
  have hφle : ∀ i, ∀ t ∈ Icc 0 T, φ i t ≤ C * ∫ s in (0 : ℝ)..t, ∑ j, φ j s := by
    intro i t ht
    have hsub : uIcc 0 t ⊆ uIcc 0 T := by
      rw [uIcc_of_le ht.1, uIcc_of_le hT]
      exact Icc_subset_Icc le_rfl ht.2
    have hac := (hφac i).mono hsub
    have h1 := hac.integral_deriv_eq_sub
    have hφ0 : φ i 0 = 0 := max_eq_right (by linarith [h0 i])
    have hint2 : IntervalIntegrable (fun x => C * ∑ j, φ j x) volume 0 t := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le ht.1]
      exact (continuousOn_const.mul hwcont).mono (Icc_subset_Icc le_rfl ht.2)
    have hmono : ∫ x in (0 : ℝ)..t, deriv (φ i) x ≤ ∫ x in (0 : ℝ)..t, C * ∑ j, φ j x := by
      refine intervalIntegral.integral_mono_ae_restrict ht.1 hac.intervalIntegrable_deriv
        hint2 ?_
      have hIoo : ∀ᵐ x ∂(volume.restrict (Icc 0 t)), x ∈ Ioo 0 T → deriv (φ i) x ≤
          C * ∑ j, φ j x := ae_restrict_of_ae (hder i)
      have hne' : ∀ᵐ x ∂(volume.restrict (Icc 0 t)), x ≠ T := ae_restrict_of_ae hne
      have hne0 : ∀ᵐ x ∂(volume.restrict (Icc 0 t)), x ≠ 0 :=
        ae_restrict_of_ae (by simp [ae_iff, measure_singleton])
      have hmem : ∀ᵐ x ∂(volume.restrict (Icc 0 t)), x ∈ Icc 0 t :=
        ae_restrict_mem measurableSet_Icc
      filter_upwards [hIoo, hne', hne0, hmem] with x hx hxT hx0 hxI
      exact hx ⟨lt_of_le_of_ne hxI.1 (Ne.symm hx0), lt_of_le_of_ne (hxI.2.trans ht.2) hxT⟩
    rw [intervalIntegral.integral_const_mul] at hmono
    linarith
  have hw : ∀ t ∈ Icc 0 T, (∑ j, φ j t) ≤ 0 + (m * C) * ∫ s in (0 : ℝ)..t, ∑ j, φ j s := by
    intro t ht
    calc ∑ j, φ j t ≤ ∑ _j : Fin m, C * ∫ s in (0 : ℝ)..t, ∑ j, φ j s :=
          Finset.sum_le_sum fun j _ => hφle j t ht
      _ = 0 + (m * C) * ∫ s in (0 : ℝ)..t, ∑ j, φ j s := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have hG := MathlibExt.Analysis.ODE.le_mul_exp_of_le_add_integral
    (mul_nonneg (Nat.cast_nonneg m) hC) (hwcont.integrableOn_Icc) (fun x _ => hwnn x) hw t ht
  rw [zero_mul] at hG
  intro i
  have hi : φ i t ≤ ∑ j, φ j t :=
    Finset.single_le_sum (f := fun j => φ j t) (fun j _ => le_max_right _ _) (Finset.mem_univ i)
  have : max (-u i t) 0 ≤ 0 := hi.trans hG
  linarith [le_max_left (-u i t) 0]

/-- A Carathéodory solution is continuous on `[0, T]`: each coordinate is its initial value plus
an indefinite integral of an integrable function. No continuity of the dose is required. -/
theorem IsSolution.continuousOn {Dmax T : ℝ} {p : Params n} {D : ℝ → ℝ}
    {x₀ : Fin n → ℝ} {X : ℝ → Fin n → ℝ} (hX : IsSolution Dmax p T D x₀ X) (hT : 0 ≤ T) :
    ContinuousOn X (Icc 0 T) := by
  refine continuousOn_pi.mpr fun i => ?_
  have hc := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := 0) (b := T)
    (f := fun s => field Dmax p (X s) (D s) i) (by rw [uIcc_of_le hT]; exact (hX i).1)
  rw [uIcc_of_le hT] at hc
  exact (continuousOn_const.add hc).congr fun t ht => (hX i).2 t ht

private theorem abs_one_sub_le {a b B : ℝ} (hb : |b| ≤ B) :
    |1 - a * b| ≤ 1 + |a| * B := by
  calc |1 - a * b| ≤ |1| + |a * b| := abs_sub _ _
    _ = 1 + |a| * |b| := by rw [abs_one, abs_mul]
    _ ≤ 1 + |a| * B := by gcongr

/-- The lower bound behind positivity: where a clone is negative, minus its rate is at most a
constant times the total negative part. -/
private theorem neg_field_le {Dmax B : ℝ} {p : Params n} (hK : 0 < p.K)
    (hA : ∀ i j, i ≠ j → 0 ≤ p.A i j) (hAI : ∀ i j, i ≠ j → 0 ≤ p.AI i j) {x : Fin n → ℝ}
    {d : ℝ} (hx : ∀ j, |x j| ≤ B) (hd : d ∈ Icc 0 Dmax) {i : Fin n} (hxi : x i < 0) :
    -field Dmax p x d i ≤ ((∑ k, (|p.r k| * (1 + n * B / p.K) * (1 + 2 * |p.dI k|) +
      |p.dT k|)) + ∑ k, ∑ l, (|p.A k l| + |p.AI k l|)) * ∑ j, max (-x j) 0 := by
  set q := d / Dmax with hq
  have hq01 := div_mem_unit hd
  set Ca := ∑ k, (|p.r k| * (1 + n * B / p.K) * (1 + 2 * |p.dI k|) + |p.dT k|)
  set Cc := ∑ k, ∑ l, (|p.A k l| + |p.AI k l|)
  set w := ∑ j, max (-x j) 0
  have hwnn : ∀ j, 0 ≤ max (-x j) 0 := fun j => le_max_right _ _
  have hB : 0 ≤ B := (abs_nonneg _).trans (hx i)
  have htot : |total x| ≤ n * B := by
    calc |total x| ≤ ∑ j, |x j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin n, B := Finset.sum_le_sum fun j _ => hx j
      _ = n * B := by simp
  have hfa := field_apply Dmax p x d i
  set α := p.r i * (1 - total x / p.K) * (1 - 2 * p.dI i / Dmax * d) - p.dT i with hα
  have hform : field Dmax p x d i =
      α * x i + ∑ j, (p.A i j + p.AI i j * q) * x j := by
    rw [hfa, hα, hq]
    have : ∀ j, p.AI i j / Dmax * d = p.AI i j * (d / Dmax) := fun j => by ring
    simp only [this]
    ring
  have hαb : |α| ≤ Ca := by
    have h1 : |1 - total x / p.K| ≤ 1 + n * B / p.K := by
      have := abs_one_sub_le (a := p.K⁻¹) (b := total x) htot
      rw [abs_inv, abs_of_pos hK] at this
      simpa [div_eq_inv_mul, mul_comm] using this
    have h2 : |1 - 2 * p.dI i / Dmax * d| ≤ 1 + 2 * |p.dI i| := by
      have hq' : |q| ≤ 1 := by rw [abs_of_nonneg hq01.1]; exact hq01.2
      have := abs_one_sub_le (a := 2 * p.dI i) (b := q) hq'
      rw [abs_mul, abs_two, mul_one] at this
      rw [show 2 * p.dI i / Dmax * d = 2 * p.dI i * q by rw [hq]; ring]
      exact this
    have hle : |α| ≤ |p.r i| * (1 + n * B / p.K) * (1 + 2 * |p.dI i|) + |p.dT i| := by
      calc |α| ≤ |p.r i * (1 - total x / p.K) * (1 - 2 * p.dI i / Dmax * d)| + |p.dT i| :=
            abs_sub _ _
        _ = |p.r i| * |1 - total x / p.K| * |1 - 2 * p.dI i / Dmax * d| + |p.dT i| := by
            rw [abs_mul, abs_mul]
        _ ≤ |p.r i| * (1 + n * B / p.K) * (1 + 2 * |p.dI i|) + |p.dT i| := by gcongr
    exact hle.trans (Finset.single_le_sum
      (f := fun k => |p.r k| * (1 + n * B / p.K) * (1 + 2 * |p.dI k|) + |p.dT k|)
      (fun k _ => by positivity) (Finset.mem_univ i))
  have hcb : ∀ j, |p.A i j + p.AI i j * q| ≤ Cc := by
    intro j
    have h1 : |p.A i j + p.AI i j * q| ≤ |p.A i j| + |p.AI i j| := by
      calc |p.A i j + p.AI i j * q| ≤ |p.A i j| + |p.AI i j * q| := abs_add_le _ _
        _ = |p.A i j| + |p.AI i j| * q := by rw [abs_mul, abs_of_nonneg hq01.1]
        _ ≤ |p.A i j| + |p.AI i j| * 1 := by gcongr; exact hq01.2
        _ = |p.A i j| + |p.AI i j| := by ring
    have h2 : |p.A i j| + |p.AI i j| ≤ ∑ l, (|p.A i l| + |p.AI i l|) :=
      Finset.single_le_sum (f := fun l => |p.A i l| + |p.AI i l|) (fun l _ => by positivity)
        (Finset.mem_univ j)
    have h3 : ∑ l, (|p.A i l| + |p.AI i l|) ≤ Cc :=
      Finset.single_le_sum (f := fun k => ∑ l, (|p.A k l| + |p.AI k l|))
        (fun k _ => Finset.sum_nonneg fun l _ => by positivity) (Finset.mem_univ i)
    exact h1.trans (h2.trans h3)
  have hterm : ∀ j, -((p.A i j + p.AI i j * q) * x j) ≤ Cc * max (-x j) 0 := by
    intro j
    have hor : 0 ≤ p.A i j + p.AI i j * q ∨ x j ≤ 0 := by
      by_cases hij : i = j
      · subst hij; exact Or.inr hxi.le
      · exact Or.inl (add_nonneg (hA i j hij) (mul_nonneg (hAI i j hij) hq01.1))
    exact (neg_mul_le_abs_mul hor).trans (mul_le_mul_of_nonneg_right (hcb j) (hwnn j))
  have hdiag : -(α * x i) ≤ Ca * w := by
    calc -(α * x i) ≤ |α| * max (-x i) 0 := neg_mul_le_abs_mul (Or.inr hxi.le)
      _ ≤ Ca * max (-x i) 0 := mul_le_mul_of_nonneg_right hαb (hwnn i)
      _ ≤ Ca * w := mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (f := fun j => max (-x j) 0) (fun j _ => hwnn j)
            (Finset.mem_univ i)) ((abs_nonneg α).trans hαb)
  have hoff : -∑ j, (p.A i j + p.AI i j * q) * x j ≤ Cc * w := by
    rw [← Finset.sum_neg_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => hterm j
  rw [hform]
  linarith

/-- **Invariance of the state set** (Scagliotti et al., Lemma 2.1). Let `K > 0`, let every
turnover rate be nonnegative, `dᵀᵢ ≥ 0`, and let the switching matrices `A` and `Aᴵ` have
nonnegative off-diagonal entries and columns summing to zero (`IsSwitchingMatrix`). Let the dose
`D` take values in `[0, D_max]` for almost every `t ∈ [0, T]`, and let `X` solve
`Ẋ = F(X, D)`, `X(0) = x₀` on `[0, T]` (`IsSolution`) with `x₀ ∈ Δ^θ` (`stateSet`). Then
`X(t) ∈ Δ^θ`, that is `Xᵢ(t) ≥ 0` for every clone and `∑ᵢ Xᵢ(t) ≤ K`, for every `t ∈ [0, T]`.

Source: A. Scagliotti, F. Scagliotti, L. D. Locati and F. Sottotetti, "Ensemble optimal control for
managing drug resistance in cancer therapies", arXiv:2503.08927v3, Lemma 2.1 and its proof in
Appendix A. -/
theorem IsSolution.mapsTo_stateSet {Dmax T : ℝ} {p : Params n} {D : ℝ → ℝ}
    {x₀ : Fin n → ℝ} {X : ℝ → Fin n → ℝ} (hK : 0 < p.K) (hdT : ∀ i, 0 ≤ p.dT i)
    (hA : IsSwitchingMatrix p.A) (hAI : IsSwitchingMatrix p.AI)
    (hD : ∀ᵐ t ∂(volume.restrict (Icc 0 T)), D t ∈ Icc 0 Dmax) (hx₀ : x₀ ∈ stateSet p)
    (hX : IsSolution Dmax p T D x₀ X) : ∀ t ∈ Icc 0 T, X t ∈ stateSet p := by
  intro t ht
  have hT : 0 ≤ T := ht.1.trans ht.2
  have hX0 : X 0 = x₀ := funext fun i => by
    simpa using (hX i).2 0 ⟨le_rfl, hT⟩
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (hX.continuousOn hT)
  have hBj : ∀ s ∈ Icc 0 T, ∀ j, |X s j| ≤ B := fun s hs j =>
    (norm_le_pi_norm (X s) j).trans (hB s hs)
  have hD' : ∀ᵐ s, s ∈ Ioo 0 T → D s ∈ Icc 0 Dmax := by
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hD] with s hs hsT
    exact hs (Ioo_subset_Icc_self hsT)
  set Cst := (∑ k, (|p.r k| * (1 + n * B / p.K) * (1 + 2 * |p.dI k|) + |p.dT k|)) +
    ∑ k, ∑ l, (|p.A k l| + |p.AI k l|) with hCst
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 ⟨le_rfl, hT⟩)
  have hCst0 : 0 ≤ Cst := by
    refine add_nonneg (Finset.sum_nonneg fun k _ => by positivity)
      (Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ => by positivity)
  -- Step 1: every clone stays nonnegative.
  have hpos : ∀ s ∈ Icc 0 T, ∀ i, 0 ≤ X s i := by
    refine nonneg_of_negPart_bound (u := fun i s => X s i)
      (v := fun i s => field Dmax p (X s) (D s) i) hCst0 (fun i => (hX i).1) ?_ ?_ ?_
    · intro i s hs
      rw [hX0]
      exact (hX i).2 s hs
    · intro i
      rw [hX0]
      exact hx₀.1 i
    · filter_upwards [hD'] with s hs hsT i hneg
      exact neg_field_le hK hA.1 hAI.1 (hBj s (Ioo_subset_Icc_self hsT)) (hs hsT) hneg
  -- Step 2: the total size stays below `K`.
  set Cb := ∑ k, |p.r k| * (1 + 2 * |p.dI k|) * B with hCb
  have hCb0 : 0 ≤ Cb := Finset.sum_nonneg fun k _ => by positivity
  have htot : ∀ s ∈ Icc 0 T, ∀ _ : Fin 1, 0 ≤ p.K - total (X s) := by
    refine nonneg_of_negPart_bound (u := fun _ s => p.K - total (X s))
      (v := fun _ s => -total (field Dmax p (X s) (D s))) (div_nonneg hCb0 hK.le) ?_ ?_ ?_ ?_
    · intro _
      exact (integrable_finsetSum _ fun i _ => (hX i).1).neg
    · intro _ s hs
      have hsum : total (X s) = total (X 0) + ∫ y in (0 : ℝ)..s,
          total (field Dmax p (X y) (D y)) := by
        simp only [total]
        rw [intervalIntegral.integral_finsetSum]
        · rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hX0]
          exact (hX i).2 s hs
        · intro i _
          exact (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
            ((hX i).1.mono_set (Icc_subset_Icc le_rfl hs.2))
      rw [hsum, intervalIntegral.integral_neg]
      ring
    · intro _
      rw [hX0]
      linarith [hx₀.2]
    · filter_upwards [hD'] with s hs hsT _ hneg
      have hsI := Ioo_subset_Icc_self hsT
      have hd := hs hsT
      have hq01 := div_mem_unit hd
      set x := X s
      have hxB := hBj s hsI
      have hxnn := hpos s hsI
      rw [Fin.sum_univ_one, total_field hA.2 hAI.2, neg_neg]
      have hgt : p.K < total x := by linarith
      rw [max_eq_left (by linarith)]
      set b := ∑ i, p.r i * (1 - 2 * p.dI i / Dmax * D s) * x i with hb
      have hsplit : ∑ i, (p.r i * (1 - total x / p.K) * (1 - 2 * p.dI i / Dmax * D s) -
          p.dT i) * x i = (1 - total x / p.K) * b - ∑ i, p.dT i * x i := by
        rw [hb, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      have hbb : |b| ≤ Cb := by
        calc |b| ≤ ∑ i, |p.r i * (1 - 2 * p.dI i / Dmax * D s) * x i| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i, |p.r i| * (1 + 2 * |p.dI i|) * B := by
              refine Finset.sum_le_sum fun i _ => ?_
              have h2 : |1 - 2 * p.dI i / Dmax * D s| ≤ 1 + 2 * |p.dI i| := by
                have hq' : |D s / Dmax| ≤ 1 := by
                  rw [abs_of_nonneg hq01.1]; exact hq01.2
                have := abs_one_sub_le (a := 2 * p.dI i) (b := D s / Dmax) hq'
                rw [abs_mul, abs_two, mul_one] at this
                rw [show 2 * p.dI i / Dmax * D s = 2 * p.dI i * (D s / Dmax) by ring]
                exact this
              rw [abs_mul, abs_mul]
              gcongr
              exact hxB i
      have hdT : 0 ≤ ∑ i, p.dT i * x i := Finset.sum_nonneg fun i _ => mul_nonneg (hdT i) (hxnn i)
      have hfac : 1 - total x / p.K = -((total x - p.K) / p.K) := by field_simp; ring
      have hy : 0 ≤ (total x - p.K) / p.K := div_nonneg (by linarith) hK.le
      have hmain : (1 - total x / p.K) * b ≤ Cb / p.K * -(p.K - total x) := by
        rw [hfac]
        calc -((total x - p.K) / p.K) * b ≤ (total x - p.K) / p.K * |b| := by
              nlinarith [neg_abs_le b]
          _ ≤ (total x - p.K) / p.K * Cb := mul_le_mul_of_nonneg_left hbb hy
          _ = Cb / p.K * -(p.K - total x) := by ring
      rw [hsplit]
      linarith
  exact ⟨hpos t ht, by linarith [htot t ht 0]⟩

/-- **Trajectories stay in the state set.** Let `K > 0`, let every turnover rate be
nonnegative, `dᵀᵢ ≥ 0`, and let `A` and `Aᴵ` be switching matrices (`IsSwitchingMatrix`). Let
`initialState p ∈ Δ^θ` (`stateSet`), let the dose `D` take values in `[0, D_max]` for almost
every `t ∈ [0, T]`, and let some solution of `Ẋ = F(X, D)` from `initialState p` exist on
`[0, T]` (`IsSolution`). Then the trajectory `X_D^θ` (`trajectory`) solves the same system and
lies in `Δ^θ` at every `t ∈ [0, T]`.

Source: A. Scagliotti, F. Scagliotti, L. D. Locati and F. Sottotetti, "Ensemble optimal control for
managing drug resistance in cancer therapies", arXiv:2503.08927v3, Lemma 2.1. -/
theorem trajectory_mem_stateSet {Dmax T : ℝ} {p : Params n} {D : ℝ → ℝ} (hK : 0 < p.K)
    (hdT : ∀ i, 0 ≤ p.dT i) (hA : IsSwitchingMatrix p.A) (hAI : IsSwitchingMatrix p.AI)
    (hD : ∀ᵐ t ∂(volume.restrict (Icc 0 T)), D t ∈ Icc 0 Dmax)
    (h₀ : initialState p ∈ stateSet p) (hex : ∃ X, IsSolution Dmax p T D (initialState p) X) :
    IsSolution Dmax p T D (initialState p) (trajectory Dmax p T D) ∧
      ∀ t ∈ Icc 0 T, trajectory Dmax p T D t ∈ stateSet p := by
  have hs : IsSolution Dmax p T D (initialState p) (trajectory Dmax p T D) := by
    exact Classical.epsilon_spec hex
  exact ⟨hs, hs.mapsTo_stateSet hK hdT hA hAI hD h₀⟩

/-- **Admissible initial states.** For an admissible parameter vector (`Params.IsAdmissible`),
the initial state `Xᵢ(0) = fᵢ N₀` lies in `Δ^θ`.

Source: A. Scagliotti, F. Scagliotti, L. D. Locati and F. Sottotetti, "Ensemble optimal control for
managing drug resistance in cancer therapies", arXiv:2503.08927v3, equation (2.4). -/
theorem initialState_mem_stateSet {Kmin Kmax : ℝ} {p : Params n}
    (hp : p.IsAdmissible Kmin Kmax) : initialState p ∈ stateSet p := by
  obtain ⟨-, -, -, -, -, hf, hsum, -, hN⟩ := hp
  refine ⟨fun i => mul_nonneg (hf i) hN.1, ?_⟩
  simp only [total, initialState]
  rw [← Finset.sum_mul, hsum, one_mul]
  exact hN.2

/-! ### Projected gradient steps -/

private theorem tangentProj_zero_zero (v : ℝ) : tangentProj 0 0 v = v := by
  simp only [tangentProj, ↓reduceIte, lt_irrefl, false_and, add_zero]
  rw [max_add_min, add_zero]

private theorem tangentProj_of_eq_zero {Dmax : ℝ} (hM : (0 : ℝ) ≠ Dmax) (v : ℝ) :
    tangentProj Dmax 0 v = max v 0 := by
  simp only [tangentProj, ↓reduceIte, hM, lt_irrefl, false_and, add_zero]

private theorem tangentProj_of_eq_max {d : ℝ} (h0 : d ≠ 0) (v : ℝ) :
    tangentProj d d v = min v 0 := by
  simp only [tangentProj, ↓reduceIte, h0, lt_irrefl, and_false, add_zero, zero_add]

private theorem tangentProj_of_mem_Ioo {Dmax d : ℝ} (h0 : 0 < d) (hM : d < Dmax) (v : ℝ) :
    tangentProj Dmax d v = v := by
  simp only [tangentProj, ↓reduceIte, h0.ne', hM.ne, h0, hM, and_self, zero_add]

private theorem tangentProj_of_not {Dmax d : ℝ} (h0 : d ≠ 0) (hM : d ≠ Dmax)
    (hI : ¬ (0 < d ∧ d < Dmax)) (v : ℝ) : tangentProj Dmax d v = 0 := by
  simp only [tangentProj, ↓reduceIte, h0, hM, hI, add_zero]

/-- **Projected gradient step, one time** (Scagliotti et al., Proposition 2.8). For a dose value
`d ∈ [0, D_max]`, a gradient value `g ∈ ℝ` and a step `η > 0`, clipping `d - η g` to
`[0, D_max]` gives the same value as clipping `d + η v`, where `v = tangentProj D_max d (-g)` is
the tangent-cone projection formula (2.27) applied to `-g`.

Source: A. Scagliotti, F. Scagliotti, L. D. Locati and F. Sottotetti, "Ensemble optimal control for
managing drug resistance in cancer therapies", arXiv:2503.08927v3, Proposition 2.8 and equations
(2.26)–(2.27). -/
theorem clip_sub_eq {Dmax d g η : ℝ} (hd : d ∈ Icc 0 Dmax) (hη : 0 < η) :
    clip Dmax (d - η * g) = clip Dmax (d + η * tangentProj Dmax d (-g)) := by
  obtain ⟨hd0, hdM⟩ := hd
  have hmx : η * max (-g) 0 = max (-(η * g)) 0 := by
    rw [mul_max_of_nonneg _ _ hη.le, mul_neg, mul_zero]
  have hmn : η * min (-g) 0 = min (-(η * g)) 0 := by
    rw [mul_min_of_nonneg _ _ hη.le, mul_neg, mul_zero]
  rcases eq_or_lt_of_le hd0 with rfl | h0
  · rcases eq_or_lt_of_le hdM with rfl | hM
    · rw [tangentProj_zero_zero]
      ring_nf
    · rw [tangentProj_of_eq_zero hM.ne, hmx]
      generalize η * g = e
      unfold clip
      simp only [min_def, max_def]
      split_ifs <;> linarith
  · rcases eq_or_lt_of_le hdM with rfl | hM
    · rw [tangentProj_of_eq_max h0.ne', hmn]
      generalize η * g = e
      unfold clip
      simp only [min_def, max_def]
      split_ifs <;> linarith
    · rw [tangentProj_of_mem_Ioo h0 hM]
      ring_nf

/-- **Projected gradient step** (Scagliotti et al., Proposition 2.8). For an admissible dose
`D ∈ 𝒰` (`admissibleDoses`), a function `G` (the gradient) and a step `η > 0`, the projection
formula (2.26) applied to `D - η G` and to `D + η Π_{T(D, 𝒰)}(-G)`, with the tangent-cone
formula (2.27), agree almost everywhere on `[0, T]`.

Source: A. Scagliotti, F. Scagliotti, L. D. Locati and F. Sottotetti, "Ensemble optimal control for
managing drug resistance in cancer therapies", arXiv:2503.08927v3, Proposition 2.8. -/
theorem projDoses_sub_ae_eq {T Dmax η : ℝ} {D : ℝ → ℝ} (hD : D ∈ admissibleDoses T Dmax)
    (G : ℝ → ℝ) (hη : 0 < η) :
    projDoses Dmax (fun t => D t - η * G t) =ᵐ[volume.restrict (Icc 0 T)]
      projDoses Dmax (fun t => D t + η * projTangent Dmax D (fun s => -G s) t) := by
  filter_upwards [hD.2] with t ht
  exact clip_sub_eq ht hη

private theorem clip_mem {Dmax v : ℝ} (hM : 0 ≤ Dmax) : clip Dmax v ∈ Icc 0 Dmax :=
  ⟨le_max_right _ _, max_le (min_le_right _ _) hM⟩

private theorem abs_sub_clip_le {Dmax v w : ℝ} (hw : w ∈ Icc 0 Dmax) :
    |v - clip Dmax v| ≤ |v - w| := by
  obtain ⟨hw0, hwM⟩ := hw
  unfold clip
  rcases le_or_gt v Dmax with h1 | h1
  · rw [min_eq_left h1]
    rcases le_or_gt 0 v with h2 | h2
    · rw [max_eq_left h2, sub_self, abs_zero]; exact abs_nonneg _
    · rw [max_eq_right h2.le, sub_zero, abs_of_neg h2, abs_of_nonpos (by linarith)]
      linarith
  · rw [min_eq_right h1.le, max_eq_left (hw0.trans hwM), abs_of_pos (by linarith),
      abs_of_nonneg (by linarith)]
    linarith

/-- **Clipping is the projection onto the admissible doses** (Scagliotti et al., equation
(2.26)). Let `D_max ≥ 0` and let `v` be square integrable on `[0, T]`. Then the clipped function
`Π_𝒰 v` (`projDoses`) is an admissible dose, and `‖v - Π_𝒰 v‖_{L²(0,T)} ≤ ‖v - D'‖_{L²(0,T)}`
for every admissible dose `D'`.

Source: A. Scagliotti, F. Scagliotti, L. D. Locati and F. Sottotetti, "Ensemble optimal control for
managing drug resistance in cancer therapies", arXiv:2503.08927v3, equation (2.26). -/
theorem eLpNorm_sub_projDoses_le {T Dmax : ℝ} (hM : 0 ≤ Dmax) {v : ℝ → ℝ}
    (hv : MemLp v 2 (volume.restrict (Icc 0 T))) :
    projDoses Dmax v ∈ admissibleDoses T Dmax ∧
      ∀ D' ∈ admissibleDoses T Dmax,
        eLpNorm (v - projDoses Dmax v) 2 (volume.restrict (Icc 0 T)) ≤
          eLpNorm (v - D') 2 (volume.restrict (Icc 0 T)) := by
  have hcont : Continuous (clip Dmax) :=
    (continuous_id.min continuous_const).max continuous_const
  have hmeas : AEStronglyMeasurable (projDoses Dmax v) (volume.restrict (Icc 0 T)) :=
    hcont.comp_aestronglyMeasurable hv.aestronglyMeasurable
  refine ⟨⟨MemLp.of_bound hmeas Dmax (ae_of_all _ fun t => ?_),
    ae_of_all _ fun t => clip_mem hM⟩, fun D' hD' => ?_⟩
  · simp only [projDoses, Real.norm_eq_abs, abs_of_nonneg (clip_mem (v := v t) hM).1]
    exact (clip_mem hM).2
  · refine eLpNorm_mono_ae (hv.aestronglyMeasurable.sub hmeas) ?_
    filter_upwards [hD'.2] with t ht
    simp only [Pi.sub_apply, projDoses, Real.norm_eq_abs]
    exact abs_sub_clip_le ht

private theorem abs_sub_tangentProj_le {Dmax d v w : ℝ} (hd : d ∈ Icc 0 Dmax)
    (hw : (d = Dmax → w ≤ 0) ∧ (d = 0 → 0 ≤ w)) : |v - tangentProj Dmax d v| ≤ |v - w| := by
  obtain ⟨hd0, hdM⟩ := hd
  rcases eq_or_lt_of_le hd0 with rfl | h0
  · rcases eq_or_lt_of_le hdM with rfl | hM
    · rw [tangentProj_zero_zero, sub_self, abs_zero]
      exact abs_nonneg _
    · rw [tangentProj_of_eq_zero hM.ne]
      have hw0 := hw.2 rfl
      rcases le_or_gt 0 v with hv | hv
      · rw [max_eq_left hv, sub_self, abs_zero]; exact abs_nonneg _
      · rw [max_eq_right hv.le, sub_zero, abs_of_neg hv, abs_of_nonpos (by linarith)]
        linarith
  · rcases eq_or_lt_of_le hdM with rfl | hM
    · rw [tangentProj_of_eq_max h0.ne']
      have hw0 := hw.1 rfl
      rcases le_or_gt v 0 with hv | hv
      · rw [min_eq_left hv, sub_self, abs_zero]; exact abs_nonneg _
      · rw [min_eq_right hv.le, sub_zero, abs_of_pos hv, abs_of_nonneg (by linarith)]
        linarith
    · rw [tangentProj_of_mem_Ioo h0 hM, sub_self, abs_zero]
      exact abs_nonneg _

private theorem abs_tangentProj_le (Dmax d v : ℝ) : |tangentProj Dmax d v| ≤ |v| := by
  have hmax : |max v 0| ≤ |v| := by
    rcases le_or_gt 0 v with hv | hv
    · rw [max_eq_left hv]
    · rw [max_eq_right hv.le, abs_zero]; exact abs_nonneg _
  have hmin : |min v 0| ≤ |v| := by
    rcases le_or_gt v 0 with hv | hv
    · rw [min_eq_left hv]
    · rw [min_eq_right hv.le, abs_zero]; exact abs_nonneg _
  by_cases h0 : d = 0
  · subst h0
    by_cases hM : (0 : ℝ) = Dmax
    · subst hM; rw [tangentProj_zero_zero]
    · rw [tangentProj_of_eq_zero hM]; exact hmax
  · by_cases hM : d = Dmax
    · subst hM; rw [tangentProj_of_eq_max h0]; exact hmin
    · by_cases hI : 0 < d ∧ d < Dmax
      · rw [tangentProj_of_mem_Ioo hI.1 hI.2]
      · rw [tangentProj_of_not h0 hM hI, abs_zero]; exact abs_nonneg _

private theorem measurable_tangentProj (Dmax : ℝ) :
    Measurable fun z : ℝ × ℝ => tangentProj Dmax z.1 z.2 := by
  unfold tangentProj
  refine Measurable.add (Measurable.add ?_ ?_) ?_
  · exact Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
      (measurable_snd.max measurable_const) measurable_const
  · exact Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
      (measurable_snd.min measurable_const) measurable_const
  · exact Measurable.ite ((measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_fst measurable_const)) measurable_snd measurable_const

/-- **The tangent-cone formula is the projection onto the sign cone** (Scagliotti et al.,
equations (2.25) and (2.27)). Let `D_max > 0`, let `D ∈ 𝒰` be an admissible dose and let `v` be
square integrable on `[0, T]`. Then `Π_{T(D, 𝒰)} v` (`projTangent`) lies in the sign cone (2.25)
of `D` (`signCone`), and `‖v - Π_{T(D, 𝒰)} v‖_{L²(0,T)} ≤ ‖v - w‖_{L²(0,T)}` for every `w` in
that cone.

Source: A. Scagliotti, F. Scagliotti, L. D. Locati and F. Sottotetti, "Ensemble optimal control for
managing drug resistance in cancer therapies", arXiv:2503.08927v3, Lemma 2.7 and equations (2.25)
and (2.27). -/
theorem eLpNorm_sub_projTangent_le {T Dmax : ℝ} (hM : 0 < Dmax) {D v : ℝ → ℝ}
    (hD : D ∈ admissibleDoses T Dmax) (hv : MemLp v 2 (volume.restrict (Icc 0 T))) :
    projTangent Dmax D v ∈ signCone T Dmax D ∧
      ∀ w ∈ signCone T Dmax D,
        eLpNorm (v - projTangent Dmax D v) 2 (volume.restrict (Icc 0 T)) ≤
          eLpNorm (v - w) 2 (volume.restrict (Icc 0 T)) := by
  have hmeas : AEStronglyMeasurable (projTangent Dmax D v) (volume.restrict (Icc 0 T)) :=
    ((measurable_tangentProj Dmax).comp_aemeasurable
      (hD.1.aestronglyMeasurable.aemeasurable.prodMk
        hv.aestronglyMeasurable.aemeasurable)).aestronglyMeasurable
  refine ⟨⟨hv.of_le hmeas (ae_of_all _ fun t => ?_), ?_⟩, fun w hw => ?_⟩
  · simp only [projTangent, Real.norm_eq_abs]
    exact abs_tangentProj_le _ _ _
  · filter_upwards [hD.2] with t ht
    refine ⟨fun hdM => ?_, fun hd0 => ?_⟩
    · simp only [projTangent]
      rw [hdM, tangentProj_of_eq_max hM.ne']
      exact min_le_right _ _
    · simp only [projTangent]
      rw [hd0, tangentProj_of_eq_zero hM.ne]
      exact le_max_right _ _
  · refine eLpNorm_mono_ae (hv.aestronglyMeasurable.sub hmeas) ?_
    filter_upwards [hD.2, hw.2] with t ht hwt
    simp only [Pi.sub_apply, projTangent, Real.norm_eq_abs]
    exact abs_sub_tangentProj_le ht hwt

/-! ### First-order conditions for optimal doses -/

/-- **Convexity of the admissible doses.** For admissible doses `D, D' ∈ 𝒰` (`admissibleDoses`)
and `ε ∈ [0, 1]`, the dose `D + ε (D' - D)` is admissible.

Source: A. Scagliotti, F. Scagliotti, L. D. Locati and F. Sottotetti, "Ensemble optimal control for
managing drug resistance in cancer therapies", arXiv:2503.08927v3, Section 2.1 and the proof of
Corollary 2.6. -/
theorem add_smul_sub_mem_admissibleDoses {T Dmax ε : ℝ} {D D' : ℝ → ℝ}
    (hD : D ∈ admissibleDoses T Dmax) (hD' : D' ∈ admissibleDoses T Dmax) (hε : ε ∈ Icc 0 1) :
    D + ε • (D' - D) ∈ admissibleDoses T Dmax := by
  refine ⟨hD.1.add ((hD'.1.sub hD.1).const_smul ε), ?_⟩
  filter_upwards [hD.2, hD'.2] with t h1 h2
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  obtain ⟨h10, h1M⟩ := h1
  obtain ⟨h20, h2M⟩ := h2
  obtain ⟨hε0, hε1⟩ := hε
  constructor <;> nlinarith [mul_nonneg hε0 h20, mul_nonneg (sub_nonneg.mpr hε1) h10,
    mul_nonneg hε0 (sub_nonneg.mpr h2M), mul_nonneg (sub_nonneg.mpr hε1) (sub_nonneg.mpr h1M)]

/-- **Variational inequality at a minimiser.** Let `J` be a real functional on doses and let
`D⋆ ∈ 𝒰` minimise `J` over the admissible doses `𝒰` (`admissibleDoses`). Let `ψ` be a function
such that, for every `D' ∈ 𝒰`, the map `ε ↦ J(D⋆ + ε (D' - D⋆))` has right derivative
`∫₀ᵀ ψ(t) (D'(t) - D⋆(t)) dt` at `ε = 0`. Then `∫₀ᵀ ψ(t) (D'(t) - D⋆(t)) dt ≥ 0` for every
`D' ∈ 𝒰`.

Source: A. Scagliotti, F. Scagliotti, L. D. Locati and F. Sottotetti, "Ensemble optimal control for
managing drug resistance in cancer therapies", arXiv:2503.08927v3, Corollary 2.6. -/
theorem integral_nonneg_of_isMinOn {T Dmax : ℝ} {J : (ℝ → ℝ) → ℝ} {ψ Dstar : ℝ → ℝ}
    (hDstar : Dstar ∈ admissibleDoses T Dmax) (hmin : IsMinOn J (admissibleDoses T Dmax) Dstar)
    (hderiv : ∀ D' ∈ admissibleDoses T Dmax,
      HasDerivWithinAt (fun ε : ℝ => J (Dstar + ε • (D' - Dstar)))
        (∫ t in (0 : ℝ)..T, ψ t * (D' t - Dstar t)) (Ici 0) 0) :
    ∀ D' ∈ admissibleDoses T Dmax, 0 ≤ ∫ t in (0 : ℝ)..T, ψ t * (D' t - Dstar t) := by
  intro D' hD'
  have h := hderiv D' hD'
  have hs : Ici (0 : ℝ) \ {0} = Ioi 0 := by
    ext x
    simp only [Set.mem_sdiff, mem_Ici, mem_singleton_iff, mem_Ioi]
    exact ⟨fun hx => lt_of_le_of_ne hx.1 fun h => hx.2 h.symm, fun hx => ⟨hx.le, hx.ne'⟩⟩
  rw [hasDerivWithinAt_iff_tendsto_slope, hs] at h
  refine ge_of_tendsto h ?_
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds (zero_lt_one' ℝ))] with ε hε0 hε1
  rw [slope_def_field]
  have hle := isMinOn_iff.mp hmin _ (add_smul_sub_mem_admissibleDoses hDstar hD'
    ⟨hε0.le, le_of_lt hε1⟩)
  simp only [zero_smul, add_zero, sub_zero]
  exact div_nonneg (by linarith) hε0.le

/-- **Pointwise minimum principle from the variational inequality.** Let `T ≥ 0`, let `ψ` be
integrable on `[0, T]`, and let `D⋆ ∈ 𝒰` (`admissibleDoses`) satisfy
`∫₀ᵀ ψ(t) (D'(t) - D⋆(t)) dt ≥ 0` for every `D' ∈ 𝒰`. Then for almost every `t ∈ [0, T]`,
`ψ(t) D⋆(t) ≤ ψ(t) v` for every `v ∈ [0, D_max]`.

Source: A. Scagliotti, F. Scagliotti, L. D. Locati and F. Sottotetti, "Ensemble optimal control for
managing drug resistance in cancer therapies", arXiv:2503.08927v3, Remark 4 and Corollary 2.6. -/
theorem ae_minimum_of_integral_nonneg {T Dmax : ℝ} (hT : 0 ≤ T) {ψ Dstar : ℝ → ℝ}
    (hψ : IntegrableOn ψ (Icc 0 T)) (hDstar : Dstar ∈ admissibleDoses T Dmax)
    (h : ∀ D' ∈ admissibleDoses T Dmax, 0 ≤ ∫ t in (0 : ℝ)..T, ψ t * (D' t - Dstar t)) :
    ∀ᵐ t ∂(volume.restrict (Icc 0 T)), ∀ v ∈ Icc 0 Dmax, ψ t * Dstar t ≤ ψ t * v := by
  set μ := volume.restrict (Icc (0 : ℝ) T) with hμ
  have hψa : AEStronglyMeasurable ψ μ := hψ.aestronglyMeasurable
  have hDa : AEStronglyMeasurable Dstar μ := hDstar.1.aestronglyMeasurable
  set ψ' := hψa.mk ψ with hψ'def
  set E := hDa.mk Dstar with hEdef
  have hψe : ψ =ᵐ[μ] ψ' := hψa.ae_eq_mk
  have hEe : Dstar =ᵐ[μ] E := hDa.ae_eq_mk
  have hψm : Measurable ψ' := hψa.stronglyMeasurable_mk.measurable
  have hEm : Measurable E := hDa.stronglyMeasurable_mk.measurable
  set Db : ℝ → ℝ := fun t => if 0 < ψ' t then 0 else if ψ' t < 0 then Dmax else E t with hDb
  have hDbm : Measurable Db :=
    Measurable.ite (measurableSet_lt measurable_const hψm) measurable_const
      (Measurable.ite (measurableSet_lt hψm measurable_const) measurable_const hEm)
  have hbd : ∀ᵐ t ∂μ, Db t ∈ Icc 0 Dmax := by
    filter_upwards [hDstar.2, hEe] with t ht hte
    simp only [hDb]
    split_ifs
    · exact ⟨le_rfl, ht.1.trans ht.2⟩
    · exact ⟨ht.1.trans ht.2, le_rfl⟩
    · rw [← hte]; exact ht
  have hDbU : Db ∈ admissibleDoses T Dmax := by
    refine ⟨MemLp.of_bound hDbm.aestronglyMeasurable Dmax ?_, hbd⟩
    filter_upwards [hbd] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact ht.2
  have hint := h Db hDbU
  have hle : ∀ᵐ t ∂μ, ψ t * (Db t - Dstar t) ≤ 0 := by
    filter_upwards [hDstar.2, hEe, hψe] with t ht hte hψt
    rw [hψt, hte]
    rw [hte] at ht
    simp only [hDb]
    split_ifs with h1 h2
    · nlinarith [ht.1]
    · nlinarith [ht.2]
    · simp
  have hfi : Integrable (fun t => ψ t * (Db t - Dstar t)) μ := by
    refine hψ.mul_bdd (c := Dmax) (hDbm.aestronglyMeasurable.sub hDa) ?_
    filter_upwards [hbd, hDstar.2] with t h1 h2
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hint' : 0 ≤ ∫ t, ψ t * (Db t - Dstar t) ∂μ := by
    rw [intervalIntegral.integral_of_le hT, ← integral_Icc_eq_integral_Ioc] at hint
    exact hint
  have hnn : 0 ≤ᵐ[μ] fun t => -(ψ t * (Db t - Dstar t)) := by
    filter_upwards [hle] with t ht
    simp only [Pi.zero_apply]
    linarith
  have hfi' : Integrable (fun t => -(ψ t * (Db t - Dstar t))) μ := hfi.neg
  have hI0 : ∫ t, -(ψ t * (Db t - Dstar t)) ∂μ = 0 := by
    have h1 := integral_nonneg_of_ae hnn
    rw [integral_neg] at h1 ⊢
    linarith
  have hzero := (integral_eq_zero_iff_of_nonneg_ae hnn hfi').mp hI0
  filter_upwards [hzero, hDstar.2, hEe, hψe] with t hz ht hte hψt
  intro v hv
  have hz' : ψ' t * (Db t - E t) = 0 := by
    have : -(ψ t * (Db t - Dstar t)) = 0 := hz
    rw [hψt, hte] at this
    linarith
  rw [hψt, hte]
  rw [hte] at ht
  simp only [hDb] at hz'
  split_ifs at hz' with h1 h2
  · nlinarith [mul_nonneg h1.le hv.1]
  · nlinarith [mul_nonneg (neg_nonneg.mpr h2.le) (sub_nonneg.mpr hv.2)]
  · have : ψ' t = 0 := le_antisymm (not_lt.mp h1) (not_lt.mp h2)
    rw [this, zero_mul, zero_mul]

/-- **Bang-bang cases of the minimum condition.** Let `d ∈ [0, D_max]` and let `ψ d ≤ ψ v` for
every `v ∈ [0, D_max]`. Then `d = 0` if `ψ > 0`, and `d = D_max` if `ψ < 0`.

Source: A. Scagliotti, F. Scagliotti, L. D. Locati and F. Sottotetti, "Ensemble optimal control for
managing drug resistance in cancer therapies", arXiv:2503.08927v3, Remark 4. -/
theorem bangBang_of_minimum {Dmax ψ d : ℝ} (hd : d ∈ Icc 0 Dmax)
    (h : ∀ v ∈ Icc 0 Dmax, ψ * d ≤ ψ * v) : (0 < ψ → d = 0) ∧ (ψ < 0 → d = Dmax) := by
  have hM : 0 ≤ Dmax := hd.1.trans hd.2
  refine ⟨fun hψ => ?_, fun hψ => ?_⟩
  · have h0 := h 0 ⟨le_rfl, hM⟩
    rw [mul_zero] at h0
    have : d ≤ 0 := le_of_not_gt fun hc => by nlinarith [mul_pos hψ hc]
    linarith [hd.1]
  · have h1 := h Dmax ⟨hM, le_rfl⟩
    have : Dmax ≤ d := le_of_not_gt fun hc => by
      nlinarith [mul_pos_of_neg_of_neg hψ (sub_neg.mpr hc)]
    linarith [hd.2]

/-- **Minimum principle at an optimal dose.** Let `T ≥ 0`, let `J` be a real functional on doses
and let `D⋆ ∈ 𝒰` minimise `J` over the admissible doses `𝒰` (`admissibleDoses`). Let `ψ` be
integrable on `[0, T]`, and for every `D' ∈ 𝒰` let `ε ↦ J(D⋆ + ε (D' - D⋆))` have right
derivative `∫₀ᵀ ψ(t) (D'(t) - D⋆(t)) dt` at `ε = 0`. Then for almost every `t ∈ [0, T]`:
`ψ(t) D⋆(t) ≤ ψ(t) v` for every `v ∈ [0, D_max]`, `D⋆(t) = 0` if `ψ(t) > 0`, and
`D⋆(t) = D_max` if `ψ(t) < 0`.

Source: A. Scagliotti, F. Scagliotti, L. D. Locati and F. Sottotetti, "Ensemble optimal control for
managing drug resistance in cancer therapies", arXiv:2503.08927v3, Proposition 2.5, Corollary 2.6
and Remark 4. -/
theorem ae_minimum_of_isMinOn {T Dmax : ℝ} (hT : 0 ≤ T) {J : (ℝ → ℝ) → ℝ} {ψ Dstar : ℝ → ℝ}
    (hψ : IntegrableOn ψ (Icc 0 T)) (hDstar : Dstar ∈ admissibleDoses T Dmax)
    (hmin : IsMinOn J (admissibleDoses T Dmax) Dstar)
    (hderiv : ∀ D' ∈ admissibleDoses T Dmax,
      HasDerivWithinAt (fun ε : ℝ => J (Dstar + ε • (D' - Dstar)))
        (∫ t in (0 : ℝ)..T, ψ t * (D' t - Dstar t)) (Ici 0) 0) :
    ∀ᵐ t ∂(volume.restrict (Icc 0 T)), (∀ v ∈ Icc 0 Dmax, ψ t * Dstar t ≤ ψ t * v) ∧
      (0 < ψ t → Dstar t = 0) ∧ (ψ t < 0 → Dstar t = Dmax) := by
  filter_upwards [ae_minimum_of_integral_nonneg hT hψ hDstar
    (integral_nonneg_of_isMinOn hDstar hmin hderiv), hDstar.2] with t ht hd
  exact ⟨ht, bangBang_of_minimum hd ht⟩

end Domains.Biology.CancerGenomics.EnsembleOptimalControl
