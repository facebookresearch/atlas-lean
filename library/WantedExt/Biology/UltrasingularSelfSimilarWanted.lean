/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Topology.Basic
public import Mathlib.Topology.Order.Basic

/-! # Ultra-singular self-similar profile for diffusion with nonlinear absorption -/

@[expose] public section

namespace WantedExt.Biology.UltrasingularSelfSimilarWanted

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal

/-- The weight density `ρ(ζ) = exp (e ^ (2ζ) / 4 - ((p + 3) / (p - 1)) ζ)`.
For `p = 1` the formula reads `x / 0` as `0`; the profile problem takes `p > 1`. -/
noncomputable def weightDensity (p ζ : ℝ) : ℝ :=
  Real.exp (Real.exp (2 * ζ) / 4 - (p + 3) / (p - 1) * ζ)

/-- The weighted measure `dμ = ρ dζ` on `ℝ`. -/
noncomputable def weightedMeasure (p : ℝ) : Measure ℝ :=
  volume.withDensity fun ζ => ENNReal.ofReal (weightDensity p ζ)

/-- Test functions on `ℝ`: smooth compactly supported functions. -/
def IsTestFunction (ψ : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ

/-- Local square-integrability on `ℝ`: `u ∈ L²` of every compact set, i.e.
`u ∈ L²_loc(ℝ)`. -/
def MemLpLoc (u : ℝ → ℝ) : Prop :=
  ∀ K : Set ℝ, IsCompact K → MemLp u 2 (volume.restrict K)

/-- Weak derivative on `ℝ`: `g` is the weak derivative of `u` when
`∫ u ψ' = -∫ g ψ` (Lebesgue integrals) for every test function `ψ`.
Integrals are Bochner integrals, read as `0` when the integrand is not
integrable. -/
def IsWeakDeriv (u g : ℝ → ℝ) : Prop :=
  ∀ ψ : ℝ → ℝ, IsTestFunction ψ →
    ∫ x, u x * deriv ψ x ∂volume = -∫ x, g x * ψ x ∂volume

/-- The weighted Sobolev space `H¹(ℝ, dμ)`: `u ∈ L²(μ)` whose weak derivative
exists and lies in `L²(μ)`. The source defines `H¹(ℝ, dμ)` as the completion
of the smooth compactly supported functions under
`‖w‖² = ‖w'‖²_{L²(μ)} + ‖w‖²_{L²(μ)}`; elements of the completion are
identified here with their `L²(μ)` limit and weak derivative. -/
def MemWeightedH1 (p : ℝ) (u : ℝ → ℝ) : Prop :=
  MemLp u 2 (weightedMeasure p) ∧
    ∃ g : ℝ → ℝ, MemLp g 2 (weightedMeasure p) ∧ IsWeakDeriv u g

/-- Smooth cutoff profiles: `η = 1` on `(-∞, 0]` and `η = 0` on `[1, ∞)`. -/
def IsCutoff (η : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ η ∧ (∀ ζ ∈ Iic 0, η ζ = 1) ∧ ∀ ζ ∈ Ici 1, η ζ = 0

/-- The profile nonlinearity `N(y) = 2 (p + 1) / (p - 1) ^ 2 * y * (1 - y ^ (p - 1))`,
with the real power `y ^ (p - 1)`. For `p = 1` the formula reads `x / 0` as `0`; the
profile problem takes `p > 1`. -/
noncomputable def profileNonlinearity (p y : ℝ) : ℝ :=
  2 * (p + 1) / (p - 1) ^ 2 * y * (1 - y ^ (p - 1))

/-- Weak solutions of the profile equation: `φ` in `H¹_loc(ℝ)` (so `φ` and its
weak derivative `g` are in `L²_loc(ℝ)`) satisfying the Euler–Lagrange equation
`∫ g ψ' dμ = ∫ N(φ) ψ dμ` for every test function `ψ`, with `dμ` the weighted measure
`μ`. The source characterizes the weak form, on its admissible class `𝒜`, as the vanishing
of the Fréchet derivative of its energy (eq. (21)). Global weighted integrability is not
required here; the admissible profiles add `φ - η ∈ H¹(ℝ, dμ)`. -/
def IsWeakProfileSolution (p : ℝ) (φ : ℝ → ℝ) : Prop :=
  MemLpLoc φ ∧
    ∃ g : ℝ → ℝ, MemLpLoc g ∧ IsWeakDeriv φ g ∧
      ∀ ψ : ℝ → ℝ, IsTestFunction ψ →
        ∫ ζ, g ζ * deriv ψ ζ ∂weightedMeasure p =
          ∫ ζ, profileNonlinearity p (φ ζ) * ψ ζ ∂weightedMeasure p

/-- Admissible profiles: weak solutions in the source's admissible class
`𝒜 = {φ ∈ H¹_loc(ℝ) : φ - η ∈ H¹(ℝ, dμ), 0 ≤ φ ≤ 1}`. A weak solution `φ` with
`0 ≤ φ ≤ 1` (the ansatz introduces `φ` as a function with `0 ≤ φ(ζ) ≤ 1`,
and the class `𝒜` requires it) such that `φ - η ∈ H¹(ℝ, dμ)` for every
smooth cutoff `η`. -/
def IsAdmissibleProfile (p : ℝ) (φ : ℝ → ℝ) : Prop :=
  IsWeakProfileSolution p φ ∧
    (∀ ζ : ℝ, 0 ≤ φ ζ ∧ φ ζ ≤ 1) ∧
    ∀ η : ℝ → ℝ, IsCutoff η → MemWeightedH1 p (φ - η)

/-- The classical profile equation at `ζ`:
`φ'' + (e ^ (2ζ) / 2 - (p + 3) / (p - 1)) φ' + N(φ) = 0`. -/
def SatisfiesProfileEq (p : ℝ) (φ : ℝ → ℝ) (ζ : ℝ) : Prop :=
  deriv (deriv φ) ζ + (Real.exp (2 * ζ) / 2 - (p + 3) / (p - 1)) * deriv φ ζ +
    profileNonlinearity p (φ ζ) = 0

/-- The singular stationary profile
`v∞(x) = (2 (p + 1) / (p - 1) ^ 2) ^ (1 / (p - 1)) * x ^ (-2 / (p - 1))`, a stationary
solution of `u_t = u_xx - u ^ p` for `p > 1` and `x > 0`. -/
noncomputable def singStationary (p x : ℝ) : ℝ :=
  (2 * (p + 1) / (p - 1) ^ 2) ^ (1 / (p - 1) : ℝ) * x ^ (-2 / (p - 1) : ℝ)

/-- The similarity ansatz `u(x, t) = v∞(x) φ(ln (x / √t))` built from a profile `φ`. -/
noncomputable def ultraSingular (p : ℝ) (φ : ℝ → ℝ) (x t : ℝ) : ℝ :=
  singStationary p x * φ (Real.log (x / Real.sqrt t))

/-- The ansatz `u(x, t) = v∞(x) φ(ln (x / √t))` satisfies the absorption equation
`u_t = u_xx - u ^ p` at `(x, t)`, with classical derivatives and the real power `u ^ p`. -/
def SatisfiesAbsorptionEq (p : ℝ) (φ : ℝ → ℝ) (x t : ℝ) : Prop :=
  deriv (fun t => ultraSingular p φ x t) t =
    deriv (deriv (fun x => ultraSingular p φ x t)) x -
      (ultraSingular p φ x t) ^ p

/-- **Existence and uniqueness of the ultra-singular self-similar profile.** For
every `p > 1` there is a weak solution `φ` of the profile equation
`φ'' + (e ^ (2ζ) / 2 - (p + 3) / (p - 1)) φ' + N(φ) = 0` on `ℝ` in the
admissible class `𝒜` (`φ ∈ H¹_loc`, `0 ≤ φ ≤ 1`, and `φ - η ∈ H¹(ℝ, dμ)`
for every smooth cutoff `η` with `η = 1` on `(-∞, 0]` and `η = 0` on
`[1, ∞)`), where `dμ = ρ dζ` with
`ρ(ζ) = exp (e ^ (2ζ) / 4 - ((p + 3) / (p - 1)) ζ)`, unique up to
`μ`-almost-everywhere equality. Moreover `φ` is smooth, solves the equation
classically, satisfies `0 < φ < 1`, is strictly decreasing, and has limits
`φ → 1`, `φ' → 0` as `ζ → -∞` and `φ → 0`, `φ' → 0` as `ζ → +∞`. The
induced `u(x, t) = v∞(x) φ(ln (x / √t))` is smooth on `(0, ∞)²`, solves
`u_t = u_xx - u ^ p` classically there, is infinite at `x = 0` for all
`t > 0`, and vanishes at `t = 0` for every `x > 0`. The bounds `0 ≤ φ ≤ 1`
come from the source's definition of the class `𝒜` and from the ansatz.

Source: P. V. Gordon and C. B. Muratov, "Self-similarity and long-time
behavior of solutions of the diffusion equation with nonlinear absorption
and a boundary source", arXiv:1201.2243 (2012), Section 2 (similarity
ansatz, profile equation and Theorem 1),
https://doi.org/10.48550/arXiv.1201.2243. -/
public theorem_wanted exists_unique_ultrasingular_profile (p : ℝ) (hp : 1 < p) :
    ∃ φ : ℝ → ℝ,
      IsAdmissibleProfile p φ ∧
      (∀ ψ : ℝ → ℝ, IsAdmissibleProfile p ψ → ψ =ᵐ[weightedMeasure p] φ) ∧
      ContDiff ℝ ∞ φ ∧
      (∀ ζ : ℝ, SatisfiesProfileEq p φ ζ) ∧
      (∀ ζ : ℝ, 0 < φ ζ ∧ φ ζ < 1) ∧
      StrictAntiOn φ univ ∧
      Tendsto φ atBot (𝓝 1) ∧
      Tendsto (deriv φ) atBot (𝓝 0) ∧
      Tendsto φ atTop (𝓝 0) ∧
      Tendsto (deriv φ) atTop (𝓝 0) ∧
      ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => ultraSingular p φ q.1 q.2)
        (Ioi 0 ×ˢ Ioi 0) ∧
      (∀ x t : ℝ, 0 < x → 0 < t → SatisfiesAbsorptionEq p φ x t) ∧
      (∀ t : ℝ, 0 < t → Tendsto (fun x => ultraSingular p φ x t) (𝓝[>] 0) atTop) ∧
      ∀ x : ℝ, 0 < x → Tendsto (fun t => ultraSingular p φ x t) (𝓝[>] 0) (𝓝 0)

end WantedExt.Biology.UltrasingularSelfSimilarWanted
