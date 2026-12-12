/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Physics.ProbabilityCurrentContinuity
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Order.Interval.Set.OrdConnected
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.LinearAlgebra.CrossProduct

/-! # Madelung hydrodynamic form of the Schrödinger equation -/

namespace WantedExt.Physics

open ProbabilityCurrentContinuity
open scoped BigOperators

/-- **Madelung hydrodynamic form of the Schrödinger equation.**
Let `U ⊆ ℝ³` be open and `I ⊆ ℝ` an open interval, let `m > 0`, `ℏ > 0` and `q` be real,
let `φ : I × U → ℝ` be continuous and `A : I × U → ℝ³` continuous with continuous first
partial derivatives in the space variables, let `R : I × U → (0, ∞)` and `S : I × U → ℝ` each
have continuous partial derivatives of first order in `t` and up to second order in the space
variables, and put `ψ = R * exp (i * S / ℏ)`, `D = -i * ℏ * ∇ - q * A` and
`v = m⁻¹ * (∇S - q * A)`. Then `ψ` solves the Schrödinger equation
`i * ℏ * ∂tψ = (2 * m)⁻¹ * D·(D ψ) + q * φ * ψ` on `I × U` if and only if, on `I × U`,
`∂t(R²) + ∇·(R² * v) = 0` and `∂tS + (m/2) * |v|² + q * φ - (ℏ²/2m) * (ΔR/R) = 0`.
In that case the probability current `J = m⁻¹ * Re (conj ψ * D ψ)` of `ψ` is `J = R² * v`,
so the first equation is the
continuity equation for `ρ = R²`. Moreover, when `R` is three times, `S` twice, and `φ`
and `A` once continuously differentiable in all variables, the Hamilton–Jacobi equation
implies the Euler-type equation `m * (∂t + v·∇)v = q * (E + v×B) + ∇((ℏ²/2m) * ΔR/R)`
with `E = -∇φ - ∂tA` and `B = ∇×A`, where `ΔR/R = Δ√ρ/√ρ` since `ρ = R²`.

Source: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*,
Vol. III, New Millennium Edition, Section 21-8, with Sections 21-1, 21-2 and 21-5: the source
writes the wave function through its density and phase and derives the hydrodynamic
equations of motion with the quantum-mechanical term. This statement assumes in addition
the continuity and differentiability hypotheses on `φ`, `A`, `R` and `S` stated above,
which the source leaves implicit. -/
public theorem_wanted madelung_hydrodynamic_form
    (U : Set (Fin 3 → ℝ)) (hU : IsOpen U) (I : Set ℝ) (hI : IsOpen I)
    (hInterval : I.OrdConnected) (m ℏ q : ℝ) (hm : 0 < m) (hℏ : 0 < ℏ)
    (φ : ℝ × (Fin 3 → ℝ) → ℝ) (A : ℝ × (Fin 3 → ℝ) → Fin 3 → ℝ)
    (R S : ℝ × (Fin 3 → ℝ) → ℝ)
    (hφ : ContinuousOn φ (I ×ˢ U)) (hA : ContinuousOn A (I ×ˢ U))
    (hASpace : ∀ j p, p ∈ I ×ˢ U →
      HasLineDerivAt ℝ (fun x => A (p.1, x)) (spatialPartial A j p) p.2 (Pi.single j 1))
    (hASpaceCont : ∀ j, ContinuousOn (spatialPartial A j) (I ×ˢ U))
    (hR : ∀ p ∈ I ×ˢ U, 0 < R p)
    (hRTime : ∀ p ∈ I ×ˢ U,
      HasDerivAt (fun t => R (t, p.2)) (timePartial R p) p.1)
    (hRTimeCont : ContinuousOn (timePartial R) (I ×ˢ U))
    (hRSpace : ∀ j p, p ∈ I ×ˢ U →
      HasLineDerivAt ℝ (fun x => R (p.1, x)) (spatialPartial R j p) p.2 (Pi.single j 1))
    (hRSpaceCont : ∀ j, ContinuousOn (spatialPartial R j) (I ×ˢ U))
    (hRSpaceSpace : ∀ j k p, p ∈ I ×ˢ U →
      HasLineDerivAt ℝ (fun x => spatialPartial R k (p.1, x))
        (spatialPartial (spatialPartial R k) j p) p.2 (Pi.single j 1))
    (hRSpaceSpaceCont : ∀ j k,
      ContinuousOn (spatialPartial (spatialPartial R k) j) (I ×ˢ U))
    (hSTime : ∀ p ∈ I ×ˢ U,
      HasDerivAt (fun t => S (t, p.2)) (timePartial S p) p.1)
    (hSTimeCont : ContinuousOn (timePartial S) (I ×ˢ U))
    (hSSpace : ∀ j p, p ∈ I ×ˢ U →
      HasLineDerivAt ℝ (fun x => S (p.1, x)) (spatialPartial S j p) p.2 (Pi.single j 1))
    (hSSpaceCont : ∀ j, ContinuousOn (spatialPartial S j) (I ×ˢ U))
    (hSSpaceSpace : ∀ j k p, p ∈ I ×ˢ U →
      HasLineDerivAt ℝ (fun x => spatialPartial S k (p.1, x))
        (spatialPartial (spatialPartial S k) j p) p.2 (Pi.single j 1))
    (hSSpaceSpaceCont : ∀ j k,
      ContinuousOn (spatialPartial (spatialPartial S k) j) (I ×ˢ U)) :
    let ψ : ℝ × (Fin 3 → ℝ) → ℂ :=
      fun p => (R p : ℂ) * Complex.exp (Complex.I * ((S p / ℏ : ℝ) : ℂ))
    let v : ℝ × (Fin 3 → ℝ) → Fin 3 → ℝ :=
      fun p j => (spatialPartial S j p - q * A p j) / m
    let E : ℝ × (Fin 3 → ℝ) → Fin 3 → ℝ :=
      fun p i => -spatialPartial φ i p - timePartial (fun r => A r i) p
    let B : ℝ × (Fin 3 → ℝ) → Fin 3 → ℝ := fun p i =>
      if i = 0 then spatialPartial (fun r => A r 2) 1 p - spatialPartial (fun r => A r 1) 2 p
      else if i = 1 then spatialPartial (fun r => A r 0) 2 p - spatialPartial (fun r => A r 2) 0 p
      else spatialPartial (fun r => A r 1) 0 p - spatialPartial (fun r => A r 0) 1 p
    let Q : ℝ × (Fin 3 → ℝ) → ℝ :=
      fun r => ℏ ^ 2 / (2 * m) * ((∑ j, spatialPartial (spatialPartial R j) j r) / R r)
    ((∀ p ∈ I ×ˢ U, Complex.I * (ℏ : ℂ) * timePartial ψ p =
        kineticOperator ℏ q A ψ p / ((2 * m : ℝ) : ℂ) + ((q * φ p : ℝ) : ℂ) * ψ p) ↔
      (∀ p ∈ I ×ˢ U, timePartial (fun r => (R r) ^ 2) p +
        (∑ j, spatialPartial (fun r => (R r) ^ 2 * v r j) j p) = 0) ∧
      (∀ p ∈ I ×ˢ U, timePartial S p + (m / 2) * (∑ j, (v p j) ^ 2) + q * φ p -
        (ℏ ^ 2 / (2 * m)) * ((∑ j, spatialPartial (spatialPartial R j) j p) / R p) = 0)) ∧
    (((∀ p ∈ I ×ˢ U, timePartial (fun r => (R r) ^ 2) p +
        (∑ j, spatialPartial (fun r => (R r) ^ 2 * v r j) j p) = 0) ∧
      (∀ p ∈ I ×ˢ U, timePartial S p + (m / 2) * (∑ j, (v p j) ^ 2) + q * φ p -
        (ℏ ^ 2 / (2 * m)) * ((∑ j, spatialPartial (spatialPartial R j) j p) / R p) = 0)) →
      ∀ p ∈ I ×ˢ U, ∀ j, current m ℏ q A ψ p j = (R p) ^ 2 * v p j) ∧
    (ContDiffOn ℝ 3 R (I ×ˢ U) → ContDiffOn ℝ 2 S (I ×ˢ U) →
      ContDiffOn ℝ 1 φ (I ×ˢ U) → ContDiffOn ℝ 1 A (I ×ˢ U) →
      ((∀ p ∈ I ×ˢ U, timePartial S p + (m / 2) * (∑ j, (v p j) ^ 2) + q * φ p -
        (ℏ ^ 2 / (2 * m)) * ((∑ j, spatialPartial (spatialPartial R j) j p) / R p) = 0) →
        ∀ p ∈ I ×ˢ U, ∀ i, m * (timePartial (fun r => v r i) p +
          ∑ j, v p j * spatialPartial (fun r => v r i) j p) =
          q * (E p i + (crossProduct (v p) (B p)) i) + spatialPartial Q i p))

end WantedExt.Physics
