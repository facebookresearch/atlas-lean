/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import Mathlib.Analysis.SpecialFunctions.Exp

/-! # Vacuum persistence for a linearly forced harmonic oscillator -/

open MeasureTheory Complex

namespace WantedExt.Physics

/-- In units `ℏ = m = 1`, let `ω > 0` and let the continuous real force `γ` vanish outside
the finite interval `[t₀, t₁]`, with `t₀ ≤ t₁`. On the Schwartz core in `L²(ℝ)`, position is
`q f x = x * f x`, and the ladder operators are `a = (ω q + d/dx) / √(2ω)` and
`a† = (ω q - d/dx) / √(2ω)`. Thus `q = (a + a†) / √(2ω)` and
`H₀ = ω (a† a + 1/2) = -(1/2) d²/dx² + (ω²/2) q²`.
Let `φ₀` be normalized and annihilated by `a`, hence the ground state of energy `ω / 2`.
Let `U(t,s)` be the unitary propagator for `H(t) = H₀ - γ(t) q`.

The propagator is specified by identity and composition, strong continuity, and the weak
Schrödinger equation tested against every Schwartz function. These are the standard propagator
conditions; the unbounded operators act on the Schwartz core, rather than on all of `L²(ℝ)`.
The complex inner product is conjugate-linear in its first argument.

Removing the free ground-state phase gives the double-integral exponential below. Its modulus
is `exp (-‖γ̂(ω)‖² / (4ω)) ≤ 1`, where `γ̂(ω) = ∫ t, exp (-iωt) γ(t)`, and the survival
probability is `exp (-‖γ̂(ω)‖² / (2ω))`.

Sources: R. P. Feynman, *Mathematical Formulation of the Quantum Theory of Electromagnetic
Interaction*, Physical Review 80 (1950), 440–457, Section 3, equations (13)–(15) and footnote 8,
doi:10.1103/PhysRev.80.440; R. P. Feynman, *Space-Time Approach to Non-Relativistic Quantum
Mechanics*, Reviews of Modern Physics 20 (1948), 367–387, doi:10.1103/RevModPhys.20.367;
M. Srednicki, *Quantum Field Theory* (2007), Chapter 7, equations (7.1)–(7.3), (7.9)–(7.11),
and (7.14), doi:10.1017/CBO9780511813917. -/
public theorem_wanted forced_harmonic_oscillator_vacuum_persistence
    (ω t₀ t₁ : ℝ) (hω : 0 < ω) (hTimes : t₀ ≤ t₁)
    (γ : ℝ → ℝ) (hContinuousForce : Continuous γ)
    (hSupport : ∀ t : ℝ, t ∉ Set.Icc t₀ t₁ → γ t = 0)
    (φ₀ : SchwartzMap ℝ ℂ) (hNormalized : ‖φ₀.toLp 2 volume‖ = 1)
    (U : ℝ → ℝ → Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ 2 volume)
    (hIdentity : ∀ s : ℝ, ∀ ψ : Lp ℂ 2 (volume : Measure ℝ), U s s ψ = ψ)
    (hComposition : ∀ r s t : ℝ, ∀ ψ : Lp ℂ 2 (volume : Measure ℝ),
      U t s (U s r ψ) = U t r ψ)
    (hStrongContinuous : ∀ s : ℝ, ∀ ψ : Lp ℂ 2 (volume : Measure ℝ),
      Continuous (fun t : ℝ => U t s ψ)) :
    let q : SchwartzMap ℝ ℂ →L[ℂ] SchwartzMap ℝ ℂ :=
      SchwartzMap.smulLeftCLM ℂ (fun x : ℝ => (x : ℂ))
    let D := SchwartzMap.derivCLM ℂ ℂ
    let a := ((Real.sqrt (2 * ω) : ℂ)⁻¹) • ((ω : ℂ) • q + D)
    let ad := ((Real.sqrt (2 * ω) : ℂ)⁻¹) • ((ω : ℂ) • q - D)
    let H₀ := (ω : ℂ) • (ad ∘L a + (1 / 2 : ℂ) • ContinuousLinearMap.id ℂ _)
    let H := fun t : ℝ => H₀ - (γ t : ℂ) • q
    ∀ (hGround : a φ₀ = 0)
      (hEvolution : ∀ s t : ℝ, ∀ f : SchwartzMap ℝ ℂ,
        ∀ ψ : Lp ℂ 2 (volume : Measure ℝ),
        HasDerivAt (fun τ : ℝ => inner ℂ (f.toLp 2 volume) (U τ s ψ))
          (-I * inner ℂ ((H t f).toLp 2 volume) (U t s ψ)) t),
    let amplitude := inner ℂ (φ₀.toLp 2 volume) (U t₁ t₀ (φ₀.toLp 2 volume))
    let vacuum := exp (I * (ω * (t₁ - t₀) / 2 : ℝ)) * amplitude
    let γhat := ∫ t : ℝ, exp (-I * (ω * t : ℝ)) * (γ t : ℂ)
    vacuum = exp (-(1 / (4 * ω) : ℝ) *
      ∫ t : ℝ, ∫ s : ℝ, exp (-I * (ω * |t - s| : ℝ)) * (γ t : ℂ) * (γ s : ℂ)) ∧
    ‖vacuum‖ = Real.exp (-(‖γhat‖ ^ 2) / (4 * ω)) ∧
    ‖vacuum‖ ≤ 1 ∧
    ‖amplitude‖ ^ 2 = Real.exp (-(‖γhat‖ ^ 2) / (2 * ω))

end WantedExt.Physics
