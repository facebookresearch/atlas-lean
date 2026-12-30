/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Calculus.TangentCone.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import MathlibExt.Analysis.Domain.BoundedLipschitzDomain

/-! # Hollow conducting guides and the rectangular TE and TM spectrum -/

open InnerProductSpace Laplacian Set
open MathlibExt.Analysis.Domain.BoundedLipschitzDomain (IsBoundedLipschitzDomain)

namespace WantedExt.Physics

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Phasor" => (Fin 3 → Plane → ℂ)
local notation "ModeIndex" => (Bool × ℕ × ℕ)

/-- Let the side lengths `a, b`, constant permittivity `ε`, permeability `μ` and angular
frequency `ω` all be positive, and set `v = 1 / √(εμ)`. The complex components of `E, H`
are indexed by `x, y, z` in that order. Suppressing `exp(i(βz - ωt))` replaces the axial
and time derivatives by multiplication by `iβ` and `-iω`. A solution is continuously
differentiable in the cross-section and continuous on its closure, satisfies the source-free
curl and divergence equations in the interior, and has zero tangential `E` and normal
`H` at the perfectly conducting walls. Each transverse wall tangent `τ` gives the normal
`(τᵧ, -τₓ)`; at a corner both incident faces count.

* For a bounded simply connected Lipschitz domain `D` with piecewise smooth boundary
  (a finite union of `C¹` arcs), the boundary is connected. If `β = ω/v` and both axial
  components vanish in `D`, the transverse electric field has zero curl and divergence.
  It is the negative gradient of a harmonic potential continuous on the closure, constant
  on the boundary and throughout the closure. Both fields vanish in `D`.
* On `(0,a) × (0,b)`, index a mode by `(te,m,n)`. For TE (`te = true`), the natural
  indices are not both zero, `E_z = 0` and `H_z = A cos(mπx/a) cos(nπy/b)` has zero
  normal derivative. For TM (`te = false`), both indices are positive, `H_z = 0` and
  `E_z = A sin(mπx/a) sin(nπy/b)` vanishes at the wall. For every nonzero complex `A`
  this profile is nonzero somewhere inside and solves the transverse Helmholtz equation
  with `k_c > 0` and `k_c² = (mπ/a)² + (nπ/b)²`.

Write `∇` for the transverse gradient and `J(x,y) = (y,-x)`. With transverse components
`E⊥ = (i/k_c²)(β∇E_z + ωμ J∇H_z)` and `H⊥ = (i/k_c²)(β∇H_z - ωε J∇E_z)`, each such mode
solves Maxwell's equations with the wall conditions exactly for `β² = ω²εμ - k_c²`.
Complex roots exist, and a positive real root exists exactly for `ω > v k_c`. At fixed
complex `β` every rectangular-guide solution is a finite superposition of modes with that
dispersion relation, allowing mixtures at a repeated cutoff and the empty sum for the zero
field. If `a > b`, TE₁₀ alone minimizes the cutoff frequency `v k_c`, at `πv/a`.

Source: ATLAS, *TE and TM modes of a rectangular PEC waveguide and nonexistence of TEM modes*,
theorem, parts 1–2 and expansion. The page cites J. D. Jackson, *Classical Electrodynamics*,
3rd ed., Wiley, 1999, §§8.2–8.4, pp. 356–365 (not read; unverified) and
[R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Vol. II
(Chapter 24)][feynman2010lecturesII] (not read; unverified). -/
public theorem_wanted rectangularWaveguideModes (a b ε μ ω : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hε : 0 < ε) (hμ : 0 < μ) (hω : 0 < ω) :
    let v := 1 / Real.sqrt (ε * μ)
    let dx (f : Plane → ℂ) (p : Plane) := fderiv ℝ f p (EuclideanSpace.single 0 1)
    let dy (f : Plane → ℂ) (p : Plane) := fderiv ℝ f p (EuclideanSpace.single 1 1)
    let curlEq (β c : ℂ) (F G : Phasor) (p : Plane) :=
      dy (F 2) p - Complex.I * β * F 1 p = c * G 0 p ∧
      Complex.I * β * F 0 p - dx (F 2) p = c * G 1 p ∧
      dx (F 1) p - dy (F 0) p = c * G 2 p
    let solves (D : Set Plane) (β : ℂ) (E H : Phasor) :=
      (∀ j, ContDiffOn ℝ 1 (E j) D ∧ ContDiffOn ℝ 1 (H j) D ∧
        ContinuousOn (E j) (closure D) ∧ ContinuousOn (H j) (closure D)) ∧
      (∀ p ∈ D, curlEq β (Complex.I * ω * μ) E H p ∧ curlEq β (-Complex.I * ω * ε) H E p ∧
        dx (E 0) p + dy (E 1) p + Complex.I * β * E 2 p = 0 ∧
        dx (H 0) p + dy (H 1) p + Complex.I * β * H 2 p = 0) ∧
      (∀ p ∈ frontier D, E 2 p = 0 ∧ ∀ τ ∈ tangentConeAt ℝ (frontier D) p,
        τ 0 * E 0 p + τ 1 * E 1 p = 0 ∧ τ 1 * H 0 p - τ 0 * H 1 p = 0)
    let R : Set Plane := {p | p 0 ∈ Ioo 0 a ∧ p 1 ∈ Ioo 0 b}
    let allowed (j : ModeIndex) :=
      if j.1 then j.2.1 ≠ 0 ∨ j.2.2 ≠ 0 else 0 < j.2.1 ∧ 0 < j.2.2
    let kx (j : ModeIndex) := j.2.1 * Real.pi / a
    let ky (j : ModeIndex) := j.2.2 * Real.pi / b
    let kc (j : ModeIndex) := Real.sqrt (kx j ^ 2 + ky j ^ 2)
    let dispersion (j : ModeIndex) (β : ℂ) := β ^ 2 = ↑(ω ^ 2 * ε * μ - kc j ^ 2)
    let profile (j : ModeIndex) (A : ℂ) (p : Plane) :=
      let trig := if j.1 then Real.cos else Real.sin
      A * trig (kx j * p 0) * trig (ky j * p 1)
    let mode (j : ModeIndex) (A β : ℂ) : Phasor × Phasor :=
      let e : Plane → ℂ := if j.1 then 0 else profile j A
      let h : Plane → ℂ := if j.1 then profile j A else 0
      let c := Complex.I / (kc j : ℂ) ^ 2
      (![fun p => c * (β * dx e p + ω * μ * dy h p),
         fun p => c * (β * dy e p - ω * μ * dx h p), e],
       ![fun p => c * (β * dx h p - ω * ε * dy e p),
         fun p => c * (β * dy h p + ω * ε * dx e p), h])
    (∀ D : Set Plane, IsBoundedLipschitzDomain D → IsSimplyConnected D →
      (∃ (N : ℕ) (γ : Fin N → ℝ → Plane), (∀ i, ContDiffOn ℝ 1 (γ i) (Icc 0 1)) ∧
        frontier D = ⋃ i, γ i '' Icc 0 1) →
      IsConnected (frontier D) ∧ ∀ E H : Phasor, solves D (ω / v : ℝ) E H →
        (∀ p ∈ D, E 2 p = 0 ∧ H 2 p = 0) →
        (∀ p ∈ D, dx (E 1) p - dy (E 0) p = 0 ∧ dx (E 0) p + dy (E 1) p = 0) ∧
        (∃ (φ : Plane → ℂ) (V : ℂ), ContinuousOn φ (closure D) ∧ HarmonicOnNhd φ D ∧
          (∀ p ∈ D, E 0 p = -dx φ p ∧ E 1 p = -dy φ p) ∧
          (∀ p ∈ frontier D, φ p = V) ∧ ∀ p ∈ closure D, φ p = V) ∧
        ∀ p ∈ D, ∀ i, E i p = 0 ∧ H i p = 0) ∧
    (∀ j : ModeIndex, allowed j →
      0 < kc j ∧ kc j ^ 2 = kx j ^ 2 + ky j ^ 2 ∧ (∃ β : ℂ, dispersion j β) ∧
      ((∃ β : ℝ, 0 < β ∧ dispersion j β) ↔ v * kc j < ω) ∧
      ∀ A : ℂ, A ≠ 0 →
        let ψ := profile j A
        (∃ p ∈ R, ψ p ≠ 0) ∧ (∀ p ∈ R, (Δ ψ) p + (kc j : ℂ) ^ 2 * ψ p = 0) ∧
        (∀ p ∈ frontier R, if j.1 then
          ∀ τ ∈ tangentConeAt ℝ (frontier R) p, τ 1 * dx ψ p - τ 0 * dy ψ p = 0
          else ψ p = 0) ∧
        ∀ β : ℂ, solves R β (mode j A β).1 (mode j A β).2 ↔ dispersion j β) ∧
    (∀ (β : ℂ) (E H : Phasor), solves R β E H →
      ∃ (s : Finset ModeIndex) (A : ModeIndex → ℂ),
        (∀ j ∈ s, allowed j ∧ dispersion j β) ∧ ∀ p ∈ R, ∀ i,
          E i p = ∑ j ∈ s, (mode j (A j) β).1 i p ∧
          H i p = ∑ j ∈ s, (mode j (A j) β).2 i p) ∧
    (b < a → v * kc (true, 1, 0) = Real.pi * v / a ∧
      ∀ j, allowed j → j ≠ (true, 1, 0) → v * kc (true, 1, 0) < v * kc j)

end WantedExt.Physics
