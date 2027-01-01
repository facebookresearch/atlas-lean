/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import PhyslibExt.Electromagnetism.MaxwellHomogeneousLinearMedium
public import Physlib.SpaceAndTime.Space.Derivatives.Curl
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Matrix.Basic

/-! # The TE10 mode of a rectangular waveguide -/

open Set

namespace WantedExt.Physics.RectangularWaveguideTE10Mode

noncomputable def te10E (a E₀ ω β : ℝ) :
    Space 3 × ℝ → EuclideanSpace ℝ (Fin 3) :=
  fun p => WithLp.toLp 2
    ![0, E₀ * Real.sin (Real.pi * p.1 0 / a) * Real.sin (ω * p.2 - β * p.1 2), 0]

noncomputable def te10H (a E₀ ω μ β : ℝ) :
    Space 3 × ℝ → EuclideanSpace ℝ (Fin 3) :=
  fun p => WithLp.toLp 2
    ![-β * E₀ / (ω * μ) * Real.sin (Real.pi * p.1 0 / a) *
      Real.sin (ω * p.2 - β * p.1 2),
      0,
      Real.pi * E₀ / (ω * μ * a) * Real.cos (Real.pi * p.1 0 / a) *
      Real.cos (ω * p.2 - β * p.1 2)]

def waveguideInterior (a b : ℝ) : Set (Space 3) :=
  {p | 0 < p 0 ∧ p 0 < a ∧ 0 < p 1 ∧ p 1 < b}

def wallConds (a b μ : ℝ)
    (E H : Space 3 × ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  (∀ p : Space 3, ∀ t : ℝ, (p 0 = 0 ∨ p 0 = a) → 0 ≤ p 1 → p 1 ≤ b →
    (E (p, t)) 1 = 0 ∧ (E (p, t)) 2 = 0 ∧ (μ • H (p, t)) 0 = 0)
  ∧ (∀ p : Space 3, ∀ t : ℝ, (p 1 = 0 ∨ p 1 = b) → 0 ≤ p 0 → p 0 ≤ a →
    (E (p, t)) 0 = 0 ∧ (E (p, t)) 2 = 0 ∧ (μ • H (p, t)) 1 = 0)

/-- **The TE10 mode of a rectangular waveguide filled with a homogeneous medium**

Let a waveguide of cross-section `[0, a] × [0, b]` with `a, b > 0` be filled with a
lossless homogeneous medium of permittivity `ε > 0` and permeability `μ > 0`. For
`E₀ ≠ 0`, `ω > 0` and real `β`, the fields `te10E` and `te10H` are
`E = (0, E₀ sin (πx/a) sin (ωt - βz), 0)` and
`H = (-βE₀/(ωμ) sin (πx/a) sin (ωt - βz), 0, πE₀/(ωμa) cos (πx/a) cos (ωt - βz))`.
On the open interior `Ω = {p | 0 < x < a ∧ 0 < y < b}` over all times, `(E, H)`
solves the source-free Maxwell equations with `σ = 0` and satisfies the
perfect-conductor wall conditions (vanishing tangential `E` and normal `B = μH`
on the four side walls) if and only if `β ^ 2 = ω ^ 2 * ε * μ - (π / a) ^ 2`.
Hence a real propagation constant exists exactly at or above the cutoff
`π / (a * √(ε * μ)) ≤ ω`. The divergence equations, Faraday's law and the wall
conditions hold for every `β`; the `y`-component of Ampère's law holds exactly when
`β ^ 2 + (π / a) ^ 2 = ω ^ 2 * ε * μ`.

Source: D. H. Staelin, *Electromagnetics and Applications*, §9.3, "Waves guided within
Cartesian boundaries", Eq. (9.3.22), rectangular-guide cutoff (indices `(1, 0)`, wave
speed `1 / √(εμ)`):
https://phys.libretexts.org/Bookshelves/Electricity_and_Magnetism/Electromagnetics_and_Applications_%28Staelin%29/09%3A_Electromagnetic_Waves/9.03%3A_Waves_guided_within_Cartesian_boundaries

Source: J. D. Jackson, *Classical Electrodynamics*, 3rd ed., Wiley, 1999, §8.1 and §8.4.

Source: D. M. Pozar, *Microwave Engineering*, 4th ed., Wiley, 2012, §3.3. -/
public theorem_wanted rectangularWaveguideTE10Mode
    (a b ε μ E₀ ω β : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hε : 0 < ε) (hμ : 0 < μ)
    (hE₀ : E₀ ≠ 0) (hω : 0 < ω)
    : ((WantedExt.Physics.MaxwellHomogeneousLinearMedium.solvesMaxwell
          (waveguideInterior a b) Set.univ ε μ 0
          (te10E a E₀ ω β) (te10H a E₀ ω μ β)
        ∧ wallConds a b μ (te10E a E₀ ω β) (te10H a E₀ ω μ β))
        ↔ β ^ 2 = ω ^ 2 * ε * μ - (Real.pi / a) ^ 2)
      ∧ (((∃ β' : ℝ, β' ^ 2 = ω ^ 2 * ε * μ - (Real.pi / a) ^ 2)
        ↔ Real.pi / (a * Real.sqrt (ε * μ)) ≤ ω))
      ∧ ((∀ x ∈ waveguideInterior a b, ∀ (t : ℝ),
          Space.div (fun y => te10E a E₀ ω β (y, t)) x = 0)
        ∧ (∀ x ∈ waveguideInterior a b, ∀ (t : ℝ),
          Space.div (fun y => te10H a E₀ ω μ β (y, t)) x = 0)
        ∧ (∀ x ∈ waveguideInterior a b, ∀ (t : ℝ),
          Space.curl (fun y => te10E a E₀ ω β (y, t)) x
            = (-μ) • deriv (fun τ : ℝ => te10H a E₀ ω μ β (x, τ)) t)
        ∧ wallConds a b μ (te10E a E₀ ω β) (te10H a E₀ ω μ β))
      ∧ (((∀ x ∈ waveguideInterior a b, ∀ (t : ℝ),
          (Space.curl (fun y => te10H a E₀ ω μ β (y, t)) x) 1
            = ((0 : ℝ) • te10E a E₀ ω β (x, t)
              + ε • deriv (fun τ : ℝ => te10E a E₀ ω β (x, τ)) t) 1)
        ↔ β ^ 2 + (Real.pi / a) ^ 2 = ω ^ 2 * ε * μ))

end WantedExt.Physics.RectangularWaveguideTE10Mode
