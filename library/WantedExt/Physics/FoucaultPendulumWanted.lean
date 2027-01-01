/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import PhyslibExt.EarthScience.RotatingFrameAcceleration

/-!
# Small-amplitude equations of the Foucault pendulum

The local coordinates point east, north and up, with the origin at the hanging equilibrium.
The acceleration `aI` pairs the frame transport expression with its decomposition. Subtracting
its centripetal term in Newton's law accounts for using effective rather than bare gravity.
-/

open scoped Matrix Real Topology

namespace WantedExt.Physics

/-- **Small-amplitude equations of the Foucault pendulum.** A point mass `m > 0` hangs from
`(0, 0, ℓ)` on a massless inextensible cable of length `ℓ > 0`. In east, north, up coordinates
fixed to Earth, the hanging branch has height `z = ℓ - √(ℓ² - x² - y²)` above equilibrium.
At latitude `φ ∈ [-π/2, π/2]` the constant rotation vector is `W = (0, Ω cos φ, Ω sin φ)`
with `Ω > 0`. Write `ω₀ = √(g/ℓ)` for effective gravity `g > 0` (centrifugal term absorbed).
Near the time in question the position `r = (x, y, z)` has velocity `v` and acceleration `a`.
The only forces besides effective gravity are cable tension `-T (r - (0, 0, ℓ))/ℓ` and the
Coriolis force `-2m W × v`. There is no drag or suspension correction.

Suppose `|x|, |y| ≤ εℓ` and `|x'|, |y'| ≤ εω₀ℓ` there, with `ε ≤ 1/2` (so `ε ≥ 0`). Then
`z = O(ε²ℓ)`, `z' = O(ε²ω₀ℓ)` and `T = mg (1 + O(ε²) + O(εΩ/ω₀))`. For the vertical
rotation component `Ωz = Ω sin φ`, put `k = 2Ωz`. The horizontal equations are
`x'' = -ω₀²x + k y' + Rx` and `y'' = -ω₀²y - k x' + Ry`. The restoring and coupling terms
are respectively `O(εω₀²ℓ)` and `O(εΩω₀ℓ)`; each remainder is `O(ε³ω₀²ℓ + ε²Ωω₀ℓ)`. One
constant works for all these bounds, including at the equator (`k = 0`) and the poles
(`k = ±2Ω`). At fixed physical parameters `z'' = O(ε²ω₀²ℓ)` uniformly in latitude.

The north component `Ωₙ = Ω cos φ` enters through the vertical equation
`z'' = -g + T(ℓ - z)/(mℓ) + 2Ωₙ x'` and the term `-2Ωₙ z'` in `Rx`. The remaining parts
of `Rx` and `Ry` are `-d x` and `-d y` with `d = T/(mℓ) - ω₀²`. Thus `ζ = x + i y` satisfies
`ζ'' + i k ζ' + ω₀²ζ = Rx + i Ry`, zero to first order. This approximation excludes
amplitude-dependent precession of elliptical swings.

Source: [ATLAS, *Small-amplitude equations of the Foucault pendulum*, Physics roadmap,
2026 (Model, Statement, Expansion and Sources)][atlas2026FoucaultPendulum]. The model and
error estimates follow this page. Its bibliography lists
L. Foucault (1851, pp. 135–138) (not read; unverified) and [R. Fitzpatrick,
*Newtonian Dynamics*, PHY 336K lecture notes, University of Texas at Austin, date unknown
(Foucault Pendulum, Eqs. (438)–(445)) (not read; unverified)][fitzpatrickNewtonianDynamics336k]. -/
public theorem_wanted foucault_pendulum_small_amplitude_equations :
    ∃ C : ℝ, 0 < C ∧ ∀ Ω : ℝ, 0 < Ω →
    let Ωz (φ : ℝ) := Ω * Real.sin φ
    let k (φ : ℝ) := 2 * Ωz φ
    k 0 = 0 ∧ k (π / 2) = 2 * Ω ∧ k (-(π / 2)) = -(2 * Ω) ∧
    ∀ m ℓ g : ℝ, 0 < m → 0 < ℓ → 0 < g →
    let ω₀ := Real.sqrt (g / ℓ)
    ∃ Cz : ℝ, 0 < Cz ∧ ∀ φ ε : ℝ, φ ∈ Set.Icc (-(π / 2)) (π / 2) → ε ≤ 1 / 2 →
    let Ωₙ := Ω * Real.cos φ
    let W : Fin 3 → ℝ := ![0, Ωₙ, Ωz φ]
    ∀ (x y T : ℝ → ℝ) (v a : ℝ → Fin 3 → ℝ) (t : ℝ),
    let z (u : ℝ) := ℓ - Real.sqrt (ℓ ^ 2 - x u ^ 2 - y u ^ 2)
    let r (u : ℝ) : Fin 3 → ℝ := ![x u, y u, z u]
    let aI (u : ℝ) : {b : Fin 3 → ℝ // b = a u + 2 • (W ⨯₃ v u) + W ⨯₃ (W ⨯₃ r u)} :=
      ⟨(a u + W ⨯₃ v u) + W ⨯₃ (v u + W ⨯₃ r u),
        EarthScience.rotating_acceleration_decomposition W (v u) (a u) (r u)⟩
    (∀ᶠ u in 𝓝 t, HasDerivAt r (v u) u ∧ HasDerivAt v (a u) u ∧
      m • ((aI u).val - W ⨯₃ (W ⨯₃ r u)) =
        ![0, 0, -(m * g)] - (T u / ℓ) • (r u - ![0, 0, ℓ]) ∧
      |x u| ≤ ε * ℓ ∧ |y u| ≤ ε * ℓ ∧
      |v u 0| ≤ ε * ω₀ * ℓ ∧ |v u 1| ≤ ε * ω₀ * ℓ) →
    let d := T t / (m * ℓ) - ω₀ ^ 2
    let Rx := -d * x t - 2 * Ωₙ * v t 2
    let Ry := -d * y t
    let E := ε ^ 3 * ω₀ ^ 2 * ℓ + ε ^ 2 * Ω * ω₀ * ℓ
    let ζ (u : ℝ) : ℂ := x u + Complex.I * y u
    |z t| ≤ C * (ε ^ 2 * ℓ) ∧ |v t 2| ≤ C * (ε ^ 2 * ω₀ * ℓ) ∧
    |a t 2| ≤ Cz * (ε ^ 2 * ω₀ ^ 2 * ℓ) ∧
    (∃ α β : ℝ, T t = m * g * (1 + α + β) ∧ |α| ≤ C * ε ^ 2 ∧ |β| ≤ C * (ε * Ω / ω₀)) ∧
    a t 2 = -g + T t / (m * ℓ) * (ℓ - z t) + 2 * Ωₙ * v t 0 ∧
    a t 0 = -(ω₀ ^ 2) * x t + k φ * v t 1 + Rx ∧
    a t 1 = -(ω₀ ^ 2) * y t - k φ * v t 0 + Ry ∧
    max |ω₀ ^ 2 * x t| |ω₀ ^ 2 * y t| ≤ C * (ε * ω₀ ^ 2 * ℓ) ∧
    max |k φ * v t 1| |k φ * v t 0| ≤ C * (ε * Ω * ω₀ * ℓ) ∧
    |Rx| ≤ C * E ∧ |Ry| ≤ C * E ∧
    HasDerivAt ζ ((v t 0 : ℂ) + Complex.I * v t 1) t ∧
    HasDerivAt (deriv ζ) ((a t 0 : ℂ) + Complex.I * a t 1) t ∧
    deriv (deriv ζ) t + Complex.I * k φ * deriv ζ t + (ω₀ : ℂ) ^ 2 * ζ t =
      (Rx : ℂ) + Complex.I * Ry

end WantedExt.Physics
