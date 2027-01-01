/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.CrossProduct

/-! # Drift of a charge in crossed uniform electric and magnetic fields -/

open Matrix Real

namespace WantedExt.Physics

/-- **Drift of a charge in crossed uniform electric and magnetic fields.**
Let `q ≠ 0`, `m > 0`, and let `E, B` be constant vectors of `ℝ³`, written `Fin 3 → ℝ`, with
`B ≠ 0` and `E ⬝ᵥ B = 0`. Write `|w| = √(w ⬝ᵥ w)`, `b = |B|⁻¹ • B`, and put
`v_d = (E × B) / |B|²`, `Ω = -(q / m) • B` and `k = q |B| / m`. The nonrelativistic Lorentz
equation for a `C²` trajectory `x : ℝ → ℝ³` is `m ẍ = q (E + ẋ × B)`.

1. `E + v_d × B = 0` and `|v_d| = |E| / |B|`.
2. A `C²` trajectory `x` solves the Lorentz equation if and only if `w = ẋ - v_d` solves the
   magnetic equation `m ẇ = q (w × B)`.
3. Every solution is `x(t) = x(0) + v_d t + y(t)`, where `y` is a motion in the field `B` alone:
   its velocity along `b` is constant, and there is a point `y_c` such that
   `r(t) = y(t) - y_c - (ẏ(0) ⬝ᵥ b) t b` stays perpendicular to `b` and rotates with angular
   velocity vector `Ω`, `ṙ = Ω × r`, so `r` is a uniform circular motion in the plane
   perpendicular to `B` (of radius `0` when `ẏ(0)` is parallel to `B`).
4. A solution starting at rest, `ẋ(0) = 0`, has the trajectory
   `x(t) = x(0) + (t - sin(k t) / k) v_d - ((1 - cos(k t)) / k) (v_d × b)` in the plane through
   `x(0)` perpendicular to `B`. This is a cycloid for `E ≠ 0`; for `E = 0` the particle stays at rest.

The drift velocity `v_d` does not depend on `q` or `m`. The statement is nonrelativistic; the
relativistic form, which holds in the frame moving with `v_d` when `|E| < c |B|`, is not part of
it.

Source: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume II,
New Millennium Edition, Basic Books (2010), Section 29-8. -/
public theorem_wanted crossedField_drift {q m : ℝ} (hq : q ≠ 0) (hm : 0 < m)
    (E B : Fin 3 → ℝ) (hB : B ≠ 0) (hEB : E ⬝ᵥ B = 0) :
    let nrm : (Fin 3 → ℝ) → ℝ := fun w => √(w ⬝ᵥ w)
    let b : Fin 3 → ℝ := (nrm B)⁻¹ • B
    let vd : Fin 3 → ℝ := (B ⬝ᵥ B)⁻¹ • (E ⨯₃ B)
    let Ω : Fin 3 → ℝ := -(q / m) • B
    let k : ℝ := q * nrm B / m
    let Lorentz : (ℝ → Fin 3 → ℝ) → Prop := fun x =>
      ∀ t, m • deriv (deriv x) t = q • (E + deriv x t ⨯₃ B)
    (E + vd ⨯₃ B = 0 ∧ nrm vd = nrm E / nrm B) ∧
    (∀ x : ℝ → Fin 3 → ℝ, ContDiff ℝ 2 x →
      (Lorentz x ↔ ∀ t, m • deriv (fun s => deriv x s - vd) t =
        q • ((deriv x t - vd) ⨯₃ B))) ∧
    (∀ x : ℝ → Fin 3 → ℝ, ContDiff ℝ 2 x → Lorentz x →
      let y : ℝ → Fin 3 → ℝ := fun t => x t - x 0 - t • vd
      (∀ t, deriv y t ⬝ᵥ b = deriv y 0 ⬝ᵥ b) ∧
      ∃ yc : Fin 3 → ℝ,
        let r : ℝ → Fin 3 → ℝ := fun t => y t - yc - ((deriv y 0 ⬝ᵥ b) * t) • b
        ∀ t, r t ⬝ᵥ b = 0 ∧ deriv r t = Ω ⨯₃ r t) ∧
    ∀ x : ℝ → Fin 3 → ℝ, ContDiff ℝ 2 x → Lorentz x → deriv x 0 = 0 →
      ∀ t, x t = x 0 + (t - sin (k * t) / k) • vd - ((1 - cos (k * t)) / k) • (vd ⨯₃ b)

end WantedExt.Physics
