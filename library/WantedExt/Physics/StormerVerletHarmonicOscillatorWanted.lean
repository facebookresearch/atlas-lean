/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Logic.Function.Iterate
public import PhyslibExt.Mechanics.HarmonicMechanics

open scoped Matrix

namespace WantedExt.Physics

/-- For frequency `ω > 0` and step size `h > 0`, velocity Störmer–Verlet for
`q'' = -ω² q` has matrix `[[a, h], [-h * c, a]]`, where
`a = 1 - h²ω²/2` and `c = ω²(1 - h²ω²/4)`, and determinant one. It preserves
`I(q, v) = v² + c q²` for every positive step size. All forward orbits are bounded
if and only if `hω < 2`. At `hω = 2` some orbit grows linearly, and at `hω > 2`
some orbit grows exponentially: growth means positive upper and lower bounds
on the state norm by multiples of `n + 1` or `ρ ^ n`, respectively, with `ρ > 1`.
In the stable regime `κ = 1 - h²ω²/4 ∈ (0, 1)`, and the unit-mass oscillator
energy at every iterate lies between `κ` and `κ⁻¹` times its initial value.

Source: E. Hairer, C. Lubich and G. Wanner, *Geometric numerical integration
illustrated by the Störmer–Verlet method*, Acta Numerica 12 (2003), 399–450,
https://doi.org/10.1017/S0962492902000144. -/
public theorem_wanted stormer_verlet_harmonic_oscillator (ω h : ℝ)
    (hω : 0 < ω) (hh : 0 < h) :
    let step : ℝ × ℝ → ℝ × ℝ := fun z =>
      let vHalf := z.2 - (h / 2) * ω ^ 2 * z.1
      let qNext := z.1 + h * vHalf
      (qNext, vHalf - (h / 2) * ω ^ 2 * qNext)
    let orbit : ℝ × ℝ → ℕ → ℝ × ℝ := fun z n => step^[n] z
    let κ : ℝ := 1 - h ^ 2 * ω ^ 2 / 4
    let a : ℝ := 1 - h ^ 2 * ω ^ 2 / 2
    let c : ℝ := ω ^ 2 * κ
    let M : Matrix (Fin 2) (Fin 2) ℝ := !![a, h; -h * c, a]
    let I : ℝ × ℝ → ℝ := fun z => z.2 ^ 2 + c * z.1 ^ 2
    let E : ℝ × ℝ → ℝ := fun z =>
      PhyslibExt.Mechanics.HarmonicMechanics.oscillatorEnergy 1 (ω ^ 2) z.1 z.2
    ((∀ z : ℝ × ℝ, ![(step z).1, (step z).2] = M *ᵥ ![z.1, z.2]) ∧
      M.det = 1) ∧
    (∀ z : ℝ × ℝ, I (step z) = I z) ∧
    ((∀ z : ℝ × ℝ, Bornology.IsBounded (Set.range (orbit z))) ↔ h * ω < 2) ∧
    (h * ω = 2 → ∃ (z : ℝ × ℝ) (A B : ℝ), 0 < A ∧ 0 < B ∧
      ∀ n : ℕ, A * ((n : ℝ) + 1) ≤ ‖orbit z n‖ ∧
        ‖orbit z n‖ ≤ B * ((n : ℝ) + 1)) ∧
    (2 < h * ω → ∃ (z : ℝ × ℝ) (ρ A B : ℝ), 1 < ρ ∧ 0 < A ∧ 0 < B ∧
      ∀ n : ℕ, A * ρ ^ n ≤ ‖orbit z n‖ ∧ ‖orbit z n‖ ≤ B * ρ ^ n) ∧
    (h * ω < 2 → 0 < κ ∧ κ < 1 ∧ ∀ (z : ℝ × ℝ) (n : ℕ),
      κ * E z ≤ E (orbit z n) ∧ E (orbit z n) ≤ κ⁻¹ * E z)

end WantedExt.Physics
