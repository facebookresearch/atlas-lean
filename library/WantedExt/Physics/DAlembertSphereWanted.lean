/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Physlib.SpaceAndTime.Space.Derivatives.Curl
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # D'Alembert's paradox for a sphere -/

open Set Filter Topology MeasureTheory
open scoped ContDiff InnerProductSpace

namespace WantedExt.Physics

/-- For `R, U, ρ > 0` and arbitrary `P_inf`, the potential flow past a sphere of radius `R`
has zero total pressure force. The Cartesian potential
`φ x = U * (1 + R ^ 3 / (2 * ‖x‖ ^ 3)) * x 2` is
`U * (r + R ^ 3 / (2 * r ^ 2)) * cos θ` in spherical coordinates with polar axis `e_z`.
The same gradient velocity and Bernoulli pressure are used in the exterior and on the sphere.

1. The fields are smooth on an open neighbourhood of the closed exterior, the velocity has zero
   divergence and curl there, and `ρ * (v · ∇) v = -∇p` holds in the exterior without body force.
2. The radial and polar velocity components have the stated potential-flow formulas, the boundary
   normal velocity is zero, and the velocity and pressure tend to `U e_z` and `P_inf` as `‖x‖ → ∞`.
3. The surface speed is `3 * U * |sin θ| / 2`, the surface pressure is
   `P_inf + ρ * U ^ 2 / 2 * (1 - 9 / 4 * sin θ ^ 2)`, and it is invariant under `θ ↦ π - θ`.
4. The complete vector pressure force vanishes. Its spherical parametrization uses outward normal
   `n = x / R`, inclination `θ ∈ [0, π]`, azimuth `α ∈ [0, 2π]`, and area element
   `R ^ 2 * sin θ dα dθ`.

Source: D. Tong, *Fluid Mechanics*, University of Cambridge lecture notes, §§2.3.2–2.3.3,
Eqs. (2.27)–(2.31), pp. 34–39; Cambridge University Press, Lectures on Theoretical Physics,
Volume 4. -/
public theorem_wanted dAlembert_sphere {R U ρ P_inf : ℝ}
    (hR : 0 < R) (hU : 0 < U) (hρ : 0 < ρ) :
    let D : Set (Space 3) := {x | R < ‖x‖}
    let φ : Space 3 → ℝ := fun x => U * (1 + R ^ 3 / (2 * ‖x‖ ^ 3)) * x 2
    let v : Space 3 → EuclideanSpace ℝ (Fin 3) := Space.grad φ
    let p : Space 3 → ℝ := fun x => P_inf + ρ * U ^ 2 / 2 - ρ * ‖v x‖ ^ 2 / 2
    let e_z : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
    let e_r : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) := fun θ α =>
      WithLp.toLp 2 ![Real.sin θ * Real.cos α, Real.sin θ * Real.sin α, Real.cos θ]
    let e_θ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) := fun θ α =>
      WithLp.toLp 2 ![Real.cos θ * Real.cos α, Real.cos θ * Real.sin α, -Real.sin θ]
    let σ : ℝ → ℝ → ℝ → Space 3 := fun r θ α => Space.basis.repr.symm (r • e_r θ α)
    (∃ N : Set (Space 3), IsOpen N ∧ closure D ⊆ N ∧
      ContDiffOn ℝ ∞ v N ∧ ContDiffOn ℝ ∞ p N ∧
      ∀ x ∈ N, Space.div v x = 0 ∧ Space.curl v x = 0) ∧
    (∀ x ∈ D, ρ • (fderiv ℝ v x (Space.basis.repr.symm (v x))) = -Space.grad p x) ∧
    (∀ (r θ α : ℝ), R ≤ r → θ ∈ Icc 0 Real.pi →
      φ (σ r θ α) = U * (r + R ^ 3 / (2 * r ^ 2)) * Real.cos θ ∧
      ⟪v (σ r θ α), e_r θ α⟫_ℝ = U * (1 - R ^ 3 / r ^ 3) * Real.cos θ ∧
      ⟪v (σ r θ α), e_θ θ α⟫_ℝ = -U * (1 + R ^ 3 / (2 * r ^ 3)) * Real.sin θ) ∧
    (∀ x : Space 3, ‖x‖ = R → ⟪v x, R⁻¹ • Space.basis.repr x⟫_ℝ = 0) ∧
    Tendsto v (comap (fun x : Space 3 => ‖x‖) atTop) (𝓝 (U • e_z)) ∧
    Tendsto p (comap (fun x : Space 3 => ‖x‖) atTop) (𝓝 P_inf) ∧
    (∀ (θ α : ℝ), θ ∈ Icc 0 Real.pi →
      ‖v (σ R θ α)‖ = 3 * U * |Real.sin θ| / 2 ∧
      p (σ R θ α) = P_inf + ρ * U ^ 2 / 2 * (1 - (9 : ℝ) / 4 * Real.sin θ ^ 2) ∧
      p (σ R θ α) = p (σ R (Real.pi - θ) α)) ∧
    -(∫ θ in (0 : ℝ)..Real.pi, ∫ α in (0 : ℝ)..(2 * Real.pi),
      (p (σ R θ α) * R ^ 2 * Real.sin θ) •
        (R⁻¹ • Space.basis.repr (σ R θ α))) = 0

end WantedExt.Physics
