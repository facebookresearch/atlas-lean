/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # Newton's shell theorem

A thin uniform spherical shell attracts an outside point like a point mass at its centre and
exerts no force inside, and a ball whose density depends only on the radius acts outside it like
a point mass. The shell is the uniform probability measure on a sphere of Euclidean three-space,
built from Mathlib's surface measure `Measure.toSphere` on the unit sphere.
-/

open MeasureTheory Metric

namespace WantedExt.Physics

/-- **Newton's shell theorem.** Let `G > 0`, `M ≥ 0` and `R > 0`, write `E` for Euclidean
three-space `EuclideanSpace ℝ (Fin 3)`, and let `σ_R` be the uniform probability measure on the
sphere `‖y‖ = R`: the surface measure `volume.toSphere` on the unit sphere, divided by its total
mass and carried to radius `R` by `u ↦ R • u`. The shell potential is
`Φ x = -G * M * ∫ y, 1 / ‖x - y‖ ∂σ_R`. Then:

* `σ_R` is a probability measure, it gives no mass to the complement of the sphere `‖y‖ = R`,
  and every linear isometry of `E` maps it to itself;
* for every `x`, the kernel `y ↦ 1 / ‖x - y‖` is `σ_R`-integrable, so `Φ x` is finite, also on
  the sphere itself;
* `Φ x = -G * M / ‖x‖` when `R ≤ ‖x‖`, and `Φ x = -G * M / R` when `‖x‖ ≤ R`;
* for `‖x‖ > R` the gradient of `Φ` at `x` is `(G * M / ‖x‖ ^ 3) • x`, so the field `-∇Φ` is
  `-(G * M / ‖x‖ ^ 3) • x`, that of the point-mass potential `-G * M / ‖x‖`; for `‖x‖ < R` the
  gradient, and so the field, is `0`;
* superposition over radii: for every `R₀ > 0` and every `ρ : ℝ → ℝ` such that `y ↦ ρ ‖y‖` is
  integrable on the closed ball `‖y‖ ≤ R₀` for Lebesgue measure on `E`, the potential
  `Ψ x = -G * ∫ y in closedBall 0 R₀, ρ ‖y‖ / ‖x - y‖` of the ball with radial density `ρ`
  satisfies, at every `x` with `‖x‖ > R₀`, `Ψ x = -G * m / ‖x‖` and has gradient
  `(G * m / ‖x‖ ^ 3) • x`, where `m = ∫ y in closedBall 0 R₀, ρ ‖y‖` is the mass of the ball
  (both integrals for Lebesgue measure on `E`): outside, the ball acts like a point mass `m` at
  its centre.

Lean's `1 / 0 = 0` sets the kernel to `0` at `y = x`, a point of `σ_R`-measure zero. The signs of
`G` and `M` are the physical setting of the source; the identities do not need them, so these
hypotheses are named `_hG` and `_hM`. The ball clause does not need `ρ ≥ 0` either.

Source: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Vol. I,
New Millennium Edition (Basic Books, 2010), Sec. 13-4 (the potential of a thin spherical shell
outside and inside it, and a solid ball as a set of shells),
https://www.feynmanlectures.caltech.edu/I_13.html. The source does not prove the integrability of
the kernel, the value of `Φ` at points of the shell itself (`‖x‖ = R`), the properties of `σ_R`
in the first item, or the ball clause beyond superposing the shells of a physical ball (for a
merely integrable or signed density). -/
public theorem_wanted newton_shell_theorem {G M R : ℝ} (_hG : 0 < G) (_hM : 0 ≤ M)
    (hR : 0 < R) :
    let σ : Measure (EuclideanSpace ℝ (Fin 3)) :=
      ((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere Set.univ)⁻¹ •
        (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.map
          (fun u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => R • (u : EuclideanSpace ℝ (Fin 3)))
    let Φ : EuclideanSpace ℝ (Fin 3) → ℝ := fun x => -G * M * ∫ y, 1 / ‖x - y‖ ∂σ
    IsProbabilityMeasure σ ∧ σ (sphere 0 R)ᶜ = 0 ∧
    (∀ A : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3), σ.map A = σ) ∧
    (∀ x : EuclideanSpace ℝ (Fin 3), Integrable (fun y => 1 / ‖x - y‖) σ) ∧
    (∀ x : EuclideanSpace ℝ (Fin 3), R ≤ ‖x‖ → Φ x = -G * M / ‖x‖) ∧
    (∀ x : EuclideanSpace ℝ (Fin 3), ‖x‖ ≤ R → Φ x = -G * M / R) ∧
    (∀ x : EuclideanSpace ℝ (Fin 3), R < ‖x‖ → HasGradientAt Φ ((G * M / ‖x‖ ^ 3) • x) x) ∧
    (∀ x : EuclideanSpace ℝ (Fin 3), ‖x‖ < R → HasGradientAt Φ 0 x) ∧
    ∀ (R₀ : ℝ) (ρ : ℝ → ℝ), 0 < R₀ →
      IntegrableOn (fun y : EuclideanSpace ℝ (Fin 3) => ρ ‖y‖) (closedBall 0 R₀) →
      let m : ℝ := ∫ y in closedBall (0 : EuclideanSpace ℝ (Fin 3)) R₀, ρ ‖y‖
      let Ψ : EuclideanSpace ℝ (Fin 3) → ℝ := fun x =>
        -G * ∫ y in closedBall (0 : EuclideanSpace ℝ (Fin 3)) R₀, ρ ‖y‖ / ‖x - y‖
      ∀ x : EuclideanSpace ℝ (Fin 3), R₀ < ‖x‖ →
        Ψ x = -G * m / ‖x‖ ∧ HasGradientAt Ψ ((G * m / ‖x‖ ^ 3) • x) x

end WantedExt.Physics
