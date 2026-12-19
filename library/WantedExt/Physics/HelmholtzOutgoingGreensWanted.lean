/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.InnerProductSpace.EuclideanDist
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.Algebra.Support

/-! # Outgoing Helmholtz Green's function and the Sommerfeld radiation condition -/

open Set Filter Topology MeasureTheory
open scoped ContDiff
open Laplacian

namespace WantedExt.Physics

/-- For wavenumber `k > 0` and source point `y ∈ ℝ³`, the outgoing free-space Green's
function `G x = exp (I * k * ‖x - y‖) / (4 * π * ‖x - y‖)` is the unique fundamental
solution of `(Δ + k ^ 2) G = -δ_y` satisfying the Sommerfeld outgoing radiation condition.

1. `G` is locally integrable, smooth on `ℝ³ \ {y}`, solves `(Δ + k ^ 2) G = 0` away from
   `y`, and satisfies `(Δ + k ^ 2) G = -δ_y` in the sense of distributions: for every
   (complex-valued) test function `φ ∈ C_c^∞(ℝ³)`,
   `∫ x, G x * (Δ φ x + k ^ 2 * φ x) = -φ y`.
2. With `r = ‖x - y‖`, `∂_r G - I * k * G = -exp (I * k * r) / (4 * π * r ^ 2)`, hence
   the three-dimensional Sommerfeld radiation condition
   `‖x‖ * (∂G/∂‖x‖ - I * k * G) → 0` as `‖x‖ → ∞`, uniformly over directions.
3. `G` is the unique such fundamental solution: any `H` smooth away from `y` satisfying
   the same distributional identity and radiation condition agrees with `G` on `ℝ³ \ {y}`.

Sources: A. Sommerfeld, *Partial Differential Equations in Physics* (Academic Press, 1949),
Section 28, pp. 188-195; D. Colton and R. Kress, *Inverse Acoustic and Electromagnetic
Scattering Theory*, 4th ed. (Springer, 2019), Chapter 2, Sections 2.1-2.2; A. D. Pierce,
*Acoustics: An Introduction to Its Physical Principles and Applications*, 3rd ed. (Springer,
2019), Chapter 4. -/
public theorem_wanted helmholtz_outgoing_greens_sommerfeld {k : ℝ} (hk : 0 < k)
    (y : EuclideanSpace ℝ (Fin 3)) :
    let G : EuclideanSpace ℝ (Fin 3) → ℂ := fun x =>
      Complex.exp (Complex.I * k * ‖x - y‖) / (4 * Real.pi * ‖x - y‖)
    LocallyIntegrable G volume ∧
    ContDiffOn ℝ ∞ G {y}ᶜ ∧
    (∀ x, x ≠ y → Δ G x + (k : ℂ) ^ 2 * G x = 0) ∧
    (∀ φ : EuclideanSpace ℝ (Fin 3) → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ x, G x * (Δ φ x + (k : ℂ) ^ 2 * φ x) ∂volume = -φ y) ∧
    (∀ x, x ≠ y → fderiv ℝ G x ((‖x - y‖⁻¹ : ℝ) • (x - y)) - Complex.I * k * G x =
      -Complex.exp (Complex.I * k * ‖x - y‖) / (4 * Real.pi * ‖x - y‖ ^ 2)) ∧
    Tendsto (fun x : EuclideanSpace ℝ (Fin 3) =>
      (‖x‖ : ℂ) * (fderiv ℝ G x ((‖x‖⁻¹ : ℝ) • x) - Complex.I * k * G x))
      (comap (fun x : EuclideanSpace ℝ (Fin 3) => ‖x‖) atTop) (𝓝 0) ∧
    ∀ H : EuclideanSpace ℝ (Fin 3) → ℂ, ContDiffOn ℝ ∞ H {y}ᶜ →
      (∀ φ : EuclideanSpace ℝ (Fin 3) → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        ∫ x, H x * (Δ φ x + (k : ℂ) ^ 2 * φ x) ∂volume = -φ y) →
      Tendsto (fun x : EuclideanSpace ℝ (Fin 3) =>
        (‖x‖ : ℂ) * (fderiv ℝ H x ((‖x‖⁻¹ : ℝ) • x) - Complex.I * k * H x))
        (comap (fun x : EuclideanSpace ℝ (Fin 3) => ‖x‖) atTop) (𝓝 0) →
      Set.EqOn H G {y}ᶜ

end WantedExt.Physics
