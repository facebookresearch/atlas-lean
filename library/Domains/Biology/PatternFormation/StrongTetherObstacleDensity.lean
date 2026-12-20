/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Probability.Distributions.Gaussian.Real

/-! # Quasi-static obstacle density under strong tethers: the model -/

@[expose] public section

namespace WantedExt.Biology.StrongTetherObstacleDensityWanted

open MeasureTheory Filter
open scoped BigOperators Convolution Topology ContDiff
open Laplacian

/-- The Euclidean space of obstacle positions and anchor labels. -/
abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The normalized isotropic Gaussian, used only for positive noise. -/
noncomputable def maxwellian (n : ℕ) (δ : ℝ) (z : Space n) : ℝ :=
  ∏ i, ProbabilityTheory.gaussianPDFReal 0 δ.toNNReal (z i)

/-- The SPP density smoothed by the interaction kernel. -/
noncomputable def smoothedDensity {n : ℕ} (φ : Space n → ℝ)
    (ρg : Space n → ℝ → ℝ) (x : Space n) (t : ℝ) : ℝ :=
  (φ ⋆ fun z => ρg z t) x

/-- The velocity `-(1/η) ∇ₓ r(x, t)` induced by the field `r`. -/
noncomputable def obstacleVelocity {n : ℕ} (η : ℝ)
    (r : Space n → ℝ → ℝ) (x : Space n) (t : ℝ) : Space n :=
  (-η⁻¹) • gradient (fun z => r z t) x

/-- The operator `u ↦ ∇ₓ · ((x - y) u + δ ∇ₓ u)` (divergence as derivative trace). -/
noncomputable def tetherOperator {n : ℕ} (δ : ℝ)
    (u : Space n → Space n → ℝ → ℝ) (x y : Space n) (t : ℝ) : ℝ :=
  (fderiv ℝ (fun z => u z y t • (z - y) +
    δ • gradient (fun w => u w y t) z) x).toLinearMap.trace ℝ (Space n)

/-- Time differentiation and transport by the SPP-induced drift. -/
noncomputable def transportOperator {n : ℕ} (η : ℝ) (r : Space n → ℝ → ℝ)
    (u : Space n → Space n → ℝ → ℝ) (x y : Space n) (t : ℝ) : ℝ :=
  deriv (fun s => u x y s) t +
    (fderiv ℝ (fun z => u z y t • obstacleVelocity η r z t) x).toLinearMap.trace
      ℝ (Space n)

/-- `((Δₓ r)² - H(r) : H(r)) / 2`, `H(r)` the Hessian of `r(·, t)`, `A : B = ∑ᵢⱼ Aᵢⱼ Bᵢⱼ`. -/
noncomputable def quadraticCorrection {n : ℕ} (r : Space n → ℝ → ℝ)
    (x : Space n) (t : ℝ) : ℝ :=
  ((Δ (fun z => r z t)) x ^ 2 -
    ∑ i, ∑ j, (bilinearIteratedFDerivTwo ℝ (fun z => r z t) x
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) ^ 2) / 2

/-- The map `x ↦ x + (γ/η) ∇ₓ r(x, t)`. -/
noncomputable def displacement {n : ℕ} (η γ : ℝ) (r : Space n → ℝ → ℝ)
    (t : ℝ) (x : Space n) : Space n :=
  x + (γ / η) • gradient (fun z => r z t) x

/-- Integration over uniformly distributed anchors, of density one. -/
noncomputable def obstacleDensity {n : ℕ}
    (f : ℝ → ℝ → Space n → Space n → ℝ → ℝ)
    (γ δ : ℝ) (x : Space n) (t : ℝ) : ℝ :=
  ∫ y, f γ δ x y t

/-- The remainder `f - (F₀ + γF₁ + γ²F₂)`. -/
noncomputable def expansionRemainder {n : ℕ}
    (f : ℝ → ℝ → Space n → Space n → ℝ → ℝ)
    (F : ℝ → Fin 3 → Space n → Space n → ℝ → ℝ)
    (γ δ : ℝ) (x y : Space n) (t : ℝ) : ℝ :=
  f γ δ x y t - (F δ 0 x y t + γ * F δ 1 x y t + γ ^ 2 * F δ 2 x y t)

/-- `1 - γ(r - M_{2δ} ⋆ r)/(δη) - γ²∂ₜΔₓr/η + γ²N(r)/η²`, `M_{2δ}` the centred Gaussian of variance
`2δ` (where `N(r) = ((Δₓ r)² - H(r) : H(r)) / 2`, with `H(r)` the Hessian of `r(·, t)` and
`A : B = ∑ᵢⱼ Aᵢⱼ Bᵢⱼ`). -/
noncomputable def noisyApproximation {n : ℕ} (η γ δ : ℝ)
    (r : Space n → ℝ → ℝ) (x : Space n) (t : ℝ) : ℝ :=
  1 - γ / (δ * η) * (r x t - (maxwellian n (2 * δ) ⋆ fun z => r z t) x) -
    γ ^ 2 / η * deriv (fun s => (Δ (fun z => r z s)) x) t +
    γ ^ 2 / η ^ 2 * quadraticCorrection r x t

/-- `1 + γΔₓr/η - γ²∂ₜΔₓr/η + γ²N(r)/η²` (where `N(r) = ((Δₓ r)² - H(r) : H(r)) / 2`, with `H(r)`
the Hessian of `r(·, t)` and `A : B = ∑ᵢⱼ Aᵢⱼ Bᵢⱼ`). -/
noncomputable def noiselessApproximation {n : ℕ} (η γ : ℝ)
    (r : Space n → ℝ → ℝ) (x : Space n) (t : ℝ) : ℝ :=
  1 + γ / η * (Δ (fun z => r z t)) x -
    γ ^ 2 / η * deriv (fun s => (Δ (fun z => r z s)) x) t +
    γ ^ 2 / η ^ 2 * quadraticCorrection r x t

end WantedExt.Biology.StrongTetherObstacleDensityWanted
