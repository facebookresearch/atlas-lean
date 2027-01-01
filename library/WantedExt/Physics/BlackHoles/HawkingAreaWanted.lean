/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import WantedExt.Physics.BlackHoles.Common

/-! # Hawking's area theorem

The spacetime is a globally hyperbolic open region `U ⊆ ℝ⁴`. Spacelike Cauchy surfaces are
graphs `x₀ = f(x₁, x₂, x₃)`; the area of a subset of such a graph is its two-dimensional
Hausdorff measure (`bhHausdorffArea`) for the Riemannian distance of the induced metric, pulled
back to `ℝ³` by `y ↦ (f y, y)`.
-/

@[expose] public section

open Set Filter Topology Matrix Real
open scoped ContDiff

noncomputable section

namespace WantedExt.Physics.BlackHoles

/-- The graph embedding `y ↦ (f y, y₀, y₁, y₂)` of `ℝ³` into `ℝ⁴` for `f : ℝ³ → ℝ`. -/
def bhGraphEmbedding (f : (Fin 3 → ℝ) → ℝ) (y : Fin 3 → ℝ) : Fin 4 → ℝ :=
  ![f y, y 0, y 1, y 2]

/-- The metric induced by `g` on the graph `x₀ = f(x₁, x₂, x₃)`, in the coordinates `y ∈ ℝ³`:
`h = (DF)ᵀ g(F) DF` with `F = bhGraphEmbedding f`. -/
def bhGraphInducedMetric (g : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (f : (Fin 3 → ℝ) → ℝ)
    (y : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (bhJacobian (bhGraphEmbedding f) y)ᵀ * g (bhGraphEmbedding f y) *
    bhJacobian (bhGraphEmbedding f) y

/-- The spatial projection `(x₀, x₁, x₂, x₃) ↦ (x₁, x₂, x₃)`. -/
def bhSpatialProj (x : Fin 4 → ℝ) : Fin 3 → ℝ :=
  ![x 1, x 2, x 3]

/-- **Hawking's area theorem (Hawking 1971; Chruściel–Delay–Galloway–Howard 2001).** Let `g` be a
smooth Lorentzian metric on the open region `U ⊆ ℝ⁴` with smooth time orientation `τ`, satisfying
the null energy condition `Ric(k, k) ≥ 0` for null `k`. Let `H = ∂J⁻(Ω) ∩ U` be a future horizon,
the achronal boundary of the causal past of a set `Ω`, whose null generators are future complete:
through every `p ∈ H` passes an affinely parametrized future null geodesic defined on `[0, ∞)` and
contained in `H`. Let `Σ₁`, `Σ₂` be spacelike Cauchy surfaces of `U`, given as graphs
`x₀ = fᵢ(x₁, x₂, x₃)` with timelike normal `dx₀ - dfᵢ`, with `Σ₁ ⊆ J⁻(Σ₂)` and `H ∩ Σᵢ` compact.
Then `Area(H ∩ Σ₁) ≤ Area(H ∩ Σ₂)`, the areas being the two-dimensional Hausdorff measures for the
induced Riemannian metrics. No regularity of `H` beyond that of an achronal boundary is assumed
(Chruściel–Delay–Galloway–Howard); Hawking assumed a piecewise smooth horizon.

Sources: S. W. Hawking, Gravitational radiation from colliding black holes, Phys. Rev. Lett. 26
(1971), 1344–1346; S. W. Hawking and G. F. R. Ellis, *The Large Scale Structure of Space-Time*,
1973, §9.2; P. T. Chruściel, E. Delay, G. J. Galloway and R. Howard, Regularity of horizons and
the area theorem, Ann. Henri Poincaré 2 (2001), 109–178. -/
public theorem_wanted hawking_area_theorem
    (U : Set (Fin 4 → ℝ)) (g : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (τ : (Fin 4 → ℝ) → Fin 4 → ℝ) (hg : bhIsSmoothLorentzianOn g U)
    (hτs : ∀ i, ContDiffOn ℝ ∞ (fun x => τ x i) U)
    (hτ : ∀ x ∈ U, Matrix.toBilin' (g x) (τ x) (τ x) < 0)
    (hNEC : ∀ x ∈ U, ∀ k : Fin 4 → ℝ, Matrix.toBilin' (g x) k k = 0 →
      0 ≤ Matrix.toBilin' (Matrix.of fun i j => KaluzaKlein.ricci g x i j) k k)
    (Ω : Set (Fin 4 → ℝ))
    (hcomplete : ∀ p ∈ frontier (bhCausalPast g τ U Ω) ∩ U,
      ∃ γ v : ℝ → Fin 4 → ℝ, bhIsGeodesicOn g γ v (Ici 0) ∧ γ 0 = p ∧ v 0 ≠ 0 ∧
        Matrix.toBilin' (g p) (v 0) (v 0) = 0 ∧ Matrix.toBilin' (g p) (v 0) (τ p) < 0 ∧
        ∀ t ∈ Ici (0 : ℝ), γ t ∈ frontier (bhCausalPast g τ U Ω) ∩ U)
    (f₁ f₂ : (Fin 3 → ℝ) → ℝ) (hf₁ : ContDiff ℝ ∞ f₁) (hf₂ : ContDiff ℝ ∞ f₂)
    (hsp : ∀ f ∈ ({f₁, f₂} : Set ((Fin 3 → ℝ) → ℝ)), ∀ x ∈ U, x 0 = f (bhSpatialProj x) →
      Matrix.toBilin' (g x)⁻¹ (bhGrad (fun z => z 0 - f (bhSpatialProj z)) x)
        (bhGrad (fun z => z 0 - f (bhSpatialProj z)) x) < 0)
    (hC₁ : bhIsCauchySurfaceIn g τ U {x ∈ U | x 0 = f₁ (bhSpatialProj x)})
    (hC₂ : bhIsCauchySurfaceIn g τ U {x ∈ U | x 0 = f₂ (bhSpatialProj x)})
    (horder : {x ∈ U | x 0 = f₁ (bhSpatialProj x)} ⊆
      bhCausalPast g τ U {x ∈ U | x 0 = f₂ (bhSpatialProj x)})
    (hK₁ : IsCompact (frontier (bhCausalPast g τ U Ω) ∩ U ∩
      {x ∈ U | x 0 = f₁ (bhSpatialProj x)}))
    (hK₂ : IsCompact (frontier (bhCausalPast g τ U Ω) ∩ U ∩
      {x ∈ U | x 0 = f₂ (bhSpatialProj x)})) :
    let H := frontier (bhCausalPast g τ U Ω) ∩ U
    bhHausdorffArea (bhGraphInducedMetric g f₁) {y | bhGraphEmbedding f₁ y ∈ U}
        (bhSpatialProj '' (H ∩ {x ∈ U | x 0 = f₁ (bhSpatialProj x)})) ≤
      bhHausdorffArea (bhGraphInducedMetric g f₂) {y | bhGraphEmbedding f₂ y ∈ U}
        (bhSpatialProj '' (H ∩ {x ∈ U | x 0 = f₂ (bhSpatialProj x)}))

end WantedExt.Physics.BlackHoles
