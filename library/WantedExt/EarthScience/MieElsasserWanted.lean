/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Physlib.SpaceAndTime.Space.Derivatives.Curl

/-! # The Mie–Elsasser representation of a solenoidal field -/

open MeasureTheory
open scoped ContDiff InnerProductSpace

namespace WantedExt.EarthScience

/-- **Mie–Elsasser poloidal–toroidal decomposition.** Let `0 ≤ r₁ < r₂`, allowing `r₂ = ∞`.
Take the open shell `r₁ < ‖x‖ < r₂` in three dimensions, including the origin as well if
`r₁ = 0`. Suppose `B` is smooth and divergence-free there. Only when `r₁ > 0`, require zero
outward flux through every concentric sphere of radius `r₁ < r < r₂`. Surface integration
uses `x = r ω` and `dS = r² dω` with the unit sphere's area measure.

Write `E = x · ∇`. The angular operator `L² = -r² Δ_H` is written `E² + E - ‖x‖² Δ`, with
`Δ_H` the surface Laplacian on the radius-`r` sphere. Its eigenvalue on degree-`ℓ` spherical
harmonics is `ℓ(ℓ + 1)`; these are represented off the origin by evaluating a homogeneous
harmonic of degree `ℓ` on the unit direction.

There are smooth real scalars `P, T` with `B = curl curl (P(x) x) + curl (T(x) x)`, where `x`
denotes the position vector. Both scalars have zero integral on each such sphere. On each sphere
this normalization and the equations `L² P = x · B`, `L² T = x · curl B` determine their values.
The normalized pair is unique on the whole domain, including the centre when present. Among
smooth pairs, all representations are obtained by adding arbitrary functions of the radius to
`P` and `T` independently. In every representation the poloidal term has the radial component
of `B` and the toroidal term is tangent wherever the radial direction is defined.

Sources:
- [G. Backus, R. Parker and C. Constable, *Foundations of Geomagnetism*, 1st ed.,
  Cambridge University Press (1996) (Ch. 5, §5.2, pp. 173–182, especially §§5.2.1–5.2.2,
  pp. 173–179)][backus1996foundations] (not read; unverified).
- [G. Mie, *Beiträge zur Optik trüber Medien, speziell kolloidaler Metallösungen*, Annalen der
  Physik 330(3) (1908) (pp. 377–445)][mie1908optik] (not read; unverified), credited for the
  representation via [Backus, Parker and Constable (Ch. 5, §§5.2.1–5.2.2,
  pp. 173–179)][backus1996foundations] (not read; unverified).
- [W. M. Elsasser, *Induction effects in terrestrial magnetism. Part I. Theory*, Physical Review
  69(3–4) (1946) (pp. 106–116)][elsasser1946induction] (not read; unverified), credited for the
  representation via [Backus, Parker and Constable (Ch. 5, §§5.2.1–5.2.2,
  pp. 173–179)][backus1996foundations] (not read; unverified).
- [G. Backus, *Poloidal and toroidal fields in geomagnetic field modeling*, Reviews of Geophysics
  24(1) (1986) (pp. 75–109)][backus1986poloidal] (not read; unverified), credited for the
  representation via [Backus, Parker and Constable (Ch. 5, §§5.2.1–5.2.2,
  pp. 173–179)][backus1996foundations] (not read; unverified). -/
public theorem_wanted mie_elsasser_poloidal_toroidal_decomposition
    (r₁ : ℝ) (r₂ : WithTop ℝ) (hr₁ : 0 ≤ r₁) (hr : (r₁ : WithTop ℝ) < r₂)
    (B : Space 3 → EuclideanSpace ℝ (Fin 3)) :
    let radii := {r : ℝ | r₁ < r ∧ (r : WithTop ℝ) < r₂}
    let V := {x : Space 3 | (r₁ = 0 ∨ r₁ < ‖x‖) ∧ (‖x‖ : WithTop ℝ) < r₂}
    let pos : Space 3 → EuclideanSpace ℝ (Fin 3) := Space.basis.repr
    let radial := fun (F : Space 3 → EuclideanSpace ℝ (Fin 3)) (x : Space 3) =>
      ⟪NormedSpace.normalize (pos x), F x⟫_ℝ
    let surface := fun (r : ℝ) (u : Space 3 → ℝ) =>
      r ^ 2 * ∫ n : Metric.sphere (0 : Space 3) 1, u (r • n.val) ∂volume.toSphere
    let normalized := fun (u : Space 3 → ℝ) => ∀ r ∈ radii, surface r u = 0
    let euler := fun (u : Space 3 → ℝ) (x : Space 3) => fderiv ℝ u x x
    let angular := fun (u : Space 3 → ℝ) (x : Space 3) =>
      euler (euler u) x + euler u x - ‖x‖ ^ 2 * Space.laplacian u x
    let recovers := fun (u g : Space 3 → ℝ) =>
      Set.EqOn (angular u) g V ∧ ∀ r ∈ radii, ∀ v : Space 3 → ℝ,
        ContDiffOn ℝ ∞ v V → surface r v = 0 → Set.EqOn (angular v) g (Metric.sphere 0 r) →
          Set.EqOn v u (Metric.sphere 0 r)
    let toroidal := fun (u : Space 3 → ℝ) => Space.curl (fun x => u x • pos x)
    let poloidal := fun (u : Space 3 → ℝ) => Space.curl (toroidal u)
    let represents := fun (P T : Space 3 → ℝ) => Set.EqOn B (poloidal P + toroidal T) V
    ContDiffOn ℝ ∞ B V → (∀ x ∈ V, Space.div B x = 0) →
    (0 < r₁ → ∀ r ∈ radii, surface r (radial B) = 0) →
    (∀ (ℓ : ℕ) (H : Space 3 → ℝ), ContDiff ℝ ∞ H → Space.laplacian H = 0 →
      (∀ (a : ℝ), 0 < a → ∀ x, H (a • x) = a ^ ℓ * H x) →
      let Y := H ∘ NormedSpace.normalize
      ∀ x ≠ 0, angular Y x = (ℓ : ℝ) * (ℓ + 1) * Y x) ∧
    ∃ P T : Space 3 → ℝ, ContDiffOn ℝ ∞ P V ∧ ContDiffOn ℝ ∞ T V ∧ represents P T ∧
      normalized P ∧ normalized T ∧
      recovers P (fun x => ⟪pos x, B x⟫_ℝ) ∧ recovers T (fun x => ⟪pos x, Space.curl B x⟫_ℝ) ∧
      ∀ P' T' : Space 3 → ℝ, ContDiffOn ℝ ∞ P' V → ContDiffOn ℝ ∞ T' V →
        (represents P' T' ↔ ∃ p t : ℝ → ℝ, ∀ x ∈ V,
          P' x = P x + p ‖x‖ ∧ T' x = T x + t ‖x‖) ∧
        (represents P' T' →
          (normalized P' → normalized T' → Set.EqOn P' P V ∧ Set.EqOn T' T V) ∧
          ∀ x ∈ V, x ≠ 0 → radial (poloidal P') x = radial B x ∧ radial (toroidal T') x = 0)

end WantedExt.EarthScience
