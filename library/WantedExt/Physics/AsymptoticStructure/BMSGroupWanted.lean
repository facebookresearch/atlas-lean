/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Geometry.Hyperbolic.LorentzMap
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import WantedExt.Physics.AsymptoticStructure.Common

/-! # The Bondi–Metzner–Sachs group

Future null infinity is `ℐ⁺ ≅ ℝ × S²`, with `S² = {n ∈ ℝ³ | n₀² + n₁² + n₂² = 1}`; a point of
`ℐ⁺` is a pair `(u, n)`.
-/

open Set Matrix
open scoped ContDiff

namespace WantedExt.Physics.AsymptoticStructure

@[expose] public section

/-- The unit sphere `S² = {n ∈ ℝ³ | n₀² + n₁² + n₂² = 1}`. -/
def asUnitSphere : Set (Fin 3 → ℝ) :=
  {n | ∑ i, n i ^ 2 = 1}

/-- `Λ ∈ SO⁺(3,1)`: `Λᵀ η Λ = η` for `η = diag(-1, 1, 1, 1)`, `det Λ = 1` and `Λ₀₀ > 0`. -/
def asIsProperLorentz (Λ : Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  Λᵀ * MathlibExt.Hyperbolic.lorentzSignature 3 * Λ = MathlibExt.Hyperbolic.lorentzSignature 3 ∧
    Λ.det = 1 ∧ 0 < Λ 0 0

/-- The image `Λ (1, n)` of the null vector `(1, n)` of the direction `n ∈ S²`. -/
def asLorentzNull (Λ : Matrix (Fin 4) (Fin 4) ℝ) (n : Fin 3 → ℝ) : Fin 4 → ℝ :=
  Λ *ᵥ ![1, n 0, n 1, n 2]

/-- The Möbius transformation of the celestial sphere induced by `Λ ∈ SO⁺(3,1)`
(`asIsProperLorentz`):
`φ_Λ(n)ᵢ = (Λ (1, n))_{i+1} / (Λ (1, n))₀`. -/
noncomputable def asCelestialMap (Λ : Matrix (Fin 4) (Fin 4) ℝ) (n : Fin 3 → ℝ) :
    Fin 3 → ℝ :=
  fun i => asLorentzNull Λ n i.succ / asLorentzNull Λ n 0

/-- The conformal factor of `φ_Λ`, for `Λ ∈ SO⁺(3,1)`: `K_Λ(n) = 1 / (Λ (1, n))₀`, so that
`φ_Λ^* q = K_Λ² q`. -/
noncomputable def asCelestialFactor (Λ : Matrix (Fin 4) (Fin 4) ℝ) (n : Fin 3 → ℝ) : ℝ :=
  (asLorentzNull Λ n 0)⁻¹

/-- The BMS transformation of `ℐ⁺` with supertranslation `α` and Lorentz part `Λ`:
`(u, n) ↦ (K_Λ(n) (u + α(n)), φ_Λ(n))`. -/
noncomputable def asBMSMap (α : (Fin 3 → ℝ) → ℝ) (Λ : Matrix (Fin 4) (Fin 4) ℝ)
    (p : ℝ × (Fin 3 → ℝ)) : ℝ × (Fin 3 → ℝ) :=
  (asCelestialFactor Λ p.2 * (p.1 + α p.2), asCelestialMap Λ p.2)

/-- The Lorentz action on supertranslations:
`(Λ · α)(n) = K_Λ(φ_Λ⁻¹(n)) α(φ_Λ⁻¹(n))`, with `φ_Λ⁻¹ = φ_{Λ⁻¹}`. -/
noncomputable def asLorentzOnSuper (Λ : Matrix (Fin 4) (Fin 4) ℝ) (α : (Fin 3 → ℝ) → ℝ)
    (n : Fin 3 → ℝ) : ℝ :=
  asCelestialFactor Λ (asCelestialMap Λ⁻¹ n) * α (asCelestialMap Λ⁻¹ n)

/-- `α` is a translation on `S²`: `α(n) = a₀ + a₁ n₀ + a₂ n₁ + a₃ n₂` for some `a ∈ ℝ⁴`, that is
`α` lies in the span of the spherical harmonics of degree `ℓ ≤ 1`. -/
def asIsTranslation (α : (Fin 3 → ℝ) → ℝ) : Prop :=
  ∃ a : Fin 4 → ℝ, ∀ n ∈ asUnitSphere, α n = a 0 + ∑ i : Fin 3, a i.succ * n i

end

/-- **The Bondi–Metzner–Sachs group.** On `ℐ⁺ ≅ ℝ × S²`, for smooth supertranslations
`α ∈ C^∞(S²)` (restrictions of smooth functions on `ℝ³`) and `Λ ∈ SO⁺(3,1)` acting on
`S² ≅ ℂP¹` by the Möbius maps `φ_Λ` (`asCelestialMap`) with conformal factor `K_Λ`
(`asCelestialFactor`), the BMS maps `(u, n) ↦ (K_Λ(n) (u + α(n)), φ_Λ(n))` (`asBMSMap`) satisfy:

* `φ_Λ` maps `S²` to itself and `φ_Λ^* q = K_Λ² q`, `K_Λ > 0`;
* they form the semidirect product `C^∞(S²) ⋊ SO⁺(3,1)`: the identity is `(0, 1)`, the
  composition law is `(α, Λ) ∘ (α', Λ') = (α' + Λ'⁻¹ · α, Λ Λ')` with
  `(Λ · α)(n) = K_Λ(φ_Λ⁻¹ n) α(φ_Λ⁻¹ n)` (`asLorentzOnSuper`), the inverse of `(α, Λ)` is
  `(-(Λ · α), Λ⁻¹)`, and the map determines the pair (`Λ`, and `α` on `S²`);
* the supertranslations `(u, n) ↦ (u + α(n), n)` form an abelian normal subgroup: conjugating one
  gives a supertranslation, with quotient `SO⁺(3,1)`;
* the translations (`α` in the span of the `ℓ ≤ 1` harmonics, `asIsTranslation`) are invariant
  under the Lorentz action, so they form a four-dimensional normal subgroup, and they are the
  unique one among supertranslations: every four-dimensional space `W` of smooth supertranslations,
  injecting into functions on `S²` and invariant under all `α ↦ Λ · α` on `S²`, consists exactly
  of the translations.

The identification of these maps with the asymptotic symmetries of Bondi–Sachs metrics and the
infinitesimal Lie-algebra description (part 1 of the source theorem) are not encoded here.

Sources: H. Bondi, M. G. J. van der Burg, A. W. K. Metzner, Proc. R. Soc. Lond. A 269 (1962),
21–52, doi:10.1098/rspa.1962.0161; R. K. Sachs, "Asymptotic symmetries in gravitational theory",
Phys. Rev. 128 (1962), 2851–2864, doi:10.1103/PhysRev.128.2851; R. K. Sachs, Proc. R. Soc.
Lond. A 270 (1962), 103–126, doi:10.1098/rspa.1962.0206. -/
public theorem_wanted bms_asymptoticSymmetryGroup :
    -- `φ_Λ` is a conformal diffeomorphism of `S²` with factor `K_Λ > 0`
    (∀ Λ : Matrix (Fin 4) (Fin 4) ℝ, asIsProperLorentz Λ → ∀ n ∈ asUnitSphere,
      asCelestialMap Λ n ∈ asUnitSphere ∧ 0 < asCelestialFactor Λ n ∧
      ∀ v : Fin 3 → ℝ, ∑ i, n i * v i = 0 →
        ∑ i, (fderiv ℝ (asCelestialMap Λ) n v i) ^ 2 =
          asCelestialFactor Λ n ^ 2 * ∑ i, v i ^ 2) ∧
    -- identity, closure, composition law and inverses of the semidirect product
    (∀ u : ℝ, ∀ n ∈ asUnitSphere, asBMSMap 0 1 (u, n) = (u, n)) ∧
    (∀ (α : (Fin 3 → ℝ) → ℝ) (Λ : Matrix (Fin 4) (Fin 4) ℝ), ContDiff ℝ ∞ α →
      asIsProperLorentz Λ → ∃ α' : (Fin 3 → ℝ) → ℝ, ContDiff ℝ ∞ α' ∧
        ∀ n ∈ asUnitSphere, α' n = asLorentzOnSuper Λ α n) ∧
    (∀ (α α' : (Fin 3 → ℝ) → ℝ) (Λ Λ' : Matrix (Fin 4) (Fin 4) ℝ),
      ContDiff ℝ ∞ α → ContDiff ℝ ∞ α' → asIsProperLorentz Λ → asIsProperLorentz Λ' →
      ∀ u : ℝ, ∀ n ∈ asUnitSphere,
        asBMSMap α Λ (asBMSMap α' Λ' (u, n)) =
          asBMSMap (fun m => α' m + asLorentzOnSuper Λ'⁻¹ α m) (Λ * Λ') (u, n)) ∧
    (∀ (α : (Fin 3 → ℝ) → ℝ) (Λ : Matrix (Fin 4) (Fin 4) ℝ),
      ContDiff ℝ ∞ α → asIsProperLorentz Λ → ∀ u : ℝ, ∀ n ∈ asUnitSphere,
        asBMSMap α Λ (asBMSMap (fun m => -asLorentzOnSuper Λ α m) Λ⁻¹ (u, n)) = (u, n)) ∧
    -- the map of `ℐ⁺` determines the pair
    (∀ (α α' : (Fin 3 → ℝ) → ℝ) (Λ Λ' : Matrix (Fin 4) (Fin 4) ℝ),
      asIsProperLorentz Λ → asIsProperLorentz Λ' →
      (∀ u : ℝ, ∀ n ∈ asUnitSphere, asBMSMap α Λ (u, n) = asBMSMap α' Λ' (u, n)) →
        Λ = Λ' ∧ ∀ n ∈ asUnitSphere, α n = α' n) ∧
    -- supertranslations form a normal subgroup
    (∀ (α β : (Fin 3 → ℝ) → ℝ) (Λ : Matrix (Fin 4) (Fin 4) ℝ),
      ContDiff ℝ ∞ α → ContDiff ℝ ∞ β → asIsProperLorentz Λ →
      ∀ u : ℝ, ∀ n ∈ asUnitSphere,
        asBMSMap α Λ (asBMSMap β 1 (asBMSMap (fun m => -asLorentzOnSuper Λ α m) Λ⁻¹ (u, n))) =
          asBMSMap (asLorentzOnSuper Λ β) 1 (u, n)) ∧
    -- translations are Lorentz invariant
    (∀ (α : (Fin 3 → ℝ) → ℝ) (Λ : Matrix (Fin 4) (Fin 4) ℝ),
      asIsTranslation α → asIsProperLorentz Λ → asIsTranslation (asLorentzOnSuper Λ α)) ∧
    -- uniqueness of the four-dimensional invariant subspace
    ∀ W : Submodule ℝ ((Fin 3 → ℝ) → ℝ),
      (∀ α ∈ W, ContDiff ℝ ∞ α) →
      (∀ α ∈ W, (∀ n ∈ asUnitSphere, α n = 0) → α = 0) →
      Module.finrank ℝ W = 4 →
      (∀ α ∈ W, ∀ Λ : Matrix (Fin 4) (Fin 4) ℝ, asIsProperLorentz Λ →
        ∃ α' ∈ W, ∀ n ∈ asUnitSphere, α' n = asLorentzOnSuper Λ α n) →
      (∀ α ∈ W, asIsTranslation α) ∧
        ∀ β : (Fin 3 → ℝ) → ℝ, asIsTranslation β → ∃ α ∈ W, ∀ n ∈ asUnitSphere, α n = β n

end WantedExt.Physics.AsymptoticStructure
