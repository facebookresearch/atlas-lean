/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.AlgebraicGeometry.Morphisms.ClosedImmersionAffineRestriction.BaseChange

/-! Composition of the closed-immersion affine coefficient comparisons. -/

public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct ChangeOfRings

namespace AlgebraicGeometry

universe u

section ClosedCoefficient

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [IsClosedImmersion f]
variable (U V : Y.Opens) (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hVU : V ≤ U)

/-- For affine opens `Z ≤ V ≤ U`, the comparisons from `U` to `V` and from `V` to `Z` compose to
the comparison from `U` to `Z`, through `extendScalarsComp` and the composition law of the
restriction maps. -/
theorem closedImmersionAffineRestrictionIso_hom_trans
    (Z : Y.Opens) (hZ : IsAffineOpen Z) (hZV : Z ≤ V) :
    let M := (ModuleCat.restrictScalars (f.app U).hom).obj
      (ModuleCat.of Γ(X, f ⁻¹ᵁ U) Γ(X, f ⁻¹ᵁ U))
    let γ := (Y.presheaf.map (homOfLE hVU).op).hom
    let ε := (Y.presheaf.map (homOfLE hZV).op).hom
    let ρ := (Y.presheaf.map (homOfLE (hZV.trans hVU)).op).hom
    let hcomp : ε.comp γ = ρ :=
      (congrArg CommRingCat.Hom.hom
        (Y.presheaf.map_comp (homOfLE hVU).op (homOfLE hZV).op)).symm
    (ModuleCat.extendScalarsComp γ ε).hom.app M ≫
      (ModuleCat.extendScalars ε).map (closedImmersionAffineRestrictionIso f U V hU hV hVU).hom ≫
        (closedImmersionAffineRestrictionIso f V Z hV hZ hZV).hom =
      eqToHom (congrArg (fun k : Γ(Y, U) →+* Γ(Y, Z) => (ModuleCat.extendScalars k).obj M) hcomp) ≫
        (closedImmersionAffineRestrictionIso f U Z hU hZ (hZV.trans hVU)).hom := by
  let R := Γ(Y, U)
  let S := Γ(Y, V)
  let T := Γ(Y, Z)
  let A := Γ(X, f ⁻¹ᵁ U)
  let B := Γ(X, f ⁻¹ᵁ V)
  let C := Γ(X, f ⁻¹ᵁ Z)
  let φ := (f.app U).hom
  let ψ := (f.app V).hom
  let χ := (f.app Z).hom
  let γ := (Y.presheaf.map (homOfLE hVU).op).hom
  let ε := (Y.presheaf.map (homOfLE hZV).op).hom
  let ρ := (Y.presheaf.map (homOfLE (hZV.trans hVU)).op).hom
  let M := (ModuleCat.restrictScalars φ).obj (ModuleCat.of A A)
  let δ := (X.presheaf.map (homOfLE
    (show f ⁻¹ᵁ V ≤ f ⁻¹ᵁ U from fun _ hx => hVU hx)).op).hom
  let ζ := (X.presheaf.map (homOfLE
    (show f ⁻¹ᵁ Z ≤ f ⁻¹ᵁ V from fun _ hx => hZV hx)).op).hom
  have hδ : δ.comp φ = ψ.comp γ :=
    (congrArg CommRingCat.Hom.hom (f.naturality (homOfLE hVU).op)).symm
  have hζ : ζ.comp ψ = χ.comp ε :=
    (congrArg CommRingCat.Hom.hom (f.naturality (homOfLE hZV).op)).symm
  have hk₁ : (RingHom.ker φ).map γ = RingHom.ker ψ :=
    closedImmersionAffineRestriction_kernel f U V hU hV hVU
  have hk₂ : (RingHom.ker ψ).map ε = RingHom.ker χ :=
    closedImmersionAffineRestriction_kernel f V Z hV hZ hZV
  have hk₃ : (RingHom.ker φ).map ρ = RingHom.ker χ :=
    closedImmersionAffineRestriction_kernel f U Z hU hZ (hZV.trans hVU)
  have hcomp : ε.comp γ = ρ :=
    (congrArg CommRingCat.Hom.hom
      (Y.presheaf.map_comp (homOfLE hVU).op (homOfLE hZV).op)).symm
  have transport (γ₀ γ₁ : R →+* T)
      (hk₀ : (RingHom.ker φ).map γ₀ = RingHom.ker χ)
      (hk₁' : (RingHom.ker φ).map γ₁ = RingHom.ker χ) (h : γ₀ = γ₁) :
      (ModuleCat.surjectiveScalarBaseChangeIso R T A C φ χ γ₀
        (f.app_surjective U hU) (f.app_surjective Z hZ) hk₀).hom =
      eqToHom (congrArg (fun k => (ModuleCat.extendScalars k).obj M) h) ≫
        (ModuleCat.surjectiveScalarBaseChangeIso R T A C φ χ γ₁
          (f.app_surjective U hU) (f.app_surjective Z hZ) hk₁').hom := by
    subst γ₁
    simp only [eqToHom_refl, Category.id_comp]
  have h := ModuleCat.surjectiveScalarBaseChangeIso_hom_trans
    R S T A B C φ ψ χ γ ε δ ζ
    (f.app_surjective U hU) (f.app_surjective V hV) (f.app_surjective Z hZ)
    hk₁ hk₂ hδ hζ
  exact h.trans (transport (ε.comp γ) ρ (by rw [← Ideal.map_map, hk₁, hk₂]) hk₃ hcomp)

end ClosedCoefficient
end AlgebraicGeometry
