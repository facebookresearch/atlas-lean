/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-! The identity scalar-extension comparison via its adjunction. -/

public section
noncomputable section

open CategoryTheory

namespace ModuleCat

universe u

/-- If the extension–restriction adjunction sends a morphism to the
identity on elements, that morphism is the identity extension comparison. -/
theorem hom_eq_identityExtension_of_homEquiv_apply {R : Type u} [CommRing R]
    (M : ModuleCat.{u} R) (γ : R →+* R) (hγ : γ = RingHom.id R)
    (l : (extendScalars γ).obj M ⟶ M)
    (hl : ∀ m : M, ((extendRestrictScalarsAdj γ).homEquiv M M l) m = m) :
    l = eqToHom (congrArg (fun k : R →+* R => (extendScalars k).obj M) hγ) ≫
      (extendScalarsId R).hom.app M := by
  subst γ
  simp only [eqToHom_refl, Category.id_comp]
  let i : (extendScalars (RingHom.id R)).obj M ⟶ M := (extendScalarsId R).hom.app M
  have hIdentity (m : M) : ((extendRestrictScalarsAdj (RingHom.id R)).homEquiv M M i) m = m :=
    (extendRestrictScalarsAdj_homEquiv_apply (f := RingHom.id R) (M := M) (N := M) i m).trans
      (extendScalarsId_hom_app_one_tmul (R := R) M m)
  change l = i
  apply ((extendRestrictScalarsAdj (RingHom.id R)).homEquiv M M).injective
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro m
  exact (hl m).trans (hIdentity m).symm

end ModuleCat
