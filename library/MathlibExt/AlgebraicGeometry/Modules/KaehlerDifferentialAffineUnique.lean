/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Modules.KaehlerDifferentialRestrict

/-!
# The sheaf of relative differentials on affine opens

For a scheme `X` over a ring `R` and an affine open `U ⊆ X`, there is a unique isomorphism of
`𝒪_X(U)`-modules `Γ(U, Ω_{X/R}) ≅ Ω_{𝒪_X(U)/R}` sending `d_{X/R} s` to `d s`
(`AlgebraicGeometry.Scheme.Hom.existsUnique_kaehlerAffineOpenEquiv`), from main's
`AlgebraicGeometry.Scheme.Hom.kaehlerAffineOpenEquiv`.
-/

@[expose] public section

open CategoryTheory Opposite

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {R : Type u} [CommRing R] {X : Scheme.{u}}

/-- **The sheaf of relative differentials on affine opens.** Let `X` be a scheme over a ring `R`,
with structure morphism `f : X ⟶ Spec R`, and `U ⊆ X` an affine open. There is a unique
isomorphism of `𝒪_X(U)`-modules `Γ(U, Ω_{X/R}) ≅ Ω_{𝒪_X(U)/R}` sending `d_{X/R}(s)` to `d s` for
every `s ∈ 𝒪_X(U)`, where `R` acts on `𝒪_X(U)` through `R → Γ(X, 𝒪_X)` and restriction
(`Scheme.Hom.constToPresheaf`).

Source: the Stacks project, Lemma 29.33.5 (Tag 01UT). -/
theorem existsUnique_kaehlerAffineOpenEquiv {U : X.Opens} (hU : IsAffineOpen U)
    (f : X ⟶ Spec (CommRingCat.of R)) :
    ∃! e : f.kaehler.presheaf.obj (op U) ≃ₗ[Γ(X, U)]
        CommRingCat.KaehlerDifferential (f.constToPresheaf.app (op U)),
      ∀ s : Γ(X, U), e (f.kaehlerDerivation.d s) = CommRingCat.KaehlerDifferential.d s := by
  refine ⟨kaehlerAffineOpenEquiv hU f, kaehlerAffineOpenEquiv_d hU f, fun e he => ?_⟩
  have h : ModuleCat.ofHom (e.symm : CommRingCat.KaehlerDifferential (f.constToPresheaf.app (op U))
        →ₗ[Γ(X, U)] f.kaehler.presheaf.obj (op U)) =
      ModuleCat.ofHom ((kaehlerAffineOpenEquiv hU f).symm : _ →ₗ[Γ(X, U)] _) := by
    refine CommRingCat.KaehlerDifferential.ext fun b => ?_
    change e.symm _ = (kaehlerAffineOpenEquiv hU f).symm _
    exact (e.symm_apply_eq.mpr (he b).symm).trans
      ((kaehlerAffineOpenEquiv hU f).symm_apply_eq.mpr (kaehlerAffineOpenEquiv_d hU f b).symm).symm
  have h' := congrArg ModuleCat.Hom.hom h
  simp only [ModuleCat.hom_ofHom] at h'
  exact LinearEquiv.symm_bijective.injective (LinearEquiv.toLinearMap_injective h')

end AlgebraicGeometry.Scheme.Hom
