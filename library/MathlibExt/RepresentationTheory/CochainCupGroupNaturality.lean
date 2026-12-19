/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RepresentationTheory.CochainCupCoefficientNaturality

/-!
# Group-restriction naturality of contracted cochain cup pairings

Restriction along a group homomorphism uses the cochain pullback and
the public tensor comparison of restricted representations. A compatible square
of coefficient multiplications gives naturality of the contracted pairing in
every pair of cochain degrees.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u

namespace groupCohomology

open CategoryTheory MonoidalCategory

variable (k : Type u) [CommRing k] {G H : Type u} [Group G] [Group H]

/-- Group pullback and coefficient maps preserve a contracted cup pairing when the
 coefficient multiplications commute through the restriction tensor comparison. -/
theorem contractedCochainPairing_naturality_of_hom
    {A B C : Rep k G} {A' B' C' : Rep k H} (φ : H →* G)
    (μ : A ⊗ B ⟶ C) (ν : A' ⊗ B' ⟶ C')
    (fa : Rep.res φ A ⟶ A') (fb : Rep.res φ B ⟶ B') (fc : Rep.res φ C ⟶ C')
    (hm : (Rep.resFunctor φ).map μ ≫ fc =
      ((Rep.resTensorIso φ A B).inv ≫ (fa ⊗ₘ fb)) ≫ ν) (p q : ℕ) :
    ((inhomogeneousCupPairing G k A B).whisker (𝟙 _) (𝟙 _)
        (cochainsMap (MonoidHom.id G) μ)).pair p q ≫ (cochainsMap φ fc).f (p + q) =
      ((cochainsMap φ fa).f p ⊗ₘ (cochainsMap φ fb).f q) ≫
        ((inhomogeneousCupPairing H k A' B').whisker (𝟙 _) (𝟙 _)
          (cochainsMap (MonoidHom.id H) ν)).pair p q := by
  let θ := (Rep.resTensorIso φ A B).inv ≫ (fa ⊗ₘ fb)
  have hpre : cochainsMap (MonoidHom.id G) μ ≫ cochainsMap φ fc =
      cochainsMap φ ((Rep.resFunctor φ).map μ ≫ fc) := by
    simpa only [MonoidHom.id_comp] using
      (cochainsMap_comp (MonoidHom.id G) φ μ fc).symm
  have hpost : cochainsMap φ (θ ≫ ν) =
      cochainsMap φ θ ≫ cochainsMap (MonoidHom.id H) ν := by
    simpa only [MonoidHom.comp_id, Rep.resMap_id] using
      cochainsMap_comp φ (MonoidHom.id H) θ ν
  simp only [HomologicalComplex.CochainGradedPairing.whisker_pair,
    HomologicalComplex.id_f, MonoidalCategory.id_tensorHom_id, Category.id_comp]
  calc
    ((inhomogeneousCupPairing G k A B).pair p q ≫
        (cochainsMap (MonoidHom.id G) μ).f (p + q)) ≫ (cochainsMap φ fc).f (p + q) =
      (inhomogeneousCupPairing G k A B).pair p q ≫
        (cochainsMap φ ((Rep.resFunctor φ).map μ ≫ fc)).f (p + q) := by
          rw [Category.assoc, ← HomologicalComplex.comp_f, hpre]
    _ = (inhomogeneousCupPairing G k A B).pair p q ≫
        (cochainsMap φ (θ ≫ ν)).f (p + q) := by rw [hm]
    _ = ((inhomogeneousCupPairing G k A B).pair p q ≫
        (cochainsMap φ θ).f (p + q)) ≫
        (cochainsMap (MonoidHom.id H) ν).f (p + q) := by
      rw [hpost, HomologicalComplex.comp_f, Category.assoc]
    _ = (((cochainsMap φ fa).f p ⊗ₘ (cochainsMap φ fb).f q) ≫
        (inhomogeneousCupPairing H k A' B').pair p q) ≫
        (cochainsMap (MonoidHom.id H) ν).f (p + q) :=
      congrArg (fun z => z ≫ (cochainsMap (MonoidHom.id H) ν).f (p + q))
        (inhomogeneousCupPairing_naturality_of_hom φ fa fb p q)
    _ = _ := Category.assoc _ _ _

end groupCohomology
