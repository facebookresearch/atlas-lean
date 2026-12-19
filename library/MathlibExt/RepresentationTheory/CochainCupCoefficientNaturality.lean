/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.CupProductNaturality

/-!
# Naturality of contracted cochain cup pairings

A coefficient multiplication `μ : A ⊗ B → C` postcomposes the existing signed
cochain cup pairing. A commuting square of such coefficient multiplications
induces a commuting square of contracted cochain pairings in every pair of
degrees. The construction uses the cup cochain maps.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u

namespace groupCohomology

open CategoryTheory MonoidalCategory

variable (k G : Type u) [CommRing k] [Group G]

/-- A commuting square of coefficient multiplications gives naturality of the original
 cochain cup pairing after postcomposition with those multiplications. -/
theorem contractedCochainPairing_naturality
    {A B C A' B' C' : Rep k G} (μ : A ⊗ B ⟶ C) (ν : A' ⊗ B' ⟶ C')
    (fa : A ⟶ A') (fb : B ⟶ B') (fc : C ⟶ C')
    (hm : μ ≫ fc = (fa ⊗ₘ fb) ≫ ν) (p q : ℕ) :
    ((inhomogeneousCupPairing G k A B).whisker (𝟙 _) (𝟙 _)
        ((cochainsFunctor k G).map μ)).pair p q ≫
        ((cochainsFunctor k G).map fc).f (p + q) =
      (((cochainsFunctor k G).map fa).f p ⊗ₘ
        ((cochainsFunctor k G).map fb).f q) ≫
        ((inhomogeneousCupPairing G k A' B').whisker (𝟙 _) (𝟙 _)
          ((cochainsFunctor k G).map ν)).pair p q := by
  simp only [HomologicalComplex.CochainGradedPairing.whisker_pair,
    HomologicalComplex.id_f, MonoidalCategory.id_tensorHom_id, Category.id_comp]
  let F := cochainsFunctor k G
  calc
    ((inhomogeneousCupPairing G k A B).pair p q ≫ (F.map μ).f (p + q)) ≫
        (F.map fc).f (p + q) =
      (inhomogeneousCupPairing G k A B).pair p q ≫ (F.map (μ ≫ fc)).f (p + q) := by
        rw [F.map_comp, HomologicalComplex.comp_f, Category.assoc]
    _ = (inhomogeneousCupPairing G k A B).pair p q ≫
        (F.map ((fa ⊗ₘ fb) ≫ ν)).f (p + q) := by rw [hm]
    _ = (((F.map fa).f p ⊗ₘ (F.map fb).f q) ≫
        (inhomogeneousCupPairing G k A' B').pair p q) ≫ (F.map ν).f (p + q) := by
      rw [F.map_comp, HomologicalComplex.comp_f, ← Category.assoc]
      exact congrArg (fun z => z ≫ (F.map ν).f (p + q))
        (inhomogeneousCupPairing_naturality fa fb p q)
    _ = _ := Category.assoc _ _ _

end groupCohomology
