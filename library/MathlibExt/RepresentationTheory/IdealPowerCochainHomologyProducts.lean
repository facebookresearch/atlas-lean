/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RepresentationTheory.IdealPowerCochainCoefficientNaturality

/-!
# Homology of the filtered cochain products

The signed pairing of ideal-power cochains induces the cup product on
cohomology followed by their coefficient multiplication. Its quotient-cochain
pairing similarly induces the published graded-coefficient cup product. The
quotient and algebra coefficient squares therefore commute on
cohomology, through the cochain maps.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u

namespace groupCohomology.IdealPowerFiltration

open CategoryTheory MonoidalCategory
open Representation.StableIdealPowerProducts

variable (k : Type u) [CommRing k] {R : Type u} [CommRing R] [Algebra k R]
  (G : Type u) [Group G] (α : G →* (R ≃ₐ[k] R)) (I : Ideal R)
  (hI : ∀ g : G, ∀ ⦃x : R⦄, x ∈ I → α g x ∈ I)

/-- The cup product contracted by multiplication of the ideal-power coefficients. -/
abbrev filteredCup (a b p q : ℕ) :
    groupCohomology (powerCoefficient k α I hI a) p ⊗
        groupCohomology (powerCoefficient k α I hI b) q ⟶
      groupCohomology (powerCoefficient k α I hI (a + b)) (p + q) :=
  cup G k (powerCoefficient k α I hI a) (powerCoefficient k α I hI b) p q ≫
    (functor k G (p + q)).map (powerMultiplication k G α I hI a b)

/-- The filtered cochain pairing induces this contracted cup map. -/
theorem powerPairing_homology (a b p q : ℕ) :
    (powerPairing k G α I hI a b).pairHomology p q = filteredCup k G α I hI a b p q := by
  simpa only [powerPairing, HomologicalComplex.homologyMap_id,
    MonoidalCategory.id_tensorHom_id, Category.id_comp, filteredCup, cup] using
    HomologicalComplex.CochainGradedPairing.pairHomology_whisker
      (inhomogeneousCupPairing G k (powerCoefficient k α I hI a)
        (powerCoefficient k α I hI b)) (𝟙 _) (𝟙 _)
        ((cochainsFunctor k G).map (powerMultiplication k G α I hI a b)) p q

/-- The quotient-cochain pairing induces the graded-coefficient cup map. -/
theorem gradedPairing_homology (a b p q : ℕ) :
    (gradedPairing k G α I hI a b).pairHomology p q = gradedCup k G α I hI a b p q := by
  simpa only [gradedPairing, HomologicalComplex.homologyMap_id,
    MonoidalCategory.id_tensorHom_id, Category.id_comp, gradedCup, cup] using
    HomologicalComplex.CochainGradedPairing.pairHomology_whisker
      (inhomogeneousCupPairing G k (gradedCoefficient k α I hI a)
        (gradedCoefficient k α I hI b)) (𝟙 _) (𝟙 _)
        ((cochainsFunctor k G).map (Rep.ofHom (gradedProductIntertwining α I hI a b))) p q

/-- The quotient-cochain projections preserve the induced filtered cup map. -/
theorem filteredCup_projection (a b p q : ℕ) :
    filteredCup k G α I hI a b p q ≫
        HomologicalComplex.homologyMap (cochainProjection k G α I hI (a + b)) (p + q) =
      (HomologicalComplex.homologyMap (cochainProjection k G α I hI a) p ⊗ₘ
        HomologicalComplex.homologyMap (cochainProjection k G α I hI b) q) ≫
        gradedCup k G α I hI a b p q := by
  have hn := HomologicalComplex.CochainGradedPairing.pairHomology_naturality
    (powerPairing k G α I hI a b) (gradedPairing k G α I hI a b)
    (cochainProjection k G α I hI a) (cochainProjection k G α I hI b)
    (cochainProjection k G α I hI (a + b))
    (fun i j => cochainProjection_pairing k G α I hI a b i j) p q
  simpa only [powerPairing_homology, gradedPairing_homology] using hn.symm

variable {S : Type u} [CommRing S] [Algebra k S]
  (β : G →* (S ≃ₐ[k] S)) (J : Ideal S)
  (hJ : ∀ g : G, ∀ ⦃x : S⦄, x ∈ J → β g x ∈ J)
  (f : R →ₐ[k] S) (hIJ : Ideal.map f.toRingHom I ≤ J)
  (hf : ∀ g : G, ∀ x : R, f (α g x) = β g (f x))

/-- Equivariant algebra coefficient cochain maps preserve the filtered cup maps
 after passing to homology. -/
theorem filteredCup_coefficient_naturality (a b p q : ℕ) :
    filteredCup k G α I hI a b p q ≫
        HomologicalComplex.homologyMap
          (cochainCoefficientMap k G α I hI β J hJ f hIJ hf (a + b)) (p + q) =
      (HomologicalComplex.homologyMap
          (cochainCoefficientMap k G α I hI β J hJ f hIJ hf a) p ⊗ₘ
        HomologicalComplex.homologyMap
          (cochainCoefficientMap k G α I hI β J hJ f hIJ hf b) q) ≫
        filteredCup k G β J hJ a b p q := by
  have hn := HomologicalComplex.CochainGradedPairing.pairHomology_naturality
    (powerPairing k G α I hI a b) (powerPairing k G β J hJ a b)
    (cochainCoefficientMap k G α I hI β J hJ f hIJ hf a)
    (cochainCoefficientMap k G α I hI β J hJ f hIJ hf b)
    (cochainCoefficientMap k G α I hI β J hJ f hIJ hf (a + b))
    (fun i j => cochainCoefficientMap_pairing k G α I hI β J hJ f hIJ hf a b i j) p q
  simpa only [powerPairing_homology] using hn.symm

end groupCohomology.IdealPowerFiltration
