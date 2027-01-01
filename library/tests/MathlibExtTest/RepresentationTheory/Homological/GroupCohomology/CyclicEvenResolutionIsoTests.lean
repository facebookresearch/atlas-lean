/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
  Author: @toskua
-/
module

public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.CyclicEvenResolutionIso

@[expose] public section

noncomputable section

set_option autoImplicit false

open CategoryTheory MonoidalCategory

namespace groupCohomology

universe u

variable {k G : Type u} [CommRing k] [CommGroup G] [Fintype G]

example (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g) :
    (cyclicToBarChainMap (k := k) g hg).f 2 =
      cyclicToBarTwo (k := k) g :=
  cyclicToBarChainMap_f_two g hg

example (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g) :
    cyclicToBarChainMap (k := k) g hg ≫ (Rep.barResolution k G).π =
      (Rep.FiniteCyclicGroup.resolution k g hg).π :=
  cyclicToBarChainMap_comp_π g hg

example (A : Rep k G) (g : G)
    (hg : ∀ x, x ∈ Subgroup.zpowers g) :
    (cochainsIso₂ A).inv ≫ (cyclicBarCochainComparison A g hg).f 2 =
      cyclicSumTwo A g :=
  cyclicBarCochainComparison_f_two A g hg

example (A : Rep k G) (g : G)
    (hg : ∀ x, x ∈ Subgroup.zpowers g) :
    (cyclicExplicitH2Iso A g hg).hom = cyclicEvenComparisonMap A g :=
  cyclicExplicitH2Iso_hom_eq_cyclicEvenComparisonMap A g hg

example (A : Rep k G) (g : G)
    (hg : ∀ x, x ∈ Subgroup.zpowers g) :
    Function.Bijective (cyclicEvenComparisonMap A g) :=
  cyclicEvenComparisonMap_bijective A g hg

example (A : Rep k G) (g : G)
    (hg : ∀ x, x ∈ Subgroup.zpowers g) (z : cocycles₂ A) :
    (Rep.FiniteCyclicGroup.normHomCompSub A g).moduleCatHomologyIso.hom
        ((cyclicExplicitH2Iso A g hg).hom (H2π A z)) =
      (Rep.FiniteCyclicGroup.normHomCompSub A g).moduleCatLeftHomologyData.π
        (cyclicTwoCocycleInvariant A g z) :=
  cyclicExplicitH2Iso_hom_H2π A g hg z

example (A : Rep k G) (g : G)
    (x y : LinearMap.ker
      (Rep.applyAsHom A g - 𝟙 A).hom.toLinearMap) :
    (Rep.FiniteCyclicGroup.normHomCompSub A g).moduleCatLeftHomologyData.π x =
        (Rep.FiniteCyclicGroup.normHomCompSub A g).moduleCatLeftHomologyData.π y ↔
      (x : A) - (y : A) ∈ LinearMap.range A.norm.asHom.hom.toLinearMap :=
  cyclicEvenQuotient_π_eq_iff_norm A g x y

example (A B : Rep k G) (g : G)
    (hg : ∀ x, x ∈ Subgroup.zpowers g)
    (x : cocycles₁ A) (y : cocycles₁ B) :
    (Rep.FiniteCyclicGroup.normHomCompSub (A ⊗ B : Rep k G) g).moduleCatHomologyIso.hom
        ((cyclicExplicitH2Iso (A ⊗ B : Rep k G) g hg).hom
          (H2π (A ⊗ B : Rep k G) (cupCocycleOneOne A B x y))) =
      (Rep.FiniteCyclicGroup.normHomCompSub (A ⊗ B : Rep k G) g).moduleCatLeftHomologyData.π
        (cyclicTwoCocycleInvariant (A ⊗ B : Rep k G) g
          (cupCocycleOneOne A B x y)) :=
  cyclicExplicitH2Iso_hom_H2π (A ⊗ B : Rep k G) g hg
    (cupCocycleOneOne A B x y)

end groupCohomology
