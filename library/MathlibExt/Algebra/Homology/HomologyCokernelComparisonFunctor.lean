/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomologyCokernelComparisonNaturality

/-!
# Homology comparison for right exact coefficient functors

Preservation of finite colimits supplies the local homology cokernel
condition at every complex and degree. The comparisons therefore form a
natural transformation between the native homology and mapped-complex
functors. This construction uses no preservation of kernels, and its
coefficient square holds for every transformation between such functors.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Limits

universe uC vC uD vD uI

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {ι : Type uI} (c : ComplexShape ι)
  (F : C ⥤ D) [F.Additive] [PreservesFiniteColimits F] (i : ι)

/-- The native homology functors carry the comparison of a right exact coefficient functor. -/
def homologyCokernelComparisonNatTrans :
    HomologicalComplex.homologyFunctor C c i ⋙ F ⟶
      F.mapHomologicalComplex c ⋙ HomologicalComplex.homologyFunctor D c i where
  app K := HomologicalComplex.homologyCokernelComparison c K F i
  naturality {K L} φ :=
    ShortComplex.homologyCokernelComparison_naturality F
      ((HomologicalComplex.shortComplexFunctor C c i).map φ)

/-- Every component is the locally constructed comparison of its actual homology cokernel. -/
@[simp]
lemma homologyCokernelComparisonNatTrans_app (K : HomologicalComplex C c) :
    (homologyCokernelComparisonNatTrans c F i).app K =
      HomologicalComplex.homologyCokernelComparison c K F i := rfl

/-- The functorial comparison has the same original cycle-projection characteristic. -/
@[reassoc (attr := simp)]
lemma map_homologyπ_homologyCokernelComparisonNatTrans_app
    (K : HomologicalComplex C c) :
    F.map (K.homologyπ i) ≫ (homologyCokernelComparisonNatTrans c F i).app K =
      HomologicalComplex.homologyCyclesComparison c K F i ≫
        ((F.mapHomologicalComplex c).obj K).homologyπ i :=
  HomologicalComplex.map_homologyπ_homologyCokernelComparison c K F i

/-- Right exactness gives the actual epimorphic projection used to recognize comparison maps. -/
lemma mapped_homologyπ_epi (K : HomologicalComplex C c) :
    Epi (F.map (K.homologyπ i)) :=
  HomologicalComplex.map_homologyπ_epi c K F i

/-- The cycle-projection characteristic determines a transformation of the native functors. -/
lemma homologyCokernelComparisonNatTrans_unique
    (q : HomologicalComplex.homologyFunctor C c i ⋙ F ⟶
      F.mapHomologicalComplex c ⋙ HomologicalComplex.homologyFunctor D c i)
    (hq : ∀ K, F.map (K.homologyπ i) ≫ q.app K =
      HomologicalComplex.homologyCyclesComparison c K F i ≫
        ((F.mapHomologicalComplex c).obj K).homologyπ i) :
    q = homologyCokernelComparisonNatTrans c F i := by
  apply NatTrans.ext
  intro K
  exact HomologicalComplex.homologyCokernelComparison_unique c K F i (q.app K) (hq K)

variable (G : C ⥤ D) [G.Additive] [PreservesFiniteColimits G] (τ : F ⟶ G)

/-- Arbitrary coefficient transformations commute with the functorial homology comparison. -/
lemma homologyCokernelComparisonNatTrans_coefficient_naturality :
    homologyCokernelComparisonNatTrans c F i ≫
        whiskerRight (NatTrans.mapHomologicalComplex τ c)
          (HomologicalComplex.homologyFunctor D c i) =
      whiskerLeft (HomologicalComplex.homologyFunctor C c i) τ ≫
        homologyCokernelComparisonNatTrans c G i := by
  apply NatTrans.ext
  intro K
  exact ShortComplex.homologyCokernelComparison_coefficient_naturality (K.sc i) F G τ

end CategoryTheory.Functor
