/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomologyCokernelComparison
public import MathlibExt.Algebra.Homology.ShortComplex.HomologyCokernelComparisonNaturality

/-!
# Complex and coefficient naturality of the local homology comparison

A transformation of additive coefficient functors supplies an actual map
between the mapped complexes. The original coefficient component on homology
commutes with that map after comparison. Complex maps and coefficient maps
can then be transported in either order. Only the displayed homology
cokernels must be preserved.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Limits

universe uC vC uD vD uI

namespace HomologicalComplex

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {ι : Type uI} (c : ComplexShape ι)
  (K : HomologicalComplex C c) (F G : C ⥤ D) [F.Additive] [G.Additive]
  (i : ι) (τ : F ⟶ G)

/-- Coefficient naturality holds for the actual mapped cycle inclusions. -/
@[reassoc]
lemma homologyCyclesComparison_coefficient_naturality :
    homologyCyclesComparison c K F i ≫
        cyclesMap ((NatTrans.mapHomologicalComplex τ c).app K) i =
      τ.app (K.cycles i) ≫ homologyCyclesComparison c K G i :=
  ShortComplex.homologyCyclesComparison_coefficient_naturality (K.sc i) F G τ

variable [PreservesColimit (parallelPair (K.sc i).toCycles 0) F]
  [PreservesColimit (parallelPair (K.sc i).toCycles 0) G]

/-- The comparison is natural for arbitrary additive coefficient transformations. -/
@[reassoc]
lemma homologyCokernelComparison_coefficient_naturality :
    homologyCokernelComparison c K F i ≫
        homologyMap ((NatTrans.mapHomologicalComplex τ c).app K) i =
      τ.app (K.homology i) ≫ homologyCokernelComparison c K G i :=
  ShortComplex.homologyCokernelComparison_coefficient_naturality (K.sc i) F G τ

/-- An actual coefficient isomorphism conjugates the two homology comparisons. -/
lemma homologyCokernelComparison_coefficient_iso (e : F ≅ G) :
    homologyCokernelComparison c K F i =
      e.hom.app (K.homology i) ≫ homologyCokernelComparison c K G i ≫
        homologyMap ((NatTrans.mapHomologicalComplex e.inv c).app K) i :=
  ShortComplex.homologyCokernelComparison_coefficient_iso (K.sc i) F G e

variable {K} {L : HomologicalComplex C c} (φ : K ⟶ L)
  [PreservesColimit (parallelPair (L.sc i).toCycles 0) F]
  [PreservesColimit (parallelPair (L.sc i).toCycles 0) G]

/-- Original complex transport and coefficient transport commute before comparison. -/
@[reassoc]
lemma homologyCokernelComparison_source_mixed_square :
    F.map (homologyMap φ i) ≫ τ.app (L.homology i) ≫
        homologyCokernelComparison c L G i =
      τ.app (K.homology i) ≫ G.map (homologyMap φ i) ≫
        homologyCokernelComparison c L G i :=
  ShortComplex.homologyCokernelComparison_source_mixed_square
    (S := K.sc i) F G τ ((shortComplexFunctor C c i).map φ)

/-- The two orders of actual complex and coefficient transport yield the same comparison. -/
@[reassoc]
lemma homologyCokernelComparison_mixed_naturality :
    F.map (homologyMap φ i) ≫ homologyCokernelComparison c L F i ≫
        homologyMap ((NatTrans.mapHomologicalComplex τ c).app L) i =
      τ.app (K.homology i) ≫ homologyCokernelComparison c K G i ≫
        homologyMap ((G.mapHomologicalComplex c).map φ) i :=
  ShortComplex.homologyCokernelComparison_mixed_naturality
    (S := K.sc i) F G τ ((shortComplexFunctor C c i).map φ)

end HomologicalComplex
