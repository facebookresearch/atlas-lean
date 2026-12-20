/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomologyCokernelComparison
public import MathlibExt.Algebra.Homology.ShortComplex.HomologyCokernelComparisonComposition

/-!
# Composition of degreewise homology comparisons

The native short complex at a degree identifies the comparison of composite
additive functors with the two actual degreewise comparisons. Each displayed
cokernel has its own preservation condition. Right exact functors supply
all these conditions, including a third stage, without making any individual
comparison invertible.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Limits

universe uC vC uD vD uE vE uJ vJ uI

namespace HomologicalComplex

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  {ι : Type uI} (c : ComplexShape ι)
  (K : HomologicalComplex C c) (i : ι)

/-- Identity coefficients have the identity degreewise cycle comparison. -/
@[simp]
lemma homologyCyclesComparison_id :
    homologyCyclesComparison c K (𝟭 C) i = 𝟙 (K.cycles i) :=
  ShortComplex.homologyCyclesComparison_id (K.sc i)

/-- Identity coefficients have the identity degreewise homology comparison. -/
@[simp]
lemma homologyCokernelComparison_id :
    homologyCokernelComparison c K (𝟭 C) i = 𝟙 (K.homology i) :=
  ShortComplex.homologyCokernelComparison_id (K.sc i)

variable (F : C ⥤ D) (G : D ⥤ E) [F.Additive] [G.Additive]

/-- Composite coefficients have the composite cycle comparison in the original degree. -/
@[reassoc]
lemma homologyCyclesComparison_comp :
    homologyCyclesComparison c K (F ⋙ G) i =
      G.map (homologyCyclesComparison c K F i) ≫
        homologyCyclesComparison c ((F.mapHomologicalComplex c).obj K) G i :=
  ShortComplex.homologyCyclesComparison_comp (K.sc i) F G

section LocalCokernels

variable [PreservesColimit (parallelPair (K.sc i).toCycles 0) F]
  [PreservesColimit (parallelPair (((F.mapHomologicalComplex c).obj K).sc i).toCycles 0) G]
  [PreservesColimit (parallelPair (K.sc i).toCycles 0) (F ⋙ G)]

/-- The composite degreewise comparison uses the image of the first actual comparison. -/
@[reassoc]
lemma homologyCokernelComparison_comp :
    homologyCokernelComparison c K (F ⋙ G) i =
      G.map (homologyCokernelComparison c K F i) ≫
        homologyCokernelComparison c ((F.mapHomologicalComplex c).obj K) G i :=
  ShortComplex.homologyCokernelComparison_comp (K.sc i) F G

/-- Two-stage comparison retains the composite original cycle-projection characteristic. -/
@[reassoc]
lemma map_homologyπ_composite_comparison :
    G.map (F.map (K.homologyπ i)) ≫ G.map (homologyCokernelComparison c K F i) ≫
        homologyCokernelComparison c ((F.mapHomologicalComplex c).obj K) G i =
      G.map (homologyCyclesComparison c K F i) ≫
        homologyCyclesComparison c ((F.mapHomologicalComplex c).obj K) G i ≫
          (((F ⋙ G).mapHomologicalComplex c).obj K).homologyπ i :=
  ShortComplex.map_homologyπ_composite_comparison (K.sc i) F G

end LocalCokernels

variable {J : Type uJ} [Category.{vJ} J] [Abelian J]
  (H : E ⥤ J) [H.Additive]
  [PreservesFiniteColimits F] [PreservesFiniteColimits G] [PreservesFiniteColimits H]

/-- Three right exact coefficient functors have the actual three-stage homology comparison. -/
@[reassoc]
lemma homologyCokernelComparison_three :
    homologyCokernelComparison c K ((F ⋙ G) ⋙ H) i =
      H.map (G.map (homologyCokernelComparison c K F i)) ≫
        H.map (homologyCokernelComparison c ((F.mapHomologicalComplex c).obj K) G i) ≫
          homologyCokernelComparison c (((F ⋙ G).mapHomologicalComplex c).obj K) H i :=
  ShortComplex.homologyCokernelComparison_three (K.sc i) F G H

/-- The three-stage formula is still determined by the original mapped cycle projection. -/
@[reassoc]
lemma map_homologyπ_three_comparison :
    H.map (G.map (F.map (K.homologyπ i))) ≫
        H.map (G.map (homologyCokernelComparison c K F i)) ≫
          H.map (homologyCokernelComparison c ((F.mapHomologicalComplex c).obj K) G i) ≫
            homologyCokernelComparison c (((F ⋙ G).mapHomologicalComplex c).obj K) H i =
      homologyCyclesComparison c K ((F ⋙ G) ⋙ H) i ≫
        ((((F ⋙ G) ⋙ H).mapHomologicalComplex c).obj K).homologyπ i :=
  ShortComplex.map_homologyπ_three_comparison (K.sc i) F G H

end HomologicalComplex
