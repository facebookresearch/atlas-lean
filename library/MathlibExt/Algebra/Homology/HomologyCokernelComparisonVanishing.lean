/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomologyCokernelComparison
public import MathlibExt.Algebra.Homology.ShortComplex.HomologyCokernelComparisonObstruction

/-!
# Local homology-comparison vanishing and actual complex obstructions

Original exactness in a degree forces the comparison to be zero. New
cohomology after applying a right exact functor then obstructs its
epimorphy and invertibility. These statements use the original native
complex and its actual image; they do not assume that the functor
preserves cycles or that a comparison is an isomorphism.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Limits

universe uC vC uD vD uI

namespace HomologicalComplex

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {ι : Type uI} (c : ComplexShape ι)
  (K : HomologicalComplex C c) (F : C ⥤ D) [F.Additive] (i : ι)
  [PreservesColimit (parallelPair (K.sc i).toCycles 0) F]

/-- Actual source cohomology zero makes the local comparison zero. -/
lemma homologyCokernelComparison_eq_zero_of_source (hK : IsZero (K.homology i)) :
    homologyCokernelComparison c K F i = 0 :=
  ShortComplex.homologyCokernelComparison_eq_zero_of_source (K.sc i) F hK

/-- Original exactness in the actual degree gives the same zero comparison. -/
lemma homologyCokernelComparison_eq_zero_of_exactAt (hK : K.ExactAt i) :
    homologyCokernelComparison c K F i = 0 :=
  ShortComplex.homologyCokernelComparison_eq_zero_of_exact (K.sc i) F hK

/-- With actual source cohomology zero, an epic comparison is equivalent to
zero image cohomology. -/
lemma homologyCokernelComparison_epi_iff_target_zero (hK : IsZero (K.homology i)) :
    Epi (homologyCokernelComparison c K F i) ↔
      IsZero (((F.mapHomologicalComplex c).obj K).homology i) :=
  ShortComplex.homologyCokernelComparison_epi_iff_target_zero (K.sc i) F hK

/-- New homology in the actual image obstructs comparison epimorphy in an original exact degree. -/
lemma homologyCokernelComparison_not_epi_of_exactAt (hK : K.ExactAt i)
    (hF : ¬ IsZero (((F.mapHomologicalComplex c).obj K).homology i)) :
    ¬ Epi (homologyCokernelComparison c K F i) :=
  ShortComplex.homologyCokernelComparison_not_epi_of_exact (K.sc i) F hK hF

/-- The same new image homology obstructs invertibility of the actual comparison. -/
lemma homologyCokernelComparison_not_isIso_of_exactAt (hK : K.ExactAt i)
    (hF : ¬ IsZero (((F.mapHomologicalComplex c).obj K).homology i)) :
    ¬ IsIso (homologyCokernelComparison c K F i) :=
  ShortComplex.homologyCokernelComparison_not_isIso_of_exact (K.sc i) F hK hF

/-- The native cokernel projection kills the original mapped cycle classes in this degree. -/
@[reassoc]
lemma mapped_cycles_comparison_cokernel_zero :
    homologyCyclesComparison c K F i ≫ ((F.mapHomologicalComplex c).obj K).homologyπ i ≫
      cokernel.π (homologyCokernelComparison c K F i) = 0 :=
  ShortComplex.mapped_cycles_comparison_cokernel_zero (K.sc i) F

/-- Every actual comparison representative has zero native cokernel reading. -/
lemma comparison_represented_class_cokernel_zero {X : D}
    (x : X ⟶ F.obj (K.homology i)) :
    x ≫ homologyCokernelComparison c K F i ≫
      cokernel.π (homologyCokernelComparison c K F i) = 0 :=
  ShortComplex.comparison_represented_class_cokernel_zero (K.sc i) F x

/-- A nonzero native cokernel reading excludes representation by the comparison. -/
lemma not_comparison_represented_of_cokernel_ne_zero {X : D}
    (y : X ⟶ ((F.mapHomologicalComplex c).obj K).homology i)
    (hy : y ≫ cokernel.π (homologyCokernelComparison c K F i) ≠ 0) :
    ¬ ∃ x : X ⟶ F.obj (K.homology i), x ≫ homologyCokernelComparison c K F i = y :=
  ShortComplex.not_comparison_represented_of_cokernel_ne_zero (K.sc i) F y hy

end HomologicalComplex
