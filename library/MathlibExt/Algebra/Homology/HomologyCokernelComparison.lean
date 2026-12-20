/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.HomologyCokernelComparison
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

/-!
# A local cokernel comparison for homology of complexes

The native short complex at a degree supplies the cycles, boundaries and
homology of an arbitrary homological complex. Its local cokernel comparison
therefore compares `F(Hᵢ K)` with `Hᵢ(FK)` without requiring preservation of
cycles. The actual mapped cycle projection determines the comparison.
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

/-- The mapped cycle inclusion factors through cycles of the mapped complex. -/
def homologyCyclesComparison : F.obj (K.cycles i) ⟶
    ((F.mapHomologicalComplex c).obj K).cycles i :=
  ShortComplex.homologyCyclesComparison (K.sc i) F

/-- The cycle comparison preserves the original inclusion component. -/
@[reassoc (attr := simp)]
lemma homologyCyclesComparison_i :
    homologyCyclesComparison c K F i ≫ ((F.mapHomologicalComplex c).obj K).iCycles i =
      F.map (K.iCycles i) :=
  ShortComplex.homologyCyclesComparison_i (K.sc i) F

/-- The mapped incoming boundary has its original factorization through mapped cycles. -/
@[reassoc (attr := simp)]
lemma map_toCycles_homologyCyclesComparison :
    F.map (K.sc i).toCycles ≫ homologyCyclesComparison c K F i =
      (((F.mapHomologicalComplex c).obj K).sc i).toCycles :=
  ShortComplex.map_toCycles_homologyCyclesComparison (K.sc i) F

section Cokernel

variable [PreservesColimit (parallelPair (K.sc i).toCycles 0) F]

/-- The degreewise homology comparison needs only the actual cycles-to-homology cokernel. -/
def homologyCokernelComparison : F.obj (K.homology i) ⟶
    ((F.mapHomologicalComplex c).obj K).homology i :=
  ShortComplex.homologyCokernelComparison (K.sc i) F

/-- The actual mapped cycle-class projection characterizes the homology comparison. -/
@[reassoc (attr := simp)]
lemma map_homologyπ_homologyCokernelComparison :
    F.map (K.homologyπ i) ≫ homologyCokernelComparison c K F i =
      homologyCyclesComparison c K F i ≫ ((F.mapHomologicalComplex c).obj K).homologyπ i :=
  ShortComplex.map_homologyπ_homologyCokernelComparison (K.sc i) F

/-- Preservation of the displayed cokernel makes the mapped cycle projection epic. -/
lemma map_homologyπ_epi : Epi (F.map (K.homologyπ i)) :=
  ShortComplex.map_homologyπ_epi (K.sc i) F

/-- The original cycle-projection value uniquely determines a candidate homology map. -/
lemma homologyCokernelComparison_unique
    (q : F.obj (K.homology i) ⟶ ((F.mapHomologicalComplex c).obj K).homology i)
    (hq : F.map (K.homologyπ i) ≫ q = homologyCyclesComparison c K F i ≫
      ((F.mapHomologicalComplex c).obj K).homologyπ i) :
    q = homologyCokernelComparison c K F i :=
  ShortComplex.homologyCokernelComparison_unique (K.sc i) F q hq

/-- Vanishing of the comparison is detected on the mapped original cycles. -/
lemma homologyCokernelComparison_eq_zero_iff :
    homologyCokernelComparison c K F i = 0 ↔
      homologyCyclesComparison c K F i ≫
        ((F.mapHomologicalComplex c).obj K).homologyπ i = 0 :=
  ShortComplex.homologyCokernelComparison_eq_zero_iff (K.sc i) F

/-- An epic cycle comparison yields an epic homology comparison. -/
lemma homologyCokernelComparison_epi_of_cycles
    [Epi (homologyCyclesComparison c K F i)] :
    Epi (homologyCokernelComparison c K F i) :=
  ShortComplex.homologyCokernelComparison_epi_of_cycles (K.sc i) F

/-- The actual cycle-to-image-homology composite controls comparison epimorphy. -/
lemma homologyCokernelComparison_epi_iff :
    Epi (homologyCokernelComparison c K F i) ↔
      Epi (homologyCyclesComparison c K F i ≫
        ((F.mapHomologicalComplex c).obj K).homologyπ i) :=
  ShortComplex.homologyCokernelComparison_epi_iff (K.sc i) F

end Cokernel

variable {K} {L : HomologicalComplex C c} (φ : K ⟶ L)

/-- The cycle comparison commutes with every actual complex map. -/
@[reassoc]
lemma homologyCyclesComparison_naturality :
    F.map (cyclesMap φ i) ≫ homologyCyclesComparison c L F i =
      homologyCyclesComparison c K F i ≫
        cyclesMap ((F.mapHomologicalComplex c).map φ) i :=
  ShortComplex.homologyCyclesComparison_naturality F ((shortComplexFunctor C c i).map φ)

variable [PreservesColimit (parallelPair (K.sc i).toCycles 0) F]
  [PreservesColimit (parallelPair (L.sc i).toCycles 0) F]

/-- The locally constructed comparison is natural in an arbitrary complex map. -/
@[reassoc]
lemma homologyCokernelComparison_naturality :
    F.map (homologyMap φ i) ≫ homologyCokernelComparison c L F i =
      homologyCokernelComparison c K F i ≫
        homologyMap ((F.mapHomologicalComplex c).map φ) i :=
  ShortComplex.homologyCokernelComparison_naturality F ((shortComplexFunctor C c i).map φ)

end HomologicalComplex
