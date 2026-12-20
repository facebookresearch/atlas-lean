/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
The abelian small-étale application follows the coefficient category and
derived-sections conventions of AxiomMath/Stacks, revision
ea58435651f8d008abd1b5ec5e534e75a56957bb,
StacksFrontier/AlgebraicGeometry/EtaleCohomology/SmallEtaleDerivedGlobalSectionsExistence.lean.
Those sources are licensed under the Apache License, Version 2.0.
https://www.apache.org/licenses/LICENSE-2.0
-/

import MathlibExt.Algebra.Homology.DerivedCategory.TotalRightDerivedVerticalTruncation
import MathlibExt.AlgebraicGeometry.SmallEtaleBoundedTotalDerivedSections

/-!
# Vertical truncation of total derived sections on the small étale site

These maps act on the existing total right derived functor of global sections
of abelian sheaves. The input complex is bounded below. Global sections are
left exact, and the sheaf category is Grothendieck, so the comparison and
single-sheaf maps used below are constructed from the native derived units.

No quasi-coherence, structure sheaf action, affine acyclicity, upper bound or
cohomological-dimension bound is used. Equality with a spectral-sequence edge
is left open until that spectral sequence is constructed and identified.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits
open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme

namespace MathlibExt.AlgebraicGeometry

universe u v wS wA

variable (X : Scheme.{u})
  [HasDerivedCategory.{wS} (SmallEtaleAbSheaves.{u, v} X)]
  [HasDerivedCategory.{wA} AddCommGrpCat.{max (u + 1) v}]

private instance : PreservesFiniteLimits (smallEtaleGlobalSections.{u, v} X) := by
  infer_instance

/-- The actual total-derived cohomology maps to sections of the cohomology sheaf. -/
def smallEtaleTotalVerticalMap (n : ℤ) :
    smallEtaleHypercohomologyTotal.{u, v, wS, wA} X n ⟶
      DerivedCategory.Plus.homologyFunctor (SmallEtaleAbSheaves.{u, v} X) n ⋙
        smallEtaleGlobalSections.{u, v} X :=
  (smallEtaleGlobalSections.{u, v} X).totalRightDerivedVerticalMap n

/-- A map of bounded-below étale complexes preserves the actual vertical map. -/
theorem smallEtaleTotalVerticalMap_naturality (n : ℤ)
    {K L : DerivedCategory.Plus (SmallEtaleAbSheaves.{u, v} X)} (f : K ⟶ L) :
    (smallEtaleHypercohomologyTotal.{u, v, wS, wA} X n).map f ≫
        (smallEtaleTotalVerticalMap.{u, v, wS, wA} X n).app L =
      (smallEtaleTotalVerticalMap.{u, v, wS, wA} X n).app K ≫
        (smallEtaleGlobalSections.{u, v} X).map
          ((DerivedCategory.Plus.homologyFunctor (SmallEtaleAbSheaves.{u, v} X) n).map f) :=
  (smallEtaleTotalVerticalMap.{u, v, wS, wA} X n).naturality f

/-- The factorization uses the image under total `RΓ` of the original
truncation projection, the earned degree-`n` single comparison and `R⁰Γ ≅ Γ`. -/
theorem smallEtaleTotalVerticalMap_factorization (n : ℤ)
    (K : DerivedCategory.Plus (SmallEtaleAbSheaves.{u, v} X)) :
    (smallEtaleTotalVerticalMap.{u, v, wS, wA} X n).app K =
      (DerivedCategory.homologyFunctor AddCommGrpCat.{max (u + 1) v} n).map
          ((smallEtaleTotalDerivedSections.{u, v, wS, wA} X).map
            (DerivedCategory.Plus.ι.map
              (((DerivedCategory.Plus.TStructure.t
                (C := SmallEtaleAbSheaves.{u, v} X)).truncGEπ n).app K))) ≫
        ((smallEtaleGlobalSections.{u, v} X).
          totalRightDerivedSingleToTruncGEHomologyIso n K).inv ≫
          ((smallEtaleGlobalSections.{u, v} X).
            totalRightDerivedSingleHomologyIsoSelf n).hom.app
              ((DerivedCategory.Plus.homologyFunctor
                (SmallEtaleAbSheaves.{u, v} X) n).obj K) := by
  change (smallEtaleGlobalSections.{u, v} X).totalRightDerivedVerticalMorphism n K = _
  rw [(smallEtaleGlobalSections.{u, v} X).totalRightDerivedVerticalMorphism_eq,
    (smallEtaleGlobalSections.{u, v} X).totalRightDerivedVerticalProjection_app]

/-- Total derived sections of a single sheaf recover ordinary sheaf cohomology. -/
def smallEtaleTotalSingleSheafIso (n : ℕ) :
    DerivedCategory.Plus.singleFunctor (SmallEtaleAbSheaves.{u, v} X) 0 ⋙
      smallEtaleHypercohomologyTotal.{u, v, wS, wA} X (n : ℤ) ≅
        (smallEtaleGlobalSections.{u, v} X).rightDerived n :=
  (smallEtaleGlobalSections.{u, v} X).totalRightDerivedSingleIso n

/-- The single-sheaf comparison respects each original sheaf map. -/
theorem smallEtaleTotalSingleSheafIso_naturality (n : ℕ)
    {S T : SmallEtaleAbSheaves.{u, v} X} (f : S ⟶ T) :
    (smallEtaleHypercohomologyTotal.{u, v, wS, wA} X (n : ℤ)).map
        ((DerivedCategory.Plus.singleFunctor (SmallEtaleAbSheaves.{u, v} X) 0).map f) ≫
      (smallEtaleTotalSingleSheafIso.{u, v, wS, wA} X n).hom.app T =
        (smallEtaleTotalSingleSheafIso.{u, v, wS, wA} X n).hom.app S ≫
          ((smallEtaleGlobalSections.{u, v} X).rightDerived n).map f :=
  (smallEtaleTotalSingleSheafIso.{u, v, wS, wA} X n).hom.naturality f

/-- The degree-zero comparison is the native underived global-sections map. -/
def smallEtaleTotalSingleSheafZeroIso :
    DerivedCategory.Plus.singleFunctor (SmallEtaleAbSheaves.{u, v} X) 0 ⋙
      smallEtaleHypercohomologyTotal.{u, v, wS, wA} X 0 ≅
        smallEtaleGlobalSections.{u, v} X :=
  (smallEtaleGlobalSections.{u, v} X).totalRightDerivedSingleZeroIso

/-- Placing a sheaf in degree `n` identifies degree-`n` total-derived cohomology
with its original sections, through the normalized single comparison. -/
def smallEtaleTotalShiftedSingleIso (n : ℤ) :
    DerivedCategory.Plus.singleFunctor (SmallEtaleAbSheaves.{u, v} X) n ⋙
      smallEtaleHypercohomologyTotal.{u, v, wS, wA} X n ≅
        smallEtaleGlobalSections.{u, v} X :=
  (smallEtaleGlobalSections.{u, v} X).totalRightDerivedSingleHomologyIsoSelf n

/-- The actual truncation projection is invertible on a sheaf in its own degree. -/
theorem smallEtaleTotalVerticalProjection_isIso_single (n : ℤ)
    (S : SmallEtaleAbSheaves.{u, v} X) :
    IsIso (((smallEtaleGlobalSections.{u, v} X).totalRightDerivedVerticalProjection n).app
      ((DerivedCategory.Plus.singleFunctor (SmallEtaleAbSheaves.{u, v} X) n).obj S)) := by
  rw [(smallEtaleGlobalSections.{u, v} X).totalRightDerivedVerticalProjection_app]
  haveI : IsIso (((DerivedCategory.Plus.TStructure.t
      (C := SmallEtaleAbSheaves.{u, v} X)).truncGEπ n).app
        ((DerivedCategory.Plus.singleFunctor (SmallEtaleAbSheaves.{u, v} X) n).obj S)) := by
    infer_instance
  infer_instance

/-- The actual vertical map is invertible on a sheaf placed in its own degree.
This uses the proved support of that single object, not an unqualified edge-isomorphism claim. -/
theorem smallEtaleTotalVerticalMap_isIso_single (n : ℤ)
    (S : SmallEtaleAbSheaves.{u, v} X) :
    IsIso ((smallEtaleTotalVerticalMap.{u, v, wS, wA} X n).app
      ((DerivedCategory.Plus.singleFunctor (SmallEtaleAbSheaves.{u, v} X) n).obj S)) := by
  change IsIso ((smallEtaleGlobalSections.{u, v} X).totalRightDerivedVerticalMorphism n
    ((DerivedCategory.Plus.singleFunctor (SmallEtaleAbSheaves.{u, v} X) n).obj S))
  rw [(smallEtaleGlobalSections.{u, v} X).totalRightDerivedVerticalMorphism_eq]
  haveI := smallEtaleTotalVerticalProjection_isIso_single.{u, v, wS, wA} X n S
  infer_instance

end MathlibExt.AlgebraicGeometry
