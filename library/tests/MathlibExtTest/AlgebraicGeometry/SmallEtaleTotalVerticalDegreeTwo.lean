/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.AlgebraicGeometry.EtaleCohomology.SmallEtaleTotalVerticalTruncation

/-!
# A degree-two small-étale client of the actual total vertical map

The first result is a naturality square on bounded-below complexes of abelian
sheaves. For a sheaf placed in degree two, the normalized single comparison
turns an original section into a total-derived cohomology class. That class has
the prescribed single-comparison value and, when the section is nonzero, its
image under the actual vertical truncation map is nonzero.

There is no input comparison isomorphism or assumption on quasi-coherence.
The spectral-sequence edge equality is outside this client.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits
open _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry

namespace MathlibExtTest.SmallEtaleTotalVerticalDegreeTwo

universe u v wS wA

variable (X : Scheme.{u})
  [HasDerivedCategory.{wS} (SmallEtaleAbSheaves.{u, v} X)]
  [HasDerivedCategory.{wA} AddCommGrpCat.{max (u + 1) v}]

/-- Degree two of the actual total vertical truncation map is natural. -/
theorem vertical_naturality
    {K L : DerivedCategory.Plus (SmallEtaleAbSheaves.{u, v} X)} (f : K ⟶ L) :
    (smallEtaleHypercohomologyTotal.{u, v, wS, wA} X 2).map f ≫
        (smallEtaleTotalVerticalMap.{u, v, wS, wA} X 2).app L =
      (smallEtaleTotalVerticalMap.{u, v, wS, wA} X 2).app K ≫
        (smallEtaleGlobalSections.{u, v} X).map
          ((DerivedCategory.Plus.homologyFunctor (SmallEtaleAbSheaves.{u, v} X) 2).map f) :=
  smallEtaleTotalVerticalMap_naturality.{u, v, wS, wA} X 2 f

/-- A section gives a degree-two class on the corresponding shifted single sheaf. -/
def sectionClass (S : SmallEtaleAbSheaves.{u, v} X)
    (s : (smallEtaleGlobalSections.{u, v} X).obj S) :
    (smallEtaleHypercohomologyTotal.{u, v, wS, wA} X 2).obj
      ((DerivedCategory.Plus.singleFunctor (SmallEtaleAbSheaves.{u, v} X) 2).obj S) :=
  (smallEtaleTotalShiftedSingleIso.{u, v, wS, wA} X 2).inv.app S s

/-- The normalized comparison reads the original section exactly. -/
theorem sectionClass_readout (S : SmallEtaleAbSheaves.{u, v} X)
    (s : (smallEtaleGlobalSections.{u, v} X).obj S) :
    (smallEtaleTotalShiftedSingleIso.{u, v, wS, wA} X 2).hom.app S
        (sectionClass.{u, v, wS, wA} X S s) = s := by
  have h := congrArg
    (fun f : (smallEtaleGlobalSections.{u, v} X).obj S ⟶
      (smallEtaleGlobalSections.{u, v} X).obj S => f s)
    (Iso.inv_hom_id_app (smallEtaleTotalShiftedSingleIso.{u, v, wS, wA} X 2) S)
  simpa only [sectionClass, ConcreteCategory.comp_apply, ConcreteCategory.id_apply] using h

/-- The class is nonzero whenever the original section is nonzero. -/
theorem sectionClass_ne_zero (S : SmallEtaleAbSheaves.{u, v} X)
    (s : (smallEtaleGlobalSections.{u, v} X).obj S) (hs : s ≠ 0) :
    sectionClass.{u, v, wS, wA} X S s ≠ 0 := by
  intro h
  apply hs
  rw [← sectionClass_readout.{u, v, wS, wA} X S s, h]
  exact map_zero _

/-- Original sheaf maps carry the constructed class to the class of the mapped section. -/
theorem sectionClass_naturality {S T : SmallEtaleAbSheaves.{u, v} X} (f : S ⟶ T)
    (s : (smallEtaleGlobalSections.{u, v} X).obj S) :
    (smallEtaleHypercohomologyTotal.{u, v, wS, wA} X 2).map
        ((DerivedCategory.Plus.singleFunctor (SmallEtaleAbSheaves.{u, v} X) 2).map f)
        (sectionClass.{u, v, wS, wA} X S s) =
      sectionClass.{u, v, wS, wA} X T ((smallEtaleGlobalSections.{u, v} X).map f s) := by
  have h := congrArg
    (fun g : (smallEtaleGlobalSections.{u, v} X).obj S ⟶
      (smallEtaleHypercohomologyTotal.{u, v, wS, wA} X 2).obj
        ((DerivedCategory.Plus.singleFunctor (SmallEtaleAbSheaves.{u, v} X) 2).obj T) => g s)
    ((smallEtaleTotalShiftedSingleIso.{u, v, wS, wA} X 2).inv.naturality f)
  simpa only [sectionClass, ConcreteCategory.comp_apply] using h.symm

/-- The actual degree-two vertical map preserves this nonzero class. -/
theorem sectionClass_vertical_ne_zero (S : SmallEtaleAbSheaves.{u, v} X)
    (s : (smallEtaleGlobalSections.{u, v} X).obj S) (hs : s ≠ 0) :
    (smallEtaleTotalVerticalMap.{u, v, wS, wA} X 2).app
        ((DerivedCategory.Plus.singleFunctor (SmallEtaleAbSheaves.{u, v} X) 2).obj S)
        (sectionClass.{u, v, wS, wA} X S s) ≠ 0 := by
  let f := (smallEtaleTotalVerticalMap.{u, v, wS, wA} X 2).app
    ((DerivedCategory.Plus.singleFunctor (SmallEtaleAbSheaves.{u, v} X) 2).obj S)
  haveI : IsIso f := smallEtaleTotalVerticalMap_isIso_single.{u, v, wS, wA} X 2 S
  have hf : Function.Injective f := (AddCommGrpCat.mono_iff_injective f).1 inferInstance
  intro h
  apply sectionClass_ne_zero.{u, v, wS, wA} X S s hs
  apply hf
  simpa only [map_zero] using h

end MathlibExtTest.SmallEtaleTotalVerticalDegreeTwo
