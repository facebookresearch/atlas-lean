/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
The vertical truncation and singleton conventions reuse
MathlibExt/Algebra/Homology/DerivedCategory/RightDerivedFunctorPlusVerticalTruncation.lean
and RightDerivedFunctorPlusSingle.lean, Copyright (c) 2026 Toskua, Apache License 2.0.
The native bounded-below derived-functor construction is Copyright (c) 2026 Joël Riou,
released under the Apache License, Version 2.0.
-/

import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusVerticalTruncation
import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusUnboundedComparison

/-!
# Vertical truncation maps for the total right derived functor

The total right derived functor is the native functor on the unbounded derived
category. Its restriction to bounded-below objects has the computed comparison
with the bounded-below right derived functor. Transporting the vertical map
through that comparison gives a map to the functor applied to cohomology.

The formula uses the actual total-derived image of the lower-truncation
projection and the inverse of the actual single-to-truncation comparison.
No comparison isomorphism is a hypothesis. Identifying this map with the edge
of a spectral sequence requires a separate construction of that sequence.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Functor

universe uC vC uD vD wC wD w

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  [HasDerivedCategory.{wC} C] [EnoughInjectives C] [IsGrothendieckAbelian.{w} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]

local notation "RF" =>
  (F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).totalRightDerived
    DerivedCategory.Qh (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))

/-- Cohomology of the actual total right derived functor on bounded-below inputs. -/
abbrev totalRightDerivedHomologyOnPlus (n : ℤ) : DerivedCategory.Plus C ⥤ D :=
  DerivedCategory.Plus.ι ⋙ RF ⋙ DerivedCategory.homologyFunctor D n

/-- The native bounded-to-total comparison gives the cohomology comparison.
The Grothendieck hypothesis supplies K-injective resolutions; the comparison
and its unit are constructed, rather than supplied by the caller. -/
def rightDerivedPlusTotalHomologyIso (n : ℤ) :
    F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor D n ≅
      F.totalRightDerivedHomologyOnPlus n :=
  F.rightDerivedFunctorPlusUnboundedHomologyIso
    (CochainComplex.exists_quasiIso_isKInjective_of_isGrothendieckAbelian (C := C))
    RF
    ((F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).totalRightDerivedUnit
      DerivedCategory.Qh (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))) n

/-- Apply the actual total right derived functor and cohomology to `K → τ≥n K`. -/
def totalRightDerivedVerticalProjection (n : ℤ) :
    F.totalRightDerivedHomologyOnPlus n ⟶
      (DerivedCategory.Plus.TStructure.t (C := C)).truncGE n ⋙
        F.totalRightDerivedHomologyOnPlus n :=
  (F.totalRightDerivedHomologyOnPlus n).leftUnitor.inv ≫
    whiskerRight ((DerivedCategory.Plus.TStructure.t (C := C)).truncGEπ n)
      (F.totalRightDerivedHomologyOnPlus n)

/-- The projection is cohomology of the original total-derived truncation map. -/
theorem totalRightDerivedVerticalProjection_app (n : ℤ) (K : DerivedCategory.Plus C) :
    (F.totalRightDerivedVerticalProjection n).app K =
      (DerivedCategory.homologyFunctor D n).map
        (RF.map (DerivedCategory.Plus.ι.map
          (((DerivedCategory.Plus.TStructure.t (C := C)).truncGEπ n).app K))) := by
  simp only [totalRightDerivedVerticalProjection, NatTrans.comp_app,
    Functor.leftUnitor_inv_app, whiskerRight_app, Category.id_comp] <;> rfl

/-- The degree-`n` single-to-truncation comparison for the actual total functor.
Its bounded-below counterpart is an isomorphism by left t-exactness. The
computed total comparison transports it without any vanishing assumption on `K`. -/
def totalRightDerivedSingleToTruncGEHomologyIso (n : ℤ) (K : DerivedCategory.Plus C) :
    (F.totalRightDerivedHomologyOnPlus n).obj
        ((DerivedCategory.Plus.singleFunctor C n).obj
          ((DerivedCategory.Plus.homologyFunctor C n).obj K)) ≅
      (F.totalRightDerivedHomologyOnPlus n).obj
        (((DerivedCategory.Plus.TStructure.t (C := C)).truncGE n).obj K) :=
  ((F.rightDerivedPlusTotalHomologyIso n).app
    ((DerivedCategory.Plus.singleFunctor C n).obj
      ((DerivedCategory.Plus.homologyFunctor C n).obj K))).symm ≪≫
    F.rightDerivedFunctorPlusSingleToTruncGEHomologyIso n K ≪≫
      (F.rightDerivedPlusTotalHomologyIso n).app
        (((DerivedCategory.Plus.TStructure.t (C := C)).truncGE n).obj K)

/-- The forward comparison is the actual total-derived image of the canonical
map `Hⁿ(K)[-n] → τ≥n K`. -/
theorem totalRightDerivedSingleToTruncGEHomologyIso_hom
    (n : ℤ) (K : DerivedCategory.Plus C) :
    (F.totalRightDerivedSingleToTruncGEHomologyIso n K).hom =
      (F.totalRightDerivedHomologyOnPlus n).map
        ((DerivedCategory.Plus.homologyToTruncGE (C := C) n).app K) := by
  let c := F.rightDerivedPlusTotalHomologyIso n
  let u := (DerivedCategory.Plus.homologyToTruncGE (C := C) n).app K
  apply (cancel_epi (c.hom.app
    ((DerivedCategory.Plus.singleFunctor C n).obj
      ((DerivedCategory.Plus.homologyFunctor C n).obj K)))).1
  simp only [totalRightDerivedSingleToTruncGEHomologyIso, Iso.trans_hom,
    Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc]
  rw [F.rightDerivedFunctorPlusSingleToTruncGEHomologyIso_hom]
  exact c.hom.naturality u

/-- The actual total functor on a sheaf placed in degree `n` has degree-`n`
cohomology identified with `F`. This uses the normalized degree-zero comparison. -/
def totalRightDerivedSingleHomologyIsoSelf (n : ℤ) :
    DerivedCategory.Plus.singleFunctor C n ⋙ F.totalRightDerivedHomologyOnPlus n ≅ F :=
  Functor.isoWhiskerLeft (DerivedCategory.Plus.singleFunctor C n)
      (F.rightDerivedPlusTotalHomologyIso n).symm ≪≫
    (Functor.associator (DerivedCategory.Plus.singleFunctor C n)
      F.rightDerivedFunctorPlus (DerivedCategory.Plus.homologyFunctor D n)).symm ≪≫
        F.rightDerivedFunctorPlusSingleHomologyIsoSelf n

/-- The single comparison consists of the computed total comparison followed by
the original normalized single-object comparison. -/
theorem totalRightDerivedSingleHomologyIsoSelf_app (n : ℤ) (A : C) :
    (F.totalRightDerivedSingleHomologyIsoSelf n).hom.app A =
      (F.rightDerivedPlusTotalHomologyIso n).inv.app
          ((DerivedCategory.Plus.singleFunctor C n).obj A) ≫
        (F.rightDerivedFunctorPlusSingleHomologyIsoSelf n).hom.app A := by
  simp [totalRightDerivedSingleHomologyIsoSelf]

/-- The vertical map on the actual total right derived functor.
It is obtained using the computed comparison of the two derived functors,
so no chosen-model agreement is required. -/
def totalRightDerivedVerticalMorphism (n : ℤ) (K : DerivedCategory.Plus C) :
    (F.totalRightDerivedHomologyOnPlus n).obj K ⟶
      F.obj ((DerivedCategory.Plus.homologyFunctor C n).obj K) :=
  (F.rightDerivedPlusTotalHomologyIso n).inv.app K ≫
    F.rightDerivedFunctorPlusVerticalEdge n K

/-- The vertical maps form a natural transformation of the actual cohomology functors. -/
def totalRightDerivedVerticalMap (n : ℤ) :
    F.totalRightDerivedHomologyOnPlus n ⟶
      DerivedCategory.Plus.homologyFunctor C n ⋙ F where
  app K := F.totalRightDerivedVerticalMorphism n K
  naturality {K L} f := by
    let c := F.rightDerivedPlusTotalHomologyIso n
    have hc := c.inv.naturality f
    have hv := F.rightDerivedFunctorPlusVerticalEdge_naturality n f
    change _ ≫ (c.inv.app L ≫ _) = (c.inv.app K ≫ _) ≫ _
    rw [← Category.assoc, hc, Category.assoc, hv, ← Category.assoc]

/-- Naturality holds as equality of the actual total-derived morphisms. -/
theorem totalRightDerivedVerticalMorphism_naturality (n : ℤ)
    {K L : DerivedCategory.Plus C} (f : K ⟶ L) :
    (F.totalRightDerivedHomologyOnPlus n).map f ≫ F.totalRightDerivedVerticalMorphism n L =
      F.totalRightDerivedVerticalMorphism n K ≫
        F.map ((DerivedCategory.Plus.homologyFunctor C n).map f) :=
  (F.totalRightDerivedVerticalMap n).naturality f

/-- The total-derived truncation projection has its computed comparison square. -/
theorem totalRightDerivedVerticalProjection_comparison (n : ℤ)
    (K : DerivedCategory.Plus C) :
    (F.totalRightDerivedVerticalProjection n).app K =
      (F.rightDerivedPlusTotalHomologyIso n).inv.app K ≫
        (DerivedCategory.Plus.homologyFunctor D n).map
          ((F.rightDerivedFunctorPlusVerticalTruncation n).app K) ≫
        (F.rightDerivedPlusTotalHomologyIso n).hom.app
          (((DerivedCategory.Plus.TStructure.t (C := C)).truncGE n).obj K) := by
  let c := F.rightDerivedPlusTotalHomologyIso n
  let p := ((DerivedCategory.Plus.TStructure.t (C := C)).truncGEπ n).app K
  apply (cancel_epi (c.hom.app K)).1
  rw [totalRightDerivedVerticalProjection_app]
  change c.hom.app K ≫ (F.totalRightDerivedHomologyOnPlus n).map p =
    c.hom.app K ≫ c.inv.app K ≫ _ ≫ c.hom.app _
  simp only [Iso.hom_inv_id_app_assoc]
  exact (c.hom.naturality p).symm

/-- The actual total vertical map factors through the actual total truncation
projection, the inverse earned single-to-truncation map, and the normalized
single comparison. This is a morphism equality, not only a type identification. -/
theorem totalRightDerivedVerticalMorphism_eq (n : ℤ) (K : DerivedCategory.Plus C) :
    F.totalRightDerivedVerticalMorphism n K =
      (F.totalRightDerivedVerticalProjection n).app K ≫
        (F.totalRightDerivedSingleToTruncGEHomologyIso n K).inv ≫
          (F.totalRightDerivedSingleHomologyIsoSelf n).hom.app
            ((DerivedCategory.Plus.homologyFunctor C n).obj K) := by
  rw [totalRightDerivedVerticalProjection_comparison,
    totalRightDerivedSingleHomologyIsoSelf_app]
  simp [totalRightDerivedVerticalMorphism, totalRightDerivedSingleToTruncGEHomologyIso,
    rightDerivedFunctorPlusVerticalEdge, rightDerivedFunctorPlusVerticalEdgeToSingle,
    Category.assoc]

/-- On a sheaf placed in degree zero, actual total-derived cohomology agrees
with the ordinary right derived functor, naturally in that sheaf. -/
def totalRightDerivedSingleIso (n : ℕ) :
    DerivedCategory.Plus.singleFunctor C 0 ⋙
      F.totalRightDerivedHomologyOnPlus (n : ℤ) ≅ F.rightDerived n :=
  Functor.isoWhiskerLeft (DerivedCategory.Plus.singleFunctor C 0)
      (F.rightDerivedPlusTotalHomologyIso (n : ℤ)).symm ≪≫
    F.rightDerivedFunctorPlusSingleIso n

/-- The single-sheaf comparison commutes with every original sheaf morphism. -/
theorem totalRightDerivedSingleIso_naturality (n : ℕ) {A B : C} (f : A ⟶ B) :
    (F.totalRightDerivedHomologyOnPlus (n : ℤ)).map
        ((DerivedCategory.Plus.singleFunctor C 0).map f) ≫
      (F.totalRightDerivedSingleIso n).hom.app B =
        (F.totalRightDerivedSingleIso n).hom.app A ≫ (F.rightDerived n).map f :=
  (F.totalRightDerivedSingleIso n).hom.naturality f

/-- Degree-zero total-derived cohomology of a single sheaf is the original
left-exact functor, with the native degree-zero identification. -/
def totalRightDerivedSingleZeroIso :
    DerivedCategory.Plus.singleFunctor C 0 ⋙
      F.totalRightDerivedHomologyOnPlus 0 ≅ F :=
  F.totalRightDerivedSingleIso 0 ≪≫ F.rightDerivedZeroIsoSelf

end CategoryTheory.Functor
