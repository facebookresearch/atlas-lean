/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomotopyCofiber.CoefficientGluing
public import MathlibExt.Algebra.Homology.HomotopyCofiber.ClassLifting

/-!
# Iterating complete cofiber coefficient charts

Two additive coefficient functors compare the complete cofiber sequences in two
successive stages. Applying the outer short-complex functor to the inner chart
and composing with the outer chart gives the iterated sequence isomorphism.
Local homology preservation is required on the original cofiber for the inner
stage and on the actual inner mapped cofiber for the outer stage. These different
rows are kept explicit. The resulting local homology chart and class readout use
the two stages without any global exactness or fullness premise.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC uD vD uE vE

namespace HomologicalComplex.CofiberCoefficients

open CategoryTheory CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  (H : C ⥤ D) [H.Additive] (J : D ⥤ E) [J.Additive]
  {A B : ChainComplex C ℤ} (φ : A ⟶ B)

/-- Two additive stages give a constructed comparison of the complete cofiber sequences. -/
def iteratedSequenceIso :
    ((cofiberSequence φ).map (H.mapHomologicalComplex (.down ℤ))).map
        (J.mapHomologicalComplex (.down ℤ)) ≅
      cofiberSequence ((J.mapHomologicalComplex (.down ℤ)).map
        ((H.mapHomologicalComplex (.down ℤ)).map φ)) :=
  ((J.mapHomologicalComplex (.down ℤ)).mapShortComplex).mapIso (sequenceCoefficientIso H φ) ≪≫
    sequenceCoefficientIso J ((H.mapHomologicalComplex (.down ℤ)).map φ)

/-- The iterated comparison is the mapped inner comparison followed by the outer comparison. -/
@[simp]
theorem iteratedSequenceIso_hom :
    (iteratedSequenceIso H J φ).hom =
      ((J.mapHomologicalComplex (.down ℤ)).mapShortComplex).map
          (sequenceCoefficientIso H φ).hom ≫
        (sequenceCoefficientIso J ((H.mapHomologicalComplex (.down ℤ)).map φ)).hom := by
  rfl

/-- The two-stage mapped cofiber sequence remains short exact for arbitrary additive stages. -/
theorem iteratedMappedSequence_shortExact :
    (((cofiberSequence φ).map (H.mapHomologicalComplex (.down ℤ))).map
      (J.mapHomologicalComplex (.down ℤ))).ShortExact :=
  ShortComplex.shortExact_of_iso (iteratedSequenceIso H J φ).symm
    (cofiberSequence_shortExact ((J.mapHomologicalComplex (.down ℤ)).map
      ((H.mapHomologicalComplex (.down ℤ)).map φ)))

variable (i : ℤ)
  [H.PreservesLeftHomologyOf ((homotopyCofiber φ).sc i)]
  [J.PreservesLeftHomologyOf
    ((homotopyCofiber ((H.mapHomologicalComplex (.down ℤ)).map φ)).sc i)]

/-- The iterated homology chart uses the original and actual inner mapped cofiber separately. -/
def iteratedHomologyIso :
    (homotopyCofiber ((J.mapHomologicalComplex (.down ℤ)).map
      ((H.mapHomologicalComplex (.down ℤ)).map φ))).homology i ≅
        J.obj (H.obj ((homotopyCofiber φ).homology i)) :=
  homologyCoefficientIso J ((H.mapHomologicalComplex (.down ℤ)).map φ) i ≪≫
    J.mapIso (homologyCoefficientIso H φ i)

/-- The forward iterated chart is the outer chart followed by the outer image of the inner chart. -/
@[simp]
theorem iteratedHomologyIso_hom :
    (iteratedHomologyIso H J φ i).hom =
      (homologyCoefficientIso J ((H.mapHomologicalComplex (.down ℤ)).map φ) i).hom ≫
        J.map (homologyCoefficientIso H φ i).hom := by
  rfl

/-- The inverse iterated chart retains the reverse order of the two constructed inverses. -/
@[simp]
theorem iteratedHomologyIso_inv :
    (iteratedHomologyIso H J φ i).inv =
      J.map (homologyCoefficientIso H φ i).inv ≫
        (homologyCoefficientIso J ((H.mapHomologicalComplex (.down ℤ)).map φ) i).inv := by
  rfl

/-- An original class is transported through the two actual functor Hom maps and the chart
inverse. -/
def iteratedClassReadout (P : C) : (P ⟶ (homotopyCofiber φ).homology i) →+
    (J.obj (H.obj P) ⟶ (homotopyCofiber ((J.mapHomologicalComplex (.down ℤ)).map
      ((H.mapHomologicalComplex (.down ℤ)).map φ))).homology i) :=
  (Preadditive.rightComp _ (iteratedHomologyIso H J φ i).inv).comp
    ((J.mapAddHom).comp H.mapAddHom)

/-- The two-stage class formula uses the original class before both coefficient functors. -/
theorem iteratedClassReadout_apply (P : C) (x : P ⟶ (homotopyCofiber φ).homology i) :
    iteratedClassReadout H J φ i P x =
      J.map (H.map x) ≫ (iteratedHomologyIso H J φ i).inv := by
  rfl

/-- Iterated class readout is the outer readout of the inner class readout. -/
theorem iteratedClassReadout_two_stages (P : C)
    (x : P ⟶ (homotopyCofiber φ).homology i) :
    iteratedClassReadout H J φ i P x =
      classReadout J ((H.mapHomologicalComplex (.down ℤ)).map φ) i (H.obj P)
        (classReadout H φ i P x) := by
  rw [iteratedClassReadout_apply, iteratedHomologyIso_inv,
    classReadout_apply, classReadout_apply, J.map_comp, Category.assoc]

/-- The iterated chart recovers the composed coefficient image of the original class. -/
@[reassoc]
theorem iteratedClassReadout_hom (P : C) (x : P ⟶ (homotopyCofiber φ).homology i) :
    iteratedClassReadout H J φ i P x ≫ (iteratedHomologyIso H J φ i).hom =
      J.map (H.map x) := by
  rw [iteratedClassReadout_apply, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- Two faithful stages reflect equality of original cofiber classes through the iterated
readout. -/
theorem iteratedClassReadout_injective [H.Faithful] [J.Faithful] (P : C) :
    Function.Injective (iteratedClassReadout H J φ i P) := by
  intro x y h
  have hc := congrArg (fun f => f ≫ (iteratedHomologyIso H J φ i).hom) h
  rw [iteratedClassReadout_hom, iteratedClassReadout_hom] at hc
  exact H.map_injective (J.map_injective hc)

end HomologicalComplex.CofiberCoefficients
