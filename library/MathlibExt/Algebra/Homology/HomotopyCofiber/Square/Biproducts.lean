/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomotopyCofiber.Square.Composition

/-!
# Binary biproduct compatibility of cofiber coefficients

The additive cofiber functor preserves each existing binary biproduct of
arrows. The native coefficient natural isomorphism commutes with these
binary comparisons. Additivity supplies the target image biproducts.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC uD vD w

namespace HomologicalComplex.CofiberSquare

open CategoryTheory CategoryTheory.Limits

variable (C : Type uC) [Category.{vC} C] [Preadditive C] [HasBinaryBiproducts C]
variable {ι : Type w} (c : ComplexShape ι) [DecidableRel c.Rel]
variable (a b : Arrow (HomologicalComplex C c)) [HasBinaryBiproduct a b]

/-- The native binary comparison of the additive cofiber functor. -/
def binaryIso :
    (functor C c).obj (a ⊞ b) ≅ (functor C c).obj a ⊞ (functor C c).obj b :=
  (functor C c).mapBiprod a b

/-- The source cofiber projection has its actual original arrow projection. -/
@[reassoc] theorem binaryIso_hom_fst :
    (binaryIso C c a b).hom ≫ biprod.fst = (functor C c).map (biprod.fst : a ⊞ b ⟶ a) := by
  rw [binaryIso, Functor.mapBiprod_hom, biprod.lift_fst]

/-- The second cofiber projection has its actual original arrow projection. -/
@[reassoc] theorem binaryIso_hom_snd :
    (binaryIso C c a b).hom ≫ biprod.snd = (functor C c).map (biprod.snd : a ⊞ b ⟶ b) := by
  rw [binaryIso, Functor.mapBiprod_hom, biprod.lift_snd]

/-- The inverse binary comparison retains the first original arrow inclusion. -/
@[reassoc] theorem inl_binaryIso_inv :
    biprod.inl ≫ (binaryIso C c a b).inv = (functor C c).map (biprod.inl : a ⟶ a ⊞ b) := by
  rw [binaryIso, Functor.mapBiprod_inv, biprod.inl_desc]

/-- The inverse binary comparison retains the second original arrow inclusion. -/
@[reassoc] theorem inr_binaryIso_inv :
    biprod.inr ≫ (binaryIso C c a b).inv = (functor C c).map (biprod.inr : b ⟶ a ⊞ b) := by
  rw [binaryIso, Functor.mapBiprod_inv, biprod.inr_desc]

variable {D : Type uD} [Category.{vD} D] [Preadditive D]

/-- The native binary comparison of the additive coefficient-arrow functor. -/
def mappedBinaryIso (H : C ⥤ D) [H.Additive] :
    (afterFunctor C c H).obj (a ⊞ b) ≅
      (afterFunctor C c H).obj a ⊞ (afterFunctor C c H).obj b :=
  (afterFunctor C c H).mapBiprod a b

private lemma mapBiprod_hom_fst (F : Arrow (HomologicalComplex C c) ⥤ HomologicalComplex D c)
    [F.Additive] : (F.mapBiprod a b).hom ≫ biprod.fst = F.map (biprod.fst : a ⊞ b ⟶ a) := by
  rw [Functor.mapBiprod_hom, biprod.lift_fst]

private lemma mapBiprod_hom_snd (F : Arrow (HomologicalComplex C c) ⥤ HomologicalComplex D c)
    [F.Additive] : (F.mapBiprod a b).hom ≫ biprod.snd = F.map (biprod.snd : a ⊞ b ⟶ b) := by
  rw [Functor.mapBiprod_hom, biprod.lift_snd]

/-- The coefficient chart commutes with both actual binary cofiber comparisons. -/
theorem coefficient_binary (H : C ⥤ D) [H.Additive] :
    ((functor C c ⋙ H.mapHomologicalComplex c).mapBiprod a b).hom ≫
        biprod.map (coefficientIso H a.hom).hom (coefficientIso H b.hom).hom =
      (coefficientIso H (a ⊞ b).hom).hom ≫ (mappedBinaryIso C c a b H).hom := by
  dsimp only [mappedBinaryIso]
  apply biprod.hom_ext
  · simp only [Category.assoc, biprod.map_fst]
    rw [← Category.assoc, mapBiprod_hom_fst, mapBiprod_hom_fst]
    exact (coefficientNatIso C c H).hom.naturality (biprod.fst : a ⊞ b ⟶ a)
  · simp only [Category.assoc, biprod.map_snd]
    rw [← Category.assoc, mapBiprod_hom_snd, mapBiprod_hom_snd]
    exact (coefficientNatIso C c H).hom.naturality (biprod.snd : a ⊞ b ⟶ b)

/-- The mapped binary comparison retains the first actual coefficient arrow projection. -/
@[reassoc] theorem mappedBinaryIso_hom_fst (H : C ⥤ D) [H.Additive] :
    (mappedBinaryIso C c a b H).hom ≫ biprod.fst =
      (afterFunctor C c H).map (biprod.fst : a ⊞ b ⟶ a) :=
  mapBiprod_hom_fst C c a b (afterFunctor C c H)

/-- The mapped binary comparison retains the second actual coefficient arrow projection. -/
@[reassoc] theorem mappedBinaryIso_hom_snd (H : C ⥤ D) [H.Additive] :
    (mappedBinaryIso C c a b H).hom ≫ biprod.snd =
      (afterFunctor C c H).map (biprod.snd : a ⊞ b ⟶ b) :=
  mapBiprod_hom_snd C c a b (afterFunctor C c H)

end HomologicalComplex.CofiberSquare
