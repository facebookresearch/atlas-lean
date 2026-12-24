/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Localization.Monoidal.Functor

/-!
# Braiding through an adjunction or a monoidal localization

The left adjoint of a lax braided functor is braided monoidal when its oplax unit and tensor
comparisons are invertible. The braiding equation for a lax monoidal functor can be checked on
an essentially surjective image; in particular, a braided monoidal functor that descends through
a braided monoidal localization has a braided monoidal lift.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.OrdinaryInverseMonoidal

open CategoryTheory CategoryTheory.Functor CategoryTheory.MonoidalCategory
open CategoryTheory.BraidedCategory

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]
  [BraidedCategory C] [BraidedCategory D] [BraidedCategory E]

/-- A left adjoint with invertible oplax comparisons inherits the braiding of its right adjoint. -/
@[instance_reducible]
def braidedLeftAdjoint {F : C ⥤ D} {G : D ⥤ C} (a : F ⊣ G) [G.LaxBraided]
    (hη : IsIso ((a.leftAdjointOplaxMonoidal).η))
    (hδ : ∀ X Y, IsIso ((a.leftAdjointOplaxMonoidal).δ X Y)) : F.Braided := by
  letI oplax : F.OplaxMonoidal := a.leftAdjointOplaxMonoidal
  letI strong : F.Monoidal := Functor.Monoidal.ofOplaxMonoidal F
  refine { strong with braided := fun X Y ↦ ?_ }
  rw [← cancel_epi (OplaxMonoidal.δ F X Y), Monoidal.δ_μ_assoc,
    ← cancel_mono (OplaxMonoidal.δ F Y X)]
  simp only [Category.assoc, Monoidal.μ_δ, Category.comp_id]
  apply (a.homEquiv _ _).injective
  change a.homEquiv _ _ (F.map _ ≫ (a.homEquiv _ _).symm _) =
    a.homEquiv _ _ ((a.homEquiv _ _).symm _ ≫ _)
  rw [a.homEquiv_naturality_left, a.homEquiv_naturality_right,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply, Category.assoc, LaxBraided.braided,
    ← braiding_naturality_assoc]
  rfl

omit [MonoidalCategory C] [BraidedCategory C] in
/-- To test the braiding equation, it suffices to test objects in an essential image covering
both tensor factors. -/
theorem braidedOfImages {L : C ⥤ D} [L.EssSurj] (F : D ⥤ E) [F.LaxMonoidal]
    (h : ∀ X Y, LaxMonoidal.μ F (L.obj X) (L.obj Y) ≫ F.map (β_ _ _).hom =
      (β_ _ _).hom ≫ LaxMonoidal.μ F (L.obj Y) (L.obj X)) (X Y : D) :
    LaxMonoidal.μ F X Y ≫ F.map (β_ X Y).hom =
      (β_ _ _).hom ≫ LaxMonoidal.μ F Y X := by
  let e := L.objObjPreimageIso X
  let d := L.objObjPreimageIso Y
  rw [← cancel_epi (F.map e.hom ⊗ₘ F.map d.hom), LaxMonoidal.μ_natural_assoc,
    ← F.map_comp, braiding_naturality, F.map_comp, ← Category.assoc, h,
    Category.assoc, ← LaxMonoidal.μ_natural, braiding_naturality_assoc]

/-- The monoidal lift along a braided localization is braided when the lifted functor is. -/
@[instance_reducible]
def braidedLocalization (L : C ⥤ D) (W : MorphismProperty C) [L.IsLocalization W]
    [L.Braided] (F : D ⥤ E) (G : C ⥤ E) [G.Braided] [W.ContainsIdentities]
    [Localization.Lifting L W G F] : F.Braided := by
  letI surjective : L.EssSurj := Localization.essSurj L W
  letI strong : F.Monoidal := Localization.Monoidal.functorMonoidalOfComp L W F G
  let i := Localization.Lifting.iso L W G F
  letI liftingMonoidal : i.hom.IsMonoidal := Localization.Monoidal.lifting_isMonoidal L W F G
  letI inverseMonoidal : i.symm.hom.IsMonoidal := inferInstanceAs i.inv.IsMonoidal
  letI compBraided : (L ⋙ F).LaxBraided := LaxBraided.ofNatIso i.symm
  refine { strong with braided := braidedOfImages (L := L) F (fun X Y ↦ ?_) }
  have h := LaxBraided.braided (F := L ⋙ F) X Y
  change (LaxMonoidal.μ F _ _ ≫ F.map (LaxMonoidal.μ L X Y)) ≫ F.map (L.map _) =
    (β_ _ _).hom ≫ LaxMonoidal.μ F _ _ ≫ F.map (LaxMonoidal.μ L Y X) at h
  rw [Category.assoc, ← F.map_comp, LaxBraided.braided (F := L), F.map_comp] at h
  exact (cancel_mono (F.map (LaxMonoidal.μ L Y X))).1 (by simpa [Category.assoc] using h)

end MathlibExt.AlgebraicGeometry.OrdinaryInverseMonoidal
