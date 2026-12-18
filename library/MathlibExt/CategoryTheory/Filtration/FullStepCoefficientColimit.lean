/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Filtration.LinearFullStepColimit
public import Mathlib.CategoryTheory.Limits.Cones

/-!
# Coefficients and colimits of full-step filtrations

Every functor preserves the specific colimit of a linearly ordered
filtration with one full step. The original later inclusions are already
isomorphisms, so their coefficient maps remain isomorphisms. No global
preservation of monomorphisms, colimits, images or homology is assumed.
Coefficient transformations and filtered morphisms induce their original
underlying maps on these actual colimit targets.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe uC vC uD vD uI

namespace CategoryTheory.Filtration

variable {C : Type uC} [Category.{vC} C]
  {D : Type uD} [Category.{vD} D] {I : Type uI} [LinearOrder I]
  {H : C} (F : Filtration H I) (a : I) [IsIso (F.ι.app a)] (M : C ⥤ D)

/-- **Mapped full-step colimit.** For any coefficient functor M, the actual
mapped cocone has target M(H) and is colimiting. The universal map at a
cocone s is M((F_a→H)^{-1}) followed by s_a.

Source: derived here. -/
def fullStepCoefficientIsColimit :
    IsColimit (M.mapCocone (linearFullStepCocone F)) where
  desc s := M.map (inv (F.ι.app a)) ≫ s.ι.app a
  fac s i := by
    change M.map (F.ι.app i) ≫ M.map (inv (F.ι.app a)) ≫ s.ι.app a = s.ι.app i
    by_cases hi : i ≤ a
    · let f : i ⟶ a := homOfLE hi
      have hF : F.diagram.map f ≫ F.ι.app a = F.ι.app i := by
        simpa only [Functor.const_map, Category.comp_id] using F.ι.naturality f
      calc
        _ = M.map (F.diagram.map f ≫ F.ι.app a) ≫
            M.map (inv (F.ι.app a)) ≫ s.ι.app a := by rw [hF]
        _ = M.map (F.diagram.map f) ≫
            ((M.map (F.ι.app a) ≫ M.map (inv (F.ι.app a))) ≫ s.ι.app a) := by
          rw [M.map_comp]
          simp only [Category.assoc]
        _ = M.map (F.diagram.map f) ≫ s.ι.app a := by
          rw [← M.map_comp, IsIso.hom_inv_id, M.map_id, Category.id_comp]
        _ = s.ι.app i := s.w f
    · let f : a ⟶ i := homOfLE (le_of_not_ge hi)
      have hs : M.map (F.diagram.map f) ≫ s.ι.app i = s.ι.app a := s.w f
      have hret : (F.ι.app i ≫ inv (F.ι.app a)) ≫ F.diagram.map f = 𝟙 (F.obj i) := by
        simpa only [linearFullStepUpperIso, Category.assoc] using
          (linearFullStepUpperIso F a i (le_of_not_ge hi)).hom_inv_id
      have hm : (M.map (F.ι.app i) ≫ M.map (inv (F.ι.app a))) ≫
          M.map (F.diagram.map f) = 𝟙 (M.obj (F.obj i)) := by
        simpa only [M.map_comp, M.map_id] using congrArg M.map hret
      calc
        _ = ((M.map (F.ι.app i) ≫ M.map (inv (F.ι.app a))) ≫
              M.map (F.diagram.map f)) ≫ s.ι.app i := by
          rw [hs]
          simp only [Category.assoc]
        _ = s.ι.app i := by rw [hm, Category.id_comp]
  uniq s m hm := by
    apply (cancel_epi (M.map (F.ι.app a))).1
    change M.map (F.ι.app a) ≫ m =
      M.map (F.ι.app a) ≫ M.map (inv (F.ι.app a)) ≫ s.ι.app a
    rw [← Category.assoc, ← M.map_comp, IsIso.hom_inv_id, M.map_id, Category.id_comp]
    exact hm a

/-- **Coefficient-transformation colimit map.** A transformation τ:M→N
induces exactly τ_H on the actual mapped full-step colimit targets.

Source: derived here. -/
theorem fullStepCoefficientIsColimit_transformation (N : C ⥤ D) (τ : M ⟶ N) :
    (fullStepCoefficientIsColimit F a M).desc
        ((Cocone.precompose (whiskerLeft F.diagram τ)).obj
          (N.mapCocone (linearFullStepCocone F))) = τ.app H := by
  apply (cancel_epi (M.map (F.ι.app a))).1
  rw [(fullStepCoefficientIsColimit F a M).fac]
  exact (τ.naturality (F.ι.app a)).symm

/-- **Filtered-map colimit characteristic.** Mapping a filtered morphism
by any coefficient functor induces M(f.hom) on the actual original targets.

Source: derived here. -/
theorem fullStepCoefficientIsColimit_filteredMap
    {A B : FilteredObject C I} (f : A ⟶ B) (a : I)
    [IsIso (A.filtration.ι.app a)] :
    (fullStepCoefficientIsColimit A.filtration a M).desc
        ((Cocone.precompose (whiskerRight f.natTrans M)).obj
          (M.mapCocone (linearFullStepCocone B.filtration))) = M.map f.hom := by
  apply (cancel_epi (M.map (A.filtration.ι.app a))).1
  rw [(fullStepCoefficientIsColimit A.filtration a M).fac]
  simpa only [M.map_comp] using congrArg M.map (f.comm a)

/-- **Mixed source and coefficient colimit map.** A filtered morphism f
and coefficient transformation τ induce M(f.hom) followed by τ at B.X.

Source: derived here. -/
theorem fullStepCoefficientIsColimit_mixed
    {A B : FilteredObject C I} (f : A ⟶ B) (a : I)
    [IsIso (A.filtration.ι.app a)] (N : C ⥤ D) (τ : M ⟶ N) :
    (fullStepCoefficientIsColimit A.filtration a M).desc
        ((Cocone.precompose
            (whiskerRight f.natTrans M ≫ whiskerLeft B.filtration.diagram τ)).obj
          (N.mapCocone (linearFullStepCocone B.filtration))) =
      M.map f.hom ≫ τ.app B.X := by
  apply (cancel_epi (M.map (A.filtration.ι.app a))).1
  rw [(fullStepCoefficientIsColimit A.filtration a M).fac]
  change (M.map (f.natTrans.app a) ≫ τ.app (B.filtration.obj a)) ≫
      N.map (B.filtration.ι.app a) =
    M.map (A.filtration.ι.app a) ≫ M.map f.hom ≫ τ.app B.X
  calc
    _ = M.map (f.natTrans.app a) ≫
        (τ.app (B.filtration.obj a) ≫ N.map (B.filtration.ι.app a)) :=
      Category.assoc _ _ _
    _ = M.map (f.natTrans.app a) ≫
        (M.map (B.filtration.ι.app a) ≫ τ.app B.X) := by
      rw [τ.naturality]
    _ = M.map (f.natTrans.app a ≫ B.filtration.ι.app a) ≫ τ.app B.X := by
      rw [M.map_comp, Category.assoc]
    _ = M.map (A.filtration.ι.app a ≫ f.hom) ≫ τ.app B.X := by rw [f.comm]
    _ = _ := by rw [M.map_comp, Category.assoc]

end CategoryTheory.Filtration
