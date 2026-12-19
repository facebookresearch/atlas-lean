/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Filtration.Basic

/-!
# Full steps and colimits of linearly ordered filtrations

A filtration with one full step has its original target as a colimit.
Linearity compares every index with that step; monicity makes every later
step full. This extends the opposite-integer, zero-step criterion to any
linearly ordered index and any chosen full step, without assuming colimits.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace CategoryTheory.Filtration

variable {C : Type u} [Category.{v} C] {I : Type w} [LinearOrder I]
  {H : C} (F : Filtration H I) (a : I) [IsIso (F.ι.app a)]

/-- **Structure cocone of a filtration.** The original inclusions
$F_i\to H$ form a cocone over the complete filtration diagram.

Source: derived here. -/
def linearFullStepCocone : Cocone F.diagram where
  pt := H
  ι := F.ι

/-- **Full steps above a full step.** If $a\le i$ and $F_a\to H$ is an
isomorphism, the actual inclusion $F_i\to H$ is an isomorphism. Its inverse
is the inverse at $a$ followed by the original transition $F_a\to F_i$.

Source: derived here. -/
def linearFullStepUpperIso (i : I) (hai : a ≤ i) : F.obj i ≅ H := by
  let f : a ⟶ i := homOfLE hai
  have hF : F.diagram.map f ≫ F.ι.app i = F.ι.app a := by
    simpa only [Functor.const_map, Category.comp_id] using F.ι.naturality f
  refine
    { hom := F.ι.app i
      inv := inv (F.ι.app a) ≫ F.diagram.map f
      hom_inv_id := ?_
      inv_hom_id := ?_ }
  · apply (cancel_mono (F.ι.app i)).1
    simp only [Category.assoc, hF, IsIso.inv_hom_id, Category.comp_id,
      Category.id_comp]
  · simp only [Category.assoc, hF, IsIso.inv_hom_id]

/-- **Colimit from one full step.** The original target $H$ is the colimit
of the entire diagram. For a cocone $s$, the universal map is
$(F_a\to H)^{-1}\gg s_a$.

Source: derived here. -/
def linearFullStepCoconeIsColimit : IsColimit (linearFullStepCocone F) where
  desc s := inv (F.ι.app a) ≫ s.ι.app a
  fac s i := by
    by_cases hi : i ≤ a
    · let f : i ⟶ a := homOfLE hi
      have hF : F.diagram.map f ≫ F.ι.app a = F.ι.app i := by
        simpa only [Functor.const_map, Category.comp_id] using F.ι.naturality f
      calc
        _ = (F.diagram.map f ≫ F.ι.app a) ≫ inv (F.ι.app a) ≫ s.ι.app a := by
          rw [hF]
        _ = F.diagram.map f ≫ s.ι.app a := by
          simp only [Category.assoc, IsIso.hom_inv_id_assoc]
        _ = s.ι.app i := s.w f
    · let f : a ⟶ i := homOfLE (le_of_not_ge hi)
      have hF : F.diagram.map f ≫ F.ι.app i = F.ι.app a := by
        simpa only [Functor.const_map, Category.comp_id] using F.ι.naturality f
      have hs : F.diagram.map f ≫ s.ι.app i = s.ι.app a := s.w f
      have hret : F.ι.app i ≫ inv (F.ι.app a) ≫ F.diagram.map f = 𝟙 (F.obj i) := by
        apply (cancel_mono (F.ι.app i)).1
        simp only [Category.assoc, hF, IsIso.inv_hom_id, Category.comp_id,
          Category.id_comp]
      calc
        _ = F.ι.app i ≫ inv (F.ι.app a) ≫ F.diagram.map f ≫ s.ι.app i := by
          rw [hs]
        _ = (F.ι.app i ≫ inv (F.ι.app a) ≫ F.diagram.map f) ≫ s.ι.app i := by
          simp only [Category.assoc]
        _ = s.ι.app i := by rw [hret, Category.id_comp]
  uniq s m hm := by
    apply (cancel_epi (F.ι.app a)).1
    change F.ι.app a ≫ m = F.ι.app a ≫ inv (F.ι.app a) ≫ s.ι.app a
    rw [← Category.assoc, IsIso.hom_inv_id, Category.id_comp]
    exact hm a

/-- **Independence of the chosen full step.** Full steps at $a$ and $b$
produce the same universal map from the original target.

Source: derived here. -/
theorem linearFullStepCoconeIsColimit_desc_eq (b : I) [IsIso (F.ι.app b)]
    (s : Cocone F.diagram) :
    (linearFullStepCoconeIsColimit F a).desc s =
      (linearFullStepCoconeIsColimit F b).desc s := by
  apply (linearFullStepCoconeIsColimit F a).hom_ext
  intro i
  rw [(linearFullStepCoconeIsColimit F a).fac,
    (linearFullStepCoconeIsColimit F b).fac]

/-- **Colimit map of a filtered morphism.** The universal map induced by
$f:F\to G$ is its original underlying map $F.X\to G.X$.

Source: derived here. -/
theorem linearFullStepCocone_filteredMap_desc {A B : FilteredObject C I}
    (f : A ⟶ B) (a : I) [IsIso (A.filtration.ι.app a)] :
    (linearFullStepCoconeIsColimit A.filtration a).desc
        { pt := B.X, ι := f.natTrans ≫ B.filtration.ι } = f.hom := by
  apply (cancel_epi (A.filtration.ι.app a)).1
  rw [(linearFullStepCoconeIsColimit A.filtration a).fac]
  exact f.comm a

end CategoryTheory.Filtration
