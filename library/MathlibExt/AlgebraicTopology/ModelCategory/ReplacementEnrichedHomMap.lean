/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.ModelCategory.ReplacementData
public import MathlibExt.CategoryTheory.Enriched.BivariantHomChange

/-!
# Enriched Hom maps induced by chosen replacement maps

The natural maps `q : Q ⟶ 𝟭 C` and `r : 𝟭 C ⟶ R` induce a morphism of
the entire Hom objects, from `X ⟶[V] Y` to `Q.obj X ⟶[V] R.obj Y`.
Its tensor-unit component is the ordinary word `q_X ≫ h ≫ r_Y`.
The full natural transformation is `BivariantHomChange.change q r (𝟭 V)`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

universe uV vV uC vC

open CategoryTheory MonoidalCategory Opposite

namespace HomotopicalAlgebra.ReplacementEnrichedHomMap

variable {V : Type uV} [Category.{vV} V] [MonoidalCategory V]
  {C : Type uC} [Category.{vC} C] [EnrichedOrdinaryCategory V C]

/-- Precomposition acts on a tensor-unit generalized element by ordinary composition. -/
theorem element_whiskerRight {X X' Y : C} (f : X ⟶ X') (h : X' ⟶ Y) :
    eHomEquiv V h ≫ eHomWhiskerRight V f Y = eHomEquiv V (f ≫ h) := by
  rw [eHomEquiv_comp]
  dsimp only [eHomWhiskerRight]
  rw [leftUnitor_inv_comp_tensorHom_assoc]

/-- Postcomposition acts on a tensor-unit generalized element by ordinary composition. -/
theorem element_whiskerLeft {X Y Y' : C} (h : X ⟶ Y) (g : Y ⟶ Y') :
    eHomEquiv V h ≫ eHomWhiskerLeft V X g = eHomEquiv V (h ≫ g) := by
  rw [eHomEquiv_comp]
  dsimp only [eHomWhiskerLeft]
  rw [← rightUnitor_inv_comp_tensorHom_assoc, ← unitors_inv_equal]

variable {Q R : C ⥤ C} (q : Q ⟶ 𝟭 C) (r : 𝟭 C ⟶ R)

/-- The full V-morphism induced by the two chosen natural replacement maps. -/
def homMap (X Y : C) : (X ⟶[V] Y) ⟶ (Q.obj X ⟶[V] R.obj Y) :=
  Enriched.BivariantHomChange.component q r X Y

/-- The tensor-unit component is exactly the ordinary q/Hom/r word. -/
theorem homMap_element {X Y : C} (h : X ⟶ Y) :
    eHomEquiv V h ≫ homMap q r X Y = eHomEquiv V (q.app X ≫ h ≫ r.app Y) := by
  change eHomEquiv V h ≫ eHomWhiskerRight V (q.app X) Y ≫
      eHomWhiskerLeft V (Q.obj X) (r.app Y) = _
  rw [← Category.assoc, element_whiskerRight, element_whiskerLeft]
  simp only [Category.assoc]

end HomotopicalAlgebra.ReplacementEnrichedHomMap
