/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Triangulated.TStructure.ETrunc

/-!
# The negative truncation tower and its comparison cone

The inverse sequence with term τ≥−n X is obtained by restricting the extended
truncation functor to the negative natural-number indices. Its canonical cone
has vertex X and legs given by the truncation projections.
-/

@[expose] public noncomputable section

namespace CategoryTheory

open Limits

/-- Negative integer indices define a functor from the inverse natural-number order. -/
def negativeTruncationIndex : ℕᵒᵖ ⥤ EInt where
  obj n := ((-(n.unop : ℤ)) : EInt)
  map {n m} f := homOfLE (by
    have h : (m.unop : ℤ) ≤ (n.unop : ℤ) := Int.ofNat_le.mpr (leOfHom f.unop)
    simpa only [WithBotTop.coe_le_coe] using neg_le_neg h)
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

namespace Triangulated.TStructure

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
  [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  (t : TStructure C)

/-- Restriction of extended lower truncation gives the inverse truncation tower,
functorially in its input object. -/
def negativeTruncationTower : C ⥤ (ℕᵒᵖ ⥤ C) :=
  t.eTruncGE.flip ⋙ (Functor.whiskeringLeft ℕᵒᵖ EInt C).obj negativeTruncationIndex

/-- The term at n is the lower truncation in degree −n. -/
theorem negativeTruncationTower_obj (X : C) (n : ℕᵒᵖ) :
    (t.negativeTruncationTower.obj X).obj n = (t.truncGE (-(n.unop : ℤ))).obj X := rfl

/-- The transition is the canonical natural transformation between lower truncations. -/
theorem negativeTruncationTower_transition (X : C) {n m : ℕᵒᵖ} (f : n ⟶ m) :
    (t.negativeTruncationTower.obj X).map f =
      (t.natTransTruncGEOfLE (-(n.unop : ℤ)) (-(m.unop : ℤ))
        (neg_le_neg (Int.ofNat_le.mpr (leOfHom f.unop)))).app X := rfl

/-- A morphism between input objects acts by its lower truncation at each term. -/
theorem negativeTruncationTower_map_app {X Y : C} (f : X ⟶ Y) (n : ℕᵒᵖ) :
    (t.negativeTruncationTower.map f).app n =
      (t.truncGE (-(n.unop : ℤ))).map f := rfl

/-- The truncation projections form a cone with the input object as vertex. -/
def negativeTruncationCone (X : C) : Cone (t.negativeTruncationTower.obj X) where
  pt := X
  π :=
    { app := fun n => (t.truncGEπ (-(n.unop : ℤ))).app X
      naturality := by
        intro n m f
        change 𝟙 X ≫ (t.truncGEπ (-(m.unop : ℤ))).app X =
          (t.truncGEπ (-(n.unop : ℤ))).app X ≫
            (t.natTransTruncGEOfLE (-(n.unop : ℤ)) (-(m.unop : ℤ))
              (neg_le_neg (Int.ofNat_le.mpr (leOfHom f.unop)))).app X
        rw [Category.id_comp]
        exact (t.π_natTransTruncGEOfLE_app _ _ _ X).symm }

/-- The comparison cone commutes with morphisms of input objects. -/
theorem negativeTruncationCone_naturality {X Y : C} (f : X ⟶ Y) (n : ℕᵒᵖ) :
    f ≫ (t.negativeTruncationCone Y).π.app n =
      (t.negativeTruncationCone X).π.app n ≫ (t.negativeTruncationTower.map f).app n :=
  (t.truncGEπ (-(n.unop : ℤ))).naturality f

end Triangulated.TStructure

end CategoryTheory
