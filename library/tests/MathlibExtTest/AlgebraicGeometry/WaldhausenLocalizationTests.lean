/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.WaldhausenLocalization

/-!
# Tests for localization of the S-construction of an abelian category

For the identity functor, the homotopy fibre of the identity of the S-construction has the homotopy
type of the S-construction of the zero objects. For a constant functor at a zero object, the
homotopy fibre has the homotopy type of the S-construction of all objects.
-/

open CategoryTheory Limits MathlibExt.ArtinRees MathlibExt.AlgebraicGeometry.WaldhausenExactFlags
open scoped ZeroObject

universe v u

variable (C : Type u) [Category.{v} C] [Abelian C]

/-- The objects killed by the identity functor are the zero objects. -/
example : killed (⊤ : ObjectProperty C) (𝟭 C) = fun A => IsZero A :=
  funext fun _ => propext ⟨fun h => h.elim id And.right, .inl⟩

/-- Localization of the S-construction for the identity functor. -/
example : Nonempty (ContinuousMap.HomotopyEquiv
    (SSet.toTop.obj (diagonal (killed (⊤ : ObjectProperty C) (𝟭 C))))
    (SSet.pathFiber (SSet.toTop.map (mapDiagonal ⊤ ⊤ (𝟭 C) fun _ _ => trivial))
      (basePoint (⊤ : ObjectProperty C) trivial))) := by
  obtain ⟨e, -⟩ := exists_homotopyEquiv_pathFiber (⊤ : ObjectProperty C) (⊤ : ObjectProperty C)
    (𝟭 C) (fun _ _ => trivial) trivial
    { zero := fun _ _ => trivial
      iso := fun _ _ => trivial
      kernel := fun _ _ _ => trivial
      cokernel := fun _ _ _ => trivial
      biprod := fun _ _ => trivial
      lift_obj := fun V _ => ⟨V, trivial, ⟨Iso.refl _⟩⟩
      lift_hom := fun {A _} _ _ φ =>
        ⟨A, 𝟙 A, φ, trivial, inferInstance, inferInstance, (Category.id_comp φ).symm⟩
      avoid := fun {_ N} k _ _ _ hK =>
        ⟨N, 𝟙 N, trivial, inferInstance, inferInstance, hK.of_mono (pullback.snd (𝟙 N) k)⟩ }
  exact ⟨e⟩

/-- A constant functor at a zero object is additive. -/
local instance additive_const_zero : ((Functor.const C).obj (0 : C)).Additive where
  map_add := (isZero_zero C).eq_of_src _ _

/-- A constant functor at a zero object is left exact. -/
local instance preservesFiniteLimits_const_zero :
    PreservesFiniteLimits ((Functor.const C).obj (0 : C)) where
  preservesFiniteLimits _ _ _ :=
    ⟨⟨fun _ => ⟨{ lift := fun _ => 0
                  fac := fun _ _ => (isZero_zero C).eq_of_tgt _ _
                  uniq := fun _ _ _ => (isZero_zero C).eq_of_tgt _ _ }⟩⟩⟩

/-- A constant functor at a zero object is right exact. -/
local instance preservesFiniteColimits_const_zero :
    PreservesFiniteColimits ((Functor.const C).obj (0 : C)) where
  preservesFiniteColimits _ _ _ :=
    ⟨⟨fun _ => ⟨{ desc := fun _ => 0
                  fac := fun _ _ => (isZero_zero C).eq_of_src _ _
                  uniq := fun _ _ _ => (isZero_zero C).eq_of_src _ _ }⟩⟩⟩

/-- Localization of the S-construction for a constant functor at a zero object, which kills all
objects. -/
example : Nonempty (ContinuousMap.HomotopyEquiv
    (SSet.toTop.obj (diagonal (⊤ : ObjectProperty C)))
    (SSet.pathFiber (SSet.toTop.map (mapDiagonal ⊤ (fun A : C => IsZero A)
      ((Functor.const C).obj (0 : C)) fun _ _ => isZero_zero C))
      (basePoint (fun A : C => IsZero A) (isZero_zero C)))) := by
  have h : killed (⊤ : ObjectProperty C) ((Functor.const C).obj (0 : C)) = ⊤ :=
    funext fun _ => propext ⟨fun _ => trivial, fun _ => .inr ⟨trivial, isZero_zero C⟩⟩
  obtain ⟨e, -⟩ := exists_homotopyEquiv_pathFiber (⊤ : ObjectProperty C) (fun A : C => IsZero A)
    ((Functor.const C).obj (0 : C)) (fun _ _ => isZero_zero C) (isZero_zero C)
    { zero := fun _ _ => trivial
      iso := fun _ _ => trivial
      kernel := fun _ _ _ => trivial
      cokernel := fun _ _ _ => trivial
      biprod := fun _ _ => trivial
      lift_obj := fun _ hV => ⟨0, trivial, ⟨(isZero_zero C).iso hV⟩⟩
      lift_hom := fun {A B} _ _ _ => ⟨A, 𝟙 A, (0 : A ⟶ B), trivial, inferInstance, inferInstance,
        (isZero_zero C).eq_of_src _ _⟩
      avoid := fun {_ N} k _ _ _ _ => ⟨0, (0 : 0 ⟶ N), trivial, inferInstance, inferInstance,
        (isZero_zero C).of_mono (pullback.fst (0 : 0 ⟶ N) k)⟩ }
  rw [h] at e
  exact ⟨e⟩

/-- The diagonal of the S-construction has the homotopy type of the simplicial set of exact
flags. -/
example : SSet.RealizationEquiv (rowMap (P := (⊤ : ObjectProperty C)) fun _ _ => trivial) :=
  realizationEquiv_rowMap _
