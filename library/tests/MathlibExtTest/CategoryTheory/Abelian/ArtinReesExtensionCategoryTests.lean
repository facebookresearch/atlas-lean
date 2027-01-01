/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Abelian.ArtinReesExtensionCategory

/-!
# Tests for the Artin–Rees condition and the category of extensions

The identity functor satisfies `IsArtinReesLocalization` for all objects of its source and target,
and it kills only the zero objects. A constant functor at a zero object satisfies this condition for
all objects of its source and the zero objects of its target, and it kills all objects; it does not
satisfy it for all objects of its source and target if there is a nonzero object.
-/

open CategoryTheory Limits MathlibExt.ArtinRees
open scoped ZeroObject

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The identity functor satisfies `IsArtinReesLocalization` for all objects of its source and
target. -/
theorem isArtinReesLocalization_id :
    IsArtinReesLocalization (⊤ : ObjectProperty C) (⊤ : ObjectProperty C) (𝟭 C) where
  zero _ _ := trivial
  iso _ _ := trivial
  kernel _ _ _ := trivial
  cokernel _ _ _ := trivial
  biprod _ _ := trivial
  lift_obj V _ := ⟨V, trivial, ⟨Iso.refl _⟩⟩
  lift_hom {A _} _ _ φ :=
    ⟨A, 𝟙 A, φ, trivial, inferInstance, inferInstance, (Category.id_comp φ).symm⟩
  avoid {_ N} k _ _ _ hK :=
    ⟨N, 𝟙 N, trivial, inferInstance, inferInstance, hK.of_mono (pullback.snd (𝟙 N) k)⟩

/-- The identity functor kills only the zero objects. -/
example (A : C) : killed (⊤ : ObjectProperty C) (𝟭 C) A ↔ IsZero A :=
  ⟨fun h => h.elim id And.right, .inl⟩

/-- A constant functor at a zero object satisfies `IsArtinReesLocalization` for all objects of its
source and the zero objects of its target. -/
theorem isArtinReesLocalization_const_zero : IsArtinReesLocalization (⊤ : ObjectProperty C)
    (fun A : C => IsZero A) ((Functor.const C).obj (0 : C)) where
  zero _ _ := trivial
  iso _ _ := trivial
  kernel _ _ _ := trivial
  cokernel _ _ _ := trivial
  biprod _ _ := trivial
  lift_obj _ hV := ⟨0, trivial, ⟨(isZero_zero C).iso hV⟩⟩
  lift_hom {A B} _ _ _ :=
    ⟨A, 𝟙 A, (0 : A ⟶ B), trivial, inferInstance, inferInstance, (isZero_zero C).eq_of_src _ _⟩
  avoid {_ N} k _ _ _ _ := ⟨0, (0 : 0 ⟶ N), trivial, inferInstance, inferInstance,
    (isZero_zero C).of_mono (pullback.fst (0 : 0 ⟶ N) k)⟩

/-- A constant functor at a zero object kills all objects. -/
example (A : C) : killed (⊤ : ObjectProperty C) ((Functor.const C).obj (0 : C)) A :=
  .inr ⟨trivial, isZero_zero C⟩

/-- A constant functor at a zero object does not satisfy `IsArtinReesLocalization` for all objects
of its source and target if there is a nonzero object. -/
example (V : C) (hV : ¬ IsZero V) : ¬ IsArtinReesLocalization (⊤ : ObjectProperty C)
    (⊤ : ObjectProperty C) ((Functor.const C).obj (0 : C)) := fun h => by
  obtain ⟨A, -, ⟨e⟩⟩ := h.lift_obj V trivial
  exact hV ((isZero_zero C).of_iso e.symm)

/-- The extensions of a subobject with a fixed image form a cofiltered category. -/
example {T U : C} (v : T ⟶ U) [Mono v] :
    IsCofiltered (ObjectExtension (⊤ : ObjectProperty C) (𝟭 C) (T := T) v) :=
  ObjectExtension.isCofiltered isArtinReesLocalization_id trivial trivial

/-- The image of the inclusion of an extension is the given monomorphism. -/
example {T U : C} (v : T ⟶ U) (E : ObjectExtension (⊤ : ObjectProperty C) (𝟭 C) (T := T) v) :
    E.inc ≫ E.iso.hom = v :=
  E.fac
