/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.LocalCategory
import Mathlib.CategoryTheory.Adjunction.FullyFaithful
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.CategoryTheory.Limits.Types.Products

/-!
# Tests for local categories

The category of types is a well-pointed local category in which every type is separated and the
one-element type is generic; isomorphisms are dense and closed in a local category, and every arrow
is closed when all units are isomorphisms; the terminal object is discrete; an object whose unit is
an isomorphism is separated; a category with finite limits whose pullback functors have right
adjoints is weakly locally cartesian closed. The tests use only the public unfolding lemmas of the
definitions.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.LocalCategory

universe v u

section General

variable {C : Type u} [Category.{v} C]

/-- Isomorphisms are dense arrows. -/
example [HasTerminal C] {B A : C} (f : B ⟶ A) [IsIso f] : IsDense f :=
  (isDense_iff f).2 ((isIso_iff_bijective _).mp inferInstance)

/-- In a local category, isomorphisms are closed arrows. -/
example [HasFiniteLimits C] [IsLocal C] {B A : C} (f : B ⟶ A) [IsIso f] : IsClosed f :=
  (isClosed_iff f).2 (IsPullback.of_horiz_isIso
    ⟨(Adjunction.ofIsLeftAdjoint (globalSections C)).unit.naturality f⟩)

/-- In a local category, the terminal object is discrete. -/
example [HasFiniteLimits C] [IsLocal C] : LocalCategory.IsDiscrete (⊤_ C) :=
  (isDiscrete_iff _).2 fun _ X _ _ _ _ =>
    ⟨terminal.from X, Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩

/-- In a local category, an object whose unit is an isomorphism is separated. -/
example [HasFiniteLimits C] [IsLocal C] (X : C) [IsIso (unit X)] : IsSeparated X :=
  (isSeparated_iff X).2 inferInstance

/-- In a local category whose units are isomorphisms, every arrow is closed. -/
example [HasFiniteLimits C] [IsLocal C] [∀ X : C, IsIso (unit X)] {B A : C} (f : B ⟶ A) :
    IsClosed f :=
  (isClosed_iff f).2 (IsPullback.of_vert_isIso
    ⟨(Adjunction.ofIsLeftAdjoint (globalSections C)).unit.naturality f⟩)

/-- If every pullback functor of a category with finite limits has a right adjoint, the category is
weakly locally cartesian closed. -/
example [HasFiniteLimits C] (h : ∀ {J I : C} (u : J ⟶ I), (Over.pullback u).IsLeftAdjoint) :
    IsWeaklyLocallyCartesianClosed C :=
  (isWeaklyLocallyCartesianClosed_iff C).2 fun _ _ _ b u =>
    haveI := h u
    ⟨(Over.pullback u).rightAdjoint.obj (Over.mk b),
      ((Adjunction.ofIsLeftAdjoint (Over.pullback u)).compYonedaIso.app (Over.mk b)).hom,
      fun _ => ((isIso_iff_bijective _).1 inferInstance).2⟩

/-- A well-pointed local category is a local category. -/
example [HasFiniteLimits C] (h : IsWellPointedLocal C) : IsLocal C :=
  ((isWellPointedLocal_iff C).1 h).1

end General

section Types

/-- The global sections of a type are its elements. -/
noncomputable def typesGlobalSectionsIso : 𝟭 (Type v) ≅ globalSections (Type v) :=
  Coyoneda.punitIso.symm ≪≫ coyoneda.mapIso Types.terminalIso.op

/-- The category of types is a local category. -/
example : IsLocal (Type v) :=
  Functor.isLeftAdjoint_of_iso typesGlobalSectionsIso

/-- The category of types is a well-pointed local category. -/
example : IsWellPointedLocal (Type v) :=
  (isWellPointedLocal_iff _).2
    ⟨Functor.isLeftAdjoint_of_iso typesGlobalSectionsIso,
      Functor.Faithful.of_iso typesGlobalSectionsIso⟩

/-- The category of types is local, through `typesGlobalSectionsIso`. -/
instance typesIsLocal : IsLocal (Type v) :=
  Functor.isLeftAdjoint_of_iso typesGlobalSectionsIso

/-- The global-sections functor of the category of types is full. -/
instance typesGlobalSectionsFull : (globalSections (Type v)).Full :=
  Functor.Full.of_iso typesGlobalSectionsIso

/-- The global-sections functor of the category of types is faithful. -/
instance typesGlobalSectionsFaithful : (globalSections (Type v)).Faithful :=
  Functor.Faithful.of_iso typesGlobalSectionsIso

/-- Every type is separated in the category of types. -/
example (X : Type v) : IsSeparated X :=
  (isSeparated_iff X).2 inferInstance

/-- The one-element type is generic in the category of types. -/
example : IsGeneric (PUnit.{v + 1} : Type v) :=
  (isGeneric_iff _).2 fun _ =>
    ⟨TypeCat.ofHom (fun _ => PUnit.unit), (isClosed_iff _).2 (IsPullback.of_vert_isIso
      ⟨(Adjunction.ofIsLeftAdjoint (globalSections (Type v))).unit.naturality _⟩)⟩

end Types
