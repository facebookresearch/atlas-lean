/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.Monad.LeftExactModality

/-!
# Tests of pointed factorization and left-exact modalities

The first tests use only an arbitrary natural unit and an invertible target unit. Source
coherence is added only for uniqueness; no image-unit or finite-limit hypothesis is present.
The later tests exercise both presentations of a left-exact modality and the exact primitive maps.
-/

noncomputable section

open CategoryTheory Limits

universe v u w

namespace CategoryTheory.LeftExactModalityTests

section Pointed

variable {C : Type u} [Category.{v} C] (F : C ⥤ C) (η : 𝟭 C ⟶ F)

example {X Y : C} [IsIso (η.app Y)] (f : X ⟶ Y) :
    η.app X ≫ PointedEndofunctor.factor F η f = f :=
  PointedEndofunctor.unit_factor F η f

example {P X Y : C} [IsIso (η.app Y)] (p : P ⟶ X) (f : X ⟶ Y) :
    PointedEndofunctor.factor F η (p ≫ f) = F.map p ≫ PointedEndofunctor.factor F η f :=
  PointedEndofunctor.factor_precomp F η p f

example {X Y Z : C} [IsIso (η.app Y)] [IsIso (η.app Z)] (f : X ⟶ Y) (g : Y ⟶ Z) :
    PointedEndofunctor.factor F η (f ≫ g) = PointedEndofunctor.factor F η f ≫ g :=
  PointedEndofunctor.factor_comp F η f g

example {X Y : C} [IsIso (η.app Y)]
    (hX : F.map (η.app X) = η.app (F.obj X)) (g : F.obj X ⟶ Y) :
    (PointedEndofunctor.homEquiv F η hX).symm (η.app X ≫ g) = g :=
  (PointedEndofunctor.homEquiv F η hX).symm_apply_apply g

-- The exact hypotheses remain source-local for every member of an arbitrary parameter family.
example {I : Type w} (X Y : I → C) (f : ∀ i, X i ⟶ Y i)
    [∀ i, IsIso (η.app (Y i))] :
    ∀ i, η.app (X i) ≫ PointedEndofunctor.factor F η (f i) = f i :=
  fun i ↦ PointedEndofunctor.unit_factor F η (f i)

end Pointed

section Modality

variable {C : Type u} [Category.{v} C] (M : LeftExactModality C)

example : M.toMonad.toFunctor = M.functor := rfl
example : M.toMonad.η = M.unit := rfl
example : IsIso M.toMonad.μ := inferInstance
example : PreservesFiniteLimits M.toMonad.toFunctor := inferInstance

example (X : C) :
    M.toMonad.μ.app X = @inv C _ _ _ (M.unit.app (M.functor.obj X))
      (M.unit_functor_isIso X) := rfl

example (X : C) :
    M.unit.app (M.functor.obj X) ≫ M.toMonad.μ.app X = 𝟙 (M.functor.obj X) :=
  M.toMonad.left_unit X

example (X : C) :
    M.functor.map (M.unit.app X) ≫ M.toMonad.μ.app X = 𝟙 (M.functor.obj X) :=
  M.toMonad.right_unit X

example {X Y : C} [IsIso (M.unit.app Y)] (f : X ⟶ Y) :
    M.unit.app X ≫ M.homEquiv.symm f = f :=
  M.unit_factor f

example {X Y : C} [IsIso (M.unit.app Y)] (g : M.functor.obj X ⟶ Y) :
    M.homEquiv.symm (M.unit.app X ≫ g) = g :=
  M.homEquiv.symm_apply_apply g

example : LeftExactModality.ofIdempotentMonad M.toMonad = M :=
  M.ofIdempotentMonad_toMonad

example (T : Monad C) [IsIso T.μ] [PreservesFiniteLimits T.toFunctor] (X : C) :
    (LeftExactModality.monadPresentationIso T).hom.app X = 𝟙 (T.obj X) := rfl

example (T : Monad C) [IsIso T.μ] [PreservesFiniteLimits T.toFunctor] (X : C) :
    (LeftExactModality.monadPresentationIso T).inv.app X = 𝟙 (T.obj X) := rfl

-- The round trip retains multiplication, rather than only an isomorphic carrier functor.
example (T : Monad C) [IsIso T.μ] [PreservesFiniteLimits T.toFunctor] (X : C) :
    (LeftExactModality.ofIdempotentMonad T).toMonad.μ.app X = T.μ.app X := by
  have h := (LeftExactModality.monadPresentationIso T).hom.app_μ X
  change (LeftExactModality.ofIdempotentMonad T).toMonad.μ.app X ≫ 𝟙 _ =
    (T.map (𝟙 _) ≫ 𝟙 _) ≫ T.μ.app X at h
  simpa only [Functor.map_id, Category.id_comp, Category.comp_id] using h

end Modality

section Identity

variable (C : Type u) [Category.{v} C]

-- No existence of finite limits is needed to state preservation of those that exist.
def identityModality : LeftExactModality C where
  functor := 𝟭 C
  unit := 𝟙 _
  map_unit _X := rfl
  unit_functor_isIso _X := inferInstance
  preservesFiniteLimits := inferInstance

instance identityUnitIsIso (X : C) : IsIso ((identityModality C).unit.app X) := by
  change IsIso (𝟙 X)
  infer_instance

example {X Y : C} (f : X ⟶ Y) :
    (identityModality C).factor f = f := by
  change f ≫ inv (𝟙 Y) = f
  simp

example {X Y : C} (f : X ⟶ Y) :
    (identityModality C).homEquiv f = f := by
  change 𝟙 X ≫ f = f
  exact Category.id_comp f

end Identity

end CategoryTheory.LeftExactModalityTests
