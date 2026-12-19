/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.Comma.Over.MonoEpi
import Mathlib.CategoryTheory.Adhesive.Basic
import Mathlib.CategoryTheory.Comma.Over.Pullback
import Mathlib.CategoryTheory.Limits.Types.Pushouts

/-!
# Clients of postcomposition along monomorphisms and balanced slices

Fullness of `Over.map f` needs the monomorphism: postcomposition with the map `Bool ⟶ Unit` of
types is not full. For a monomorphism, the unit of `Over.map f ⊣ Over.pullback f` is invertible.
Slices of types are balanced, so faithful functors out of them reflect isomorphisms.
-/

set_option autoImplicit false

open CategoryTheory Limits

universe v u

namespace MathlibExtTest.CategoryTheory.Comma.Over.MonoEpiTests

variable {C : Type u} [Category.{v} C]

example {X Y : C} (f : X ⟶ Y) : (Over.map f).Faithful := Over.map_faithful f

example {X Y : C} (f : X ⟶ Y) [Mono f] : (Over.map f).Full := Over.map_full_of_mono f

-- The preimage of a slice morphism under `Over.map f` has the same underlying morphism.
example {X Y : C} (f : X ⟶ Y) [Mono f] {U V : Over X}
    (k : (Over.map f).obj U ⟶ (Over.map f).obj V) : ((Over.map f).preimage k).left = k.left :=
  congrArg CommaMorphism.left ((Over.map f).map_preimage k)

example {X Y : C} (f : X ⟶ Y) [Mono f] [HasPullbacksAlong f] :
    IsIso (Over.mapPullbackAdj f).unit :=
  inferInstance

-- Without a monomorphism, postcomposition is not full.
example : ¬ (Over.map (↾(fun _ : Bool => ()) : Bool ⟶ Unit)).Full := by
  intro hfull
  let U : Over (Bool : Type) := Over.mk (↾(fun _ : Unit => true))
  let V : Over (Bool : Type) := Over.mk (↾(fun _ : Unit => false))
  let k : (Over.map (↾(fun _ : Bool => ()) : Bool ⟶ Unit)).obj U ⟶
      (Over.map (↾(fun _ : Bool => ()) : Bool ⟶ Unit)).obj V :=
    Over.homMk (𝟙 _) rfl
  obtain ⟨g, -⟩ := hfull.map_surjective k
  have h := types_congr_hom (Over.w g) ()
  change false = true at h
  exact Bool.false_ne_true h

example (X : C) : (Over.forget X).PreservesMonomorphisms := Over.forget_preservesMonomorphisms X

-- No pullbacks are needed for the forgetful functor to preserve monomorphisms.
example {X : C} {U V : Over X} (k : U ⟶ V) [Mono k] : Mono ((Over.forget X).map k) :=
  inferInstance

example [HasPushouts C] [Balanced C] (X : C) : Balanced (Over X) := Over.balanced X

example (X : Type u) : Balanced (Over X) := inferInstance

example {D : Type*} [Category D] (X : Type u) (F : Over X ⥤ D) [F.Faithful] :
    F.ReflectsIsomorphisms :=
  inferInstance

end MathlibExtTest.CategoryTheory.Comma.Over.MonoEpiTests
