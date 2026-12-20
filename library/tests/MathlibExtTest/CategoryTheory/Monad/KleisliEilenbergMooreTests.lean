/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.Monad.KleisliEilenbergMoore
import Mathlib.CategoryTheory.Monad.Types
import Mathlib.CategoryTheory.Equivalence

/-!
Consumers of the free-algebra embedding: independent universes, inverse on hom sets,
composition of effectful arrows, and passage to the essential image.
-/

open CategoryTheory

universe v u

noncomputable section

namespace CategoryTheory.Monad

section ArbitraryCategory

variable {C : Type u} [Category.{v} C] (T : Monad C)

-- No limit, closedness, idempotence, or algebraic model is assumed.
example : (kleisliToFreeAlgebra T).Full := inferInstance
example : (kleisliToFreeAlgebra T).Faithful := inferInstance

-- The inverse formula is the unit followed by the underlying algebra map.
example (X Y : C) (f : T.free.obj X ⟶ T.free.obj Y) :
    (kleisliToFreeAlgebra T).map
      (show Kleisli.mk T X ⟶ Kleisli.mk T Y from ⟨T.η.app X ≫ f.f⟩) = f := by
  rw [kleisliToFreeAlgebra_map_eq_homEquiv]
  change (T.adj.homEquiv X (T.free.obj Y)).symm (T.η.app X ≫ f.f) = f
  have h : (T.adj.homEquiv X (T.free.obj Y)) f = T.η.app X ≫ f.f := by
    rw [Monad.adj, Adjunction.mkOfHomEquiv_homEquiv]
    rfl
  exact (congrArg (T.adj.homEquiv X (T.free.obj Y)).symm h).symm.trans
    ((T.adj.homEquiv X (T.free.obj Y)).symm_apply_apply f)

-- The standard essential-image construction supplies the free-algebra equivalence.
example : Kleisli T ≌ (kleisliToFreeAlgebra T).EssImageSubcategory := by
  letI : (kleisliToFreeAlgebra T).toEssImage.IsEquivalence := {}
  exact (kleisliToFreeAlgebra T).toEssImage.asEquivalence

end ArbitraryCategory

section OptionMonad

-- Option has effectful arrows and is not an idempotent monad.
private def fail : Kleisli.mk (ofTypeMonad Option) PUnit ⟶
    Kleisli.mk (ofTypeMonad Option) Bool :=
  ⟨↾(fun _ => none)⟩

private def flip : Kleisli.mk (ofTypeMonad Option) Bool ⟶
    Kleisli.mk (ofTypeMonad Option) Bool :=
  ⟨↾(fun b => some (!b))⟩

-- The named full/faithful instances recover the effectful arrow, not just its object.
example :
    ((kleisliToFreeAlgebra (ofTypeMonad Option)).preimage
      ((kleisliToFreeAlgebra (ofTypeMonad Option)).map fail)).of PUnit.unit = none := by
  let : (kleisliToFreeAlgebra (ofTypeMonad Option)).Full :=
    kleisliToFreeAlgebra_full (ofTypeMonad Option)
  let : (kleisliToFreeAlgebra (ofTypeMonad Option)).Faithful :=
    kleisliToFreeAlgebra_faithful (ofTypeMonad Option)
  rw [Functor.preimage_map]
  rfl

example :
    ((kleisliToFreeAlgebra (ofTypeMonad Option)).preimage
      ((kleisliToFreeAlgebra (ofTypeMonad Option)).map flip)).of true = some false := by
  let : (kleisliToFreeAlgebra (ofTypeMonad Option)).Full :=
    kleisliToFreeAlgebra_full (ofTypeMonad Option)
  let : (kleisliToFreeAlgebra (ofTypeMonad Option)).Faithful :=
    kleisliToFreeAlgebra_faithful (ofTypeMonad Option)
  rw [Functor.preimage_map]
  rfl

-- The forgetful comparison exposes that failure collapses two distinct Option inputs.
example : ¬ Function.Injective
    ((Kleisli.Adjunction.fromKleisli (ofTypeMonad Option)).map fail) := by
  rw [← kleisliToFreeAlgebra_comp_forget]
  intro injective
  have impossible := injective (a₁ := some PUnit.unit) (a₂ := none) rfl
  cases impossible

example : (Kleisli.Adjunction.fromKleisli (ofTypeMonad Option)).map (flip ≫ flip)
    (some true) = some true := rfl

example : ((kleisliToFreeAlgebra (ofTypeMonad Option)).map fail).f (some PUnit.unit) =
    none := rfl

example : ((kleisliToFreeAlgebra (ofTypeMonad Option)).map flip).f (some true) =
    some false := rfl

example : ((kleisliToFreeAlgebra (ofTypeMonad Option)).map flip).f none = none := rfl

-- Composition follows Kleisli substitution, including failure.
example : ((kleisliToFreeAlgebra (ofTypeMonad Option)).map (fail ≫ flip)).f
    (some PUnit.unit) = none := rfl

example : ((kleisliToFreeAlgebra (ofTypeMonad Option)).map (flip ≫ flip)).f
    (some true) = some true := rfl

example : (kleisliToFreeAlgebra (ofTypeMonad Option)).map (flip ≫ flip) =
    (kleisliToFreeAlgebra (ofTypeMonad Option)).map flip ≫
      (kleisliToFreeAlgebra (ofTypeMonad Option)).map flip :=
  (kleisliToFreeAlgebra (ofTypeMonad Option)).map_comp flip flip

end OptionMonad

end CategoryTheory.Monad
