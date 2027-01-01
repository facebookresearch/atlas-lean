/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.FiberedCategory.FiberedDescent

/-!
# Tests for descent data of a fibered category

For a fibered functor, pulling back an identity gives an identity, comparing a double pullback
with itself gives the identity, the canonical functor sends an object to its descent datum, the
descent datum of an object is effective, and the presheaf of morphisms takes its expected value at
the identity of the base object.
-/

namespace MathlibExtTest.CategoryTheory.FiberedDescent

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open _root_.MathlibExt.CategoryTheory.FiberedDescent

variable {𝒞 : Type*} [Category 𝒞] {𝒳 : Type*} [Category 𝒳] (p : 𝒳 ⥤ 𝒞) [p.IsFibered]

-- Pulling back the identity of an object of a fiber gives the identity.
example {U V : 𝒞} (g : V ⟶ U) (x : p.Fiber U) : pbHom p g (𝟙 x) = 𝟙 _ :=
  pbHom_id p g x

-- Comparing a double pullback with itself gives the identity.
example {U V W : 𝒞} (g : W ⟶ V) (f : V ⟶ U) (x : p.Fiber U) : cmp p g f g f rfl x = 𝟙 _ :=
  cmp_self p g f x

-- The presheaf of morphisms between pullbacks, at the identity of the base object.
example {U : 𝒞} (x y : p.Fiber U) :
    (isomPresheaf p x y).obj (Opposite.op (Over.mk (𝟙 U))) = (pb p (𝟙 U) x ⟶ pb p (𝟙 U) y) :=
  rfl

variable [HasPullbacks 𝒞] {U : 𝒞} {ι : Type*} {X : ι → 𝒞} (f : ∀ i, X i ⟶ U)

-- The canonical functor sends an object of the fiber over `U` to its descent datum.
example (x : p.Fiber U) : (toDescentDatum p f).obj x = canonicalDescentDatum p x :=
  rfl

-- The descent datum of an object of the fiber over `U` is effective.
example (x : p.Fiber U) : (canonicalDescentDatum p x : DescentDatum p f).IsEffective :=
  ⟨x, ⟨Iso.refl _⟩⟩

end MathlibExtTest.CategoryTheory.FiberedDescent
