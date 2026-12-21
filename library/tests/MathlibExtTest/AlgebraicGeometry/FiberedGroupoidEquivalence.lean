/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.FiberedGroupoidEquivalence

/-! # Tests for fiberwise equivalences and restriction of sections -/

open CategoryTheory

universe v u v₁ u₁ v₂ u₂

variable {C : Type u} [Category.{v} C] {X : BasedCategory.{v₁, u₁} C}
  {Y : BasedCategory.{v₂, u₂} C} (F : X ⥤ᵇ Y)

-- Both objects and vertical arrows map by the original functor.
example (U : C) (x : X.p.Fiber U) : ((F.onFiber U).obj x).val = F.obj x.val := rfl

example (U : C) {x y : X.p.Fiber U} (g : x ⟶ y) :
    ((F.onFiber U).map g).val = F.map g.val := rfl

example : (BasedFunctor.id X).IsEquivalenceOver :=
  ⟨BasedFunctor.id X, ⟨Iso.refl _⟩, ⟨Iso.refl _⟩⟩

-- Check the domain of restriction and its value at an arbitrary arrow of the sieve.
example {U V : C} (R : Sieve U) (g : V ⟶ U) (hg : R g)
    (s : BasedCategory.ofFunctor (Over.forget U) ⥤ᵇ X) :
    ((R.basedInclusion.precompOver X).obj s).obj (R.arrows.categoryMk g hg) =
      s.obj (Over.mk g) := rfl

-- No restriction to nonempty covering sieves.
example (J : GrothendieckTopology C) (h : X.IsStackInGroupoids J) (U : C)
    (hU : (⊥ : Sieve U) ∈ J U) : ((⊥ : Sieve U).basedInclusion.precompOver X).IsEquivalence :=
  h.2.2 U ⊥ hU

-- Use both criteria together, allowing the total categories to have different universes.
example [X.p.IsFibered] [Y.p.IsFibered] (hX : ∀ U, IsGroupoid (X.p.Fiber U))
    (hY : ∀ U, IsGroupoid (Y.p.Fiber U)) (hF : ∀ U, (F.onFiber U).IsEquivalence)
    (J : GrothendieckTopology C) : X.IsStackInGroupoids J ↔ Y.IsStackInGroupoids J :=
  ((F.isEquivalenceOver_iff_onFiber hX hY).mpr hF).isStackInGroupoids_iff hX hY J
