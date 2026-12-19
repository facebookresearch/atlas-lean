/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.LocallyCartesianClosed.OfClosedOver

/-!
# Consumers of dependent products from one slice exponential

The ambient category has no global pullback or closure hypothesis. Only the one slice object
is closed, and both the pullback functor and the Cartesian structure of its target slice are
arbitrary choices. The tests use the dependent adjunction's inverse and triangle identities.
-/

noncomputable section

open CategoryTheory

universe v u

namespace MathlibExtTest.CategoryTheory.LocallyCartesianClosed.OfClosedOverTests

variable {C : Type u} [Category.{v} C] {A B : C} (f : A ⟶ B)
variable [pb : ChosenPullbacksAlong f] [CartesianMonoidalCategory (Over B)]
variable [Closed (Over.mk f)]
variable [ChosenPullbacksAlong (curryRightUnitorHom (Over.mk f))]

example (S : Over B) (E : Over A) :
    ((ChosenPullbacksAlong.pullback (self := pb) f).obj S ⟶ E) ≃
      (S ⟶ (ExponentiableMorphism.ofClosedOver f).pushforward.obj E) :=
  (ExponentiableMorphism.ofClosedOver f).pullbackPushforwardAdj.homEquiv S E

-- The comparison uses the caller's pullback and has a genuine inverse.
example (S : Over B) :
    (toOverIteratedSliceForwardIsoChosenPullback f).hom.app S ≫
      (toOverIteratedSliceForwardIsoChosenPullback f).inv.app S = 𝟙 _ :=
  (toOverIteratedSliceForwardIsoChosenPullback f).hom_inv_id_app S

example (S : Over B) :
    (toOverIteratedSliceForwardIsoChosenPullback f).inv.app S ≫
      (toOverIteratedSliceForwardIsoChosenPullback f).hom.app S = 𝟙 _ :=
  (toOverIteratedSliceForwardIsoChosenPullback f).inv_hom_id_app S

example {S : Over B} {E : Over A} (h : (ChosenPullbacksAlong.pullback f).obj S ⟶ E) :
    ((ExponentiableMorphism.ofClosedOver f).pullbackPushforwardAdj.homEquiv S E).symm
      ((ExponentiableMorphism.ofClosedOver f).pullbackPushforwardAdj.homEquiv S E h) = h :=
  Equiv.symm_apply_apply _ h

example {S : Over B} {E : Over A}
    (h : S ⟶ (ExponentiableMorphism.ofClosedOver f).pushforward.obj E) :
    (ExponentiableMorphism.ofClosedOver f).pullbackPushforwardAdj.homEquiv S E
      (((ExponentiableMorphism.ofClosedOver f).pullbackPushforwardAdj.homEquiv S E).symm h) = h :=
  Equiv.apply_symm_apply _ h

example (S : Over B) :
    (ChosenPullbacksAlong.pullback (self := pb) f).map
        ((ExponentiableMorphism.ofClosedOver f).pullbackPushforwardAdj.unit.app S) ≫
      (ExponentiableMorphism.ofClosedOver f).pullbackPushforwardAdj.counit.app
        ((ChosenPullbacksAlong.pullback (self := pb) f).obj S) = 𝟙 _ :=
  (ExponentiableMorphism.ofClosedOver f).pullbackPushforwardAdj.left_triangle_components S

example (E : Over A) :
    (ExponentiableMorphism.ofClosedOver f).pullbackPushforwardAdj.unit.app
        ((ExponentiableMorphism.ofClosedOver f).pushforward.obj E) ≫
      (ExponentiableMorphism.ofClosedOver f).pushforward.map
        ((ExponentiableMorphism.ofClosedOver f).pullbackPushforwardAdj.counit.app E) = 𝟙 _ :=
  (ExponentiableMorphism.ofClosedOver f).pullbackPushforwardAdj.right_triangle_components E

end MathlibExtTest.CategoryTheory.LocallyCartesianClosed.OfClosedOverTests
