/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.KTheory.Waldhausen.K0.WaldhausenExactFunctor

/-! # Additivity of the maps on Waldhausen K₀

A pointwise cofibration sequence of Waldhausen-exact functors induces an
additive relation between their maps on K₀.
-/

@[expose] public section

open CategoryTheory Limits

namespace WaldhausenKTheory

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [HasZeroObject C] [WaldhausenCategoryWithoutGluing C]
variable {D : Type u₂} [Category.{v₂} D] [HasZeroObject D] [WaldhausenCategoryWithoutGluing D]

/-- The map on Waldhausen K₀ of the middle functor of a pointwise cofibration
sequence is the sum of the maps of the outer functors. -/
theorem K0.mapOfWaldhausenExact_additivity {F G H : C ⥤ D}
    (hF : F.IsWaldhausenExact) (hG : G.IsWaldhausenExact) (hH : H.IsWaldhausenExact)
    (i : F ⟶ G) (p : G ⟶ H) (h : ∀ X, IsCofibrationSequence (i.app X) (p.app X)) :
    K0.mapOfWaldhausenExact G hG =
      K0.mapOfWaldhausenExact F hF + K0.mapOfWaldhausenExact H hH := by
  apply K0.hom_ext
  intro X
  simpa only [AddMonoidHom.add_apply, K0.mapOfWaldhausenExact_mk] using
    K0.mk_eq_of_cofibrationSequence (h X)

end WaldhausenKTheory
