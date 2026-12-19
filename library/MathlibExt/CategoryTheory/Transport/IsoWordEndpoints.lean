/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/

module

public import MathlibExt.CategoryTheory.Transport.IsoWords

@[expose] public section

/-! # Complete Iso words under explicit endpoint equalities and whole-Iso HEq -/

section

namespace CategoryTheory

universe u v

/-- Transport the entire represented Iso through both actual endpoint equalities and the given whole-Iso HEq. -/
theorem isTransportedIsoWord_of_isoHEq {C : Type u} [Category.{v} C]
    {a b a' b' : C} {E : a ≅ b} {U : a' ≅ b'} {Rs : List (IsoWordRegion C)}
    (ha : a = a') (hb : b = b') (hEU : HEq E U) (hU : IsTransportedIsoWord U Rs) :
    IsTransportedIsoWord E Rs := by
  cases ha
  cases hb
  rw [eq_of_heq hEU]
  exact hU

end CategoryTheory
