/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Category.Ring.FilteredColimitsFieldDomain
import Mathlib.Algebra.Category.Ring.Constructions
import Mathlib.Algebra.Field.Equiv
import Mathlib.Algebra.Ring.Int.Field

/-!
# Tests for filtered colimits of fields and of integral domains

* The results apply to the colimit object `colimit F` and to Mathlib's explicit filtered-colimit
  ring `CommRingCat.FilteredColimits.colimit F`.
* Over the empty category the colimit is the initial ring $\mathbb{Z}$: an integral domain, as the
  domain result says, but not a field, so the nonemptiness in the field result cannot be dropped.
-/

namespace MathlibExtTest.Algebra.Category.Ring.FilteredColimitsFieldDomain

open CategoryTheory Limits CommRingCat.FilteredColimit

universe u

variable {J : Type u} [SmallCategory J] (F : J ⥤ CommRingCat.{u})

/-- A filtered colimit of fields, as the colimit object, is a field. -/
example [IsFiltered J] (hF : ∀ j, IsField (F.obj j)) : IsField (colimit F : CommRingCat) :=
  isField_of_isColimit F hF (colimit.isColimit F)

/-- Mathlib's explicit filtered-colimit ring of a diagram of fields is a field. -/
example [IsFiltered J] (hF : ∀ j, IsField (F.obj j)) :
    IsField (CommRingCat.FilteredColimits.colimit F) :=
  isField_of_isColimit F hF (CommRingCat.FilteredColimits.colimitCoconeIsColimit F)

/-- A filtered colimit of integral domains, as the colimit object, is an integral domain. -/
example [IsFiltered J] [∀ j, IsDomain (F.obj j)] : IsDomain (colimit F : CommRingCat) :=
  isDomain_of_isColimit F (colimit.isColimit F)

/-- Over the empty category, the colimit is an integral domain. -/
example : IsDomain (colimit (Functor.empty CommRingCat.{0}) : CommRingCat) := by
  have : IsFilteredOrEmpty (Discrete PEmpty.{1}) :=
    ⟨fun X _ => X.as.elim, fun X _ _ _ => X.as.elim⟩
  have : ∀ j, IsDomain ((Functor.empty CommRingCat.{0}).obj j) := fun j => j.as.elim
  exact isDomain_of_isColimit _ (colimit.isColimit _)

/-- Over the empty category, the colimit is the initial ring `ℤ`, which is not a field. -/
example : ¬IsField (colimit (Functor.empty CommRingCat.{0}) : CommRingCat) := fun h =>
  Int.not_isField <| MulEquiv.isField h
    (CommRingCat.zIsInitial.uniqueUpToIso
      (isColimitEquivIsInitialOfIsEmpty _ _
        (colimit.isColimit _))).commRingCatIsoToRingEquiv.toMulEquiv

end MathlibExtTest.Algebra.Category.Ring.FilteredColimitsFieldDomain
