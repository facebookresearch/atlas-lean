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

public import MathlibExt.Algebra.Category.Grp.FilteredColimitEventuallyZero
public import Mathlib.Algebra.Category.Grp.FilteredColimits

/-!
# Detecting zero in filtered colimits of additive groups

Equality with zero in a filtered colimit of additive commutative groups is
already witnessed at one later object.  The result allows the indexing
category to have a smaller morphism universe than its object universe; the
local preservation instance is obtained from `UnivLE`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe v u

namespace AddCommGrpCat

/-- An element whose image in a filtered colimit is zero becomes zero after
one transition map. -/
theorem filteredColimit_eq_zero_eventually
    {J : Type u} [Category.{v} J] [IsFiltered J] [UnivLE.{v, u}]
    (K : J ⥤ AddCommGrpCat.{u}) (j : J) (x : K.obj j)
    (hx : colimit.ι K j x = 0) :
    ∃ (k : J) (f : j ⟶ k), K.map f x = 0 := by
  let _ : PreservesFilteredColimitsOfSize.{v, u}
      (forget AddCommGrpCat.{u}) :=
    preservesFilteredColimitsOfSize_of_univLE.{u, u, v, u}
      (forget AddCommGrpCat.{u})
  have hc : IsColimit ((forget AddCommGrpCat.{u}).mapCocone
      (colimit.cocone K)) :=
    isColimitOfPreserves (forget AddCommGrpCat.{u})
      (colimit.isColimit K)
  have hincl : (colimit.cocone K).ι.app j x =
      (colimit.cocone K).ι.app j 0 := by
    exact hx.trans (map_zero _).symm
  obtain ⟨k, f, hf⟩ :=
    (Types.FilteredColimit.isColimit_eq_iff' hc x 0).1 hincl
  change K.map f x = K.map f 0 at hf
  rw [map_zero] at hf
  exact ⟨k, f, hf⟩

end AddCommGrpCat
