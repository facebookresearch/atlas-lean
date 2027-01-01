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

public import Mathlib.Algebra.Homology.ShortComplex.Ab
/-!
# Finite homology of a short complex of abelian groups

For a short complex A → B → D of abelian groups, its homology is
Ker(B → D)/Im(A → B). If the underlying set of B is finite, its
cycle subgroup and therefore its homology group are finite.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u w

namespace CategoryTheory.ShortComplex

/-- For a short complex A → B → D of abelian groups, if the underlying
set of the middle group B is finite, then the underlying set of the
homology group Ker(B → D)/Im(A → B) is finite. -/
theorem ab_finiteHomology_of_finite_middle
    (S : ShortComplex AddCommGrpCat.{u}) [_root_.Finite S.X₂] : _root_.Finite S.homology := by
  let i : S.cycles → S.X₂ := fun x => S.iCycles x
  have hi : Function.Injective i :=
    (AddCommGrpCat.mono_iff_injective S.iCycles).mp (inferInstance : Mono S.iCycles)
  letI : _root_.Finite S.cycles := _root_.Finite.of_injective i hi
  let p : S.cycles → S.homology := fun x => S.homologyπ x
  have hp : Function.Surjective p :=
    (AddCommGrpCat.epi_iff_surjective S.homologyπ).mp (inferInstance : Epi S.homologyπ)
  exact _root_.Finite.of_surjective p hp

end CategoryTheory.ShortComplex


end
