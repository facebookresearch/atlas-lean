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


public import MathlibExt.Algebra.Homology.CartanEilenberg.RowSplittings

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

universe v u

open CategoryTheory CategoryTheory.Limits

namespace HomologicalComplex.CartanEilenbergResolution

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {L : ChainComplex C ℕ} (P : CartanEilenbergResolution L)

example (a j : ℕ) : ShortComplex C :=
  P.cyclesComponentShortComplex a j

example (a j : ℕ) :
    P.cyclesComponentShortComplex a j ≅
      P.cyclesComponentBiprodShortComplex a j :=
  P.cyclesComponentShortComplexIso a j

example (a j : ℕ) :
    (P.cyclesComponentShortComplex a j).Splitting :=
  P.cyclesComponentSplitting a j

example (a j : ℕ) :
    (P.cyclesComponentSplitting a j).r =
      ((P.cyclesSpec j).middleXIso a).hom ≫ biprod.fst := by
  simp

example (a j : ℕ) :
    (P.cyclesComponentSplitting a j).s =
      biprod.inr ≫ ((P.cyclesSpec j).middleXIso a).inv := by
  simp

example (a j : ℕ) : ShortComplex C :=
  P.termComponentShortComplex a j

example (a j : ℕ) :
    P.termComponentShortComplex a j ≅
      P.termComponentBiprodShortComplex a j :=
  P.termComponentShortComplexIso a j

example (a j : ℕ) :
    (P.termComponentShortComplex a j).Splitting :=
  P.termComponentSplitting a j

example (a j : ℕ) :
    (P.termComponentSplitting a j).r =
      ((P.termSpec j).middleXIso a).hom ≫ biprod.fst := by
  simp

example (a j : ℕ) :
    (P.termComponentSplitting a j).s =
      biprod.inr ≫ ((P.termSpec j).middleXIso a).inv := by
  simp

example :
    (P.cyclesComponentShortComplex 0 0).Splitting :=
  P.cyclesComponentSplitting 0 0

example :
    (P.termComponentShortComplex 1 0).Splitting :=
  P.termComponentSplitting 1 0

end HomologicalComplex.CartanEilenbergResolution

end
