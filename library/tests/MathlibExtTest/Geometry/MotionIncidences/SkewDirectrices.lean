/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.MotionIncidences.SkewDirectrices

/-! # A plane section of a cubic and a skew exception -/

namespace MathlibExt.Geometry.MotionIncidences

example {F P : MvPolynomial (Fin 4) ℝ} (hf : F.IsHomogeneous 3) (hi : Irreducible F)
    (hp : P.IsHomogeneous 1) (hn : P ≠ 0) (S : Finset Line)
    (hs : ∀ L ∈ S, Contains F L ∧ Contains P L) : S.card ≤ 3 :=
  common_lines_of_lt hf hi hp hn (by decide) S hs

example {F : MvPolynomial (Fin 4) ℝ} (hf : F.IsHomogeneous 3) (hi : Irreducible F)
    {A B M : Line} (h : Disjoint A.val B.val) (hm : Contains F M) (hne : M ≠ A)
    (hne' : M ≠ B) (hx : Disjoint M.val A.val) (S : Finset Line)
    (hs : ∀ L ∈ S, Contains F L ∧ ¬Disjoint L.val A.val ∧ ¬Disjoint L.val B.val) :
    S.card ≤ 9 := by
  by_contra! hc
  exact (skew_directrices h hf hi (by decide) S hc hs hm hne hne').1 hx

end MathlibExt.Geometry.MotionIncidences
