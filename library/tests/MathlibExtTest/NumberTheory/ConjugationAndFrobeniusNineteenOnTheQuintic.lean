/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ConjugationAndFrobeniusNineteenOnTheQuintic

open MetaMathlibExt Polynomial

example : let f := (X^5-4*X-1:ℤ[X]).map (Int.castRingHom ℚ)
    Fintype.card (f.rootSet ℝ)=3 :=
  complex_conjugation_and_frobenius_at_nineteen_on_the_quintic_x_five_minus_four_x_minus_one.2.1

open Classical in
-- For X and the prime 2, a Frobenius element fixes the single complex root.
example : let f := (X : ℤ[X]).map (Int.castRingHom ℚ)
    letI : Fact ((f.map (algebraMap ℚ ℂ)).Splits) := ⟨IsAlgClosed.splits _⟩
    ∃ g : f.Gal, Fintype.card (Function.fixedPoints (Gal.galActionHom f ℂ g)) = 1 := by
  intro f
  obtain ⟨_, g, -, -, -, hc, -⟩ := exists_isArithFrobAt_card_fixedPoints_eq_card_roots
    (F := X) monic_X 2 (by simpa using separable_X) (by simpa using separable_X)
  refine ⟨g, hc.trans ?_⟩
  simp [IsRoot]
