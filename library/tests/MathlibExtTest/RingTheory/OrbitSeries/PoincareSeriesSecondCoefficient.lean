/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.OrbitSeries.PoincareSeriesSecondCoefficient

open MathlibExt.GroupTheory.InvariantRingPoincareSeriesKourovka12Problem36Wanted

-- The zero-dimensional case has no hyperplane contribution.
example (G : Subgroup (GL (Fin 0) (ZMod 2))) :
    ∃ A B : Polynomial ℚ, B.eval 1 ≠ 0 ∧ (B : PowerSeries ℚ) * poincareSeries G = A ∧
      (A.eval 1 * (Polynomial.derivative B).eval 1 -
        (Polynomial.derivative A).eval 1 * B.eval 1) / B.eval 1 ^ 2 = 0 := by
  have he : hyperplaneSum G = 0 := by
    have : IsEmpty {W : Submodule (ZMod 2) (Fin 0 → ZMod 2) // IsCoatom W} :=
      ⟨fun W => W.property.ne_top (Subsingleton.elim _ _)⟩
    unfold hyperplaneSum
    rw [← finsum_subtype_eq_finsum_cond]
    exact finsum_of_isEmpty _
  simpa [he] using poincareSeriesSecondCoefficient_holds 2 Nat.prime_two 0 G

-- This instance is modular: the order of the full two-dimensional group is even.
example : ∃ A B : Polynomial ℚ, B.eval 1 ≠ 0 ∧
    ((B * (1 - Polynomial.X) ^ 2 : Polynomial ℚ) : PowerSeries ℚ) *
      poincareSeries (⊤ : Subgroup (GL (Fin 2) (ZMod 2))) = A := by
  obtain ⟨A, B, hB, h, _⟩ := poincareSeriesSecondCoefficient_holds 2 Nat.prime_two 2 ⊤
  exact ⟨A, B, hB, h⟩
