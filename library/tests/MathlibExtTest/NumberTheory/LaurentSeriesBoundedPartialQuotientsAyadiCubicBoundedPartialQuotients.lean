/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.LaurentSeriesBoundedPartialQuotientsAyadiCubicBoundedPartialQuotients
import Mathlib.Tactic.ComputeDegree
import MathlibExt.NumberTheory.LaurentSeriesBoundedPartialQuotientsFrobenius

/-!
# Tests for the cubic of Ayadi et al.

For A = x^4 + x + 1 and A = x^6 + x + 1, we apply the cubic theorem to positive-degree
Laurent roots and derive boundedness for their squares using the Frobenius identity.

Source: Tuangrat Chaichana, Natthaphong Chitmung, and Vichian Laohakosol, *Certain Algebraic
Formal Laurent Series with Bounded Partial Quotients*, INTEGERS 26 (2026), Article A57,
Corollary 1 (`integers-2026-A57-cor-1`).
-/

namespace MathlibExtTest.NumberTheory
namespace LaurentSeriesBoundedPartialQuotientsAyadiCubicBoundedPartialQuotients

@[expose] public noncomputable section

open MetaMathlibExt HahnSeries

private theorem square_bounded (α : LaurentSeries (ZMod 2))
    (hα : LaurentHasBoundedPartialQuotients α) : LaurentHasBoundedPartialQuotients (α ^ 2) := by
  obtain ⟨B, hB⟩ := hα
  refine ⟨2 * B, ?_⟩
  intro n m hm
  have hpow : laurentPartialQuotient (α ^ 2) n = laurentPartialQuotient α n ^ 2 := by
    simpa only [ZMod.card] using (laurentPartialQuotient_pow_card α n).1
  rw [hpow]
  by_cases hz : laurentPartialQuotient α n = 0
  · rw [hz, zero_pow (by decide), coeff_zero]
  have horder : -B ≤ (laurentPartialQuotient α n).order := by
    by_contra! h
    exact (coeff_order_eq_zero.not.mpr hz) (hB n _ h)
  apply coeff_eq_zero_of_lt_order
  rw [order_pow, nsmul_eq_mul]
  omega

example (α : LaurentSeries (ZMod 2)) (hdeg : α.order < 0)
    (hroot : laurentInvVar (ZMod 2) ^ 2 * α ^ 3 +
      polyToLaurentInv (Polynomial.X ^ 4 + Polynomial.X + 1) * α ^ 2 + 1 = 0) :
    LaurentHasBoundedPartialQuotients (α ^ 2) := by
  apply square_bounded α
  exact ayadi_cubic_boundedPartialQuotients 2 (by decide)
    (Polynomial.X ^ 4 + Polynomial.X + 1) (by compute_degree; exact one_ne_zero)
    (by simp [Polynomial.coeff_one]) (by simp)
    α hdeg hroot

example (α : LaurentSeries (ZMod 2)) (hdeg : α.order < 0)
    (hroot : laurentInvVar (ZMod 2) ^ 3 * α ^ 3 +
      polyToLaurentInv (Polynomial.X ^ 6 + Polynomial.X + 1) * α ^ 2 + 1 = 0) :
    LaurentHasBoundedPartialQuotients (α ^ 2) := by
  apply square_bounded α
  exact ayadi_cubic_boundedPartialQuotients 3 (by decide)
    (Polynomial.X ^ 6 + Polynomial.X + 1) (by compute_degree; exact one_ne_zero)
    (by simp [Polynomial.coeff_one]) (by simp)
    α hdeg hroot

end

end LaurentSeriesBoundedPartialQuotientsAyadiCubicBoundedPartialQuotients
end MathlibExtTest.NumberTheory
