/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.FunctionFieldMultiplicityCardHFullHFreeCoprimeAsymptotic
import Mathlib.Algebra.Field.ZMod

/-!
# The coprime count in even degrees over the binary field
-/

open MetaMathlibExt Polynomial

namespace MathlibExtTest.NumberTheory.FunctionFieldMultiplicityCardHFullHFreeCoprimeAsymptotic

attribute [local instance] Classical.propDecidable

private noncomputable def pole (j : ℕ) : ℂ := (hFullRoot (ZMod 2) 2 (-1) j)⁻¹

private noncomputable def residueFactor (j : ℕ) : ℂ :=
  hFullFreeEulerH (ZMod 2) 2 3 (pole j) *
    ((1 - pole j) / (1 - pole j + pole j ^ 2 - pole j ^ 3))

-- A square-full, cube-free polynomial is the square of a square-free polynomial.
-- At even degrees the two pole contributions have the same phase.
example : ∃ B : ℝ, ∀ m : ℕ, 2 ≤ m →
    ‖((((fixedDegreeMonic (ZMod 2) (2 * m)).filter fun f =>
        f ∈ hFull (ZMod 2) 2 ∧ f ∈ hFree (ZMod 2) 3 ∧ IsCoprime f X).card : ℂ)) -
      ((2 : ℂ) ^ m / 2) * (residueFactor 0 + residueFactor 1)‖ ≤
        B * (2 : ℝ) ^ (((2 * m : ℕ) : ℝ) / 3 + (1 / 24 : ℝ) * (2 * m)) := by
  obtain ⟨B, hb⟩ := card_hFull_hFree_coprime_asymptotic (ZMod 2) 2 3 (by decide)
    (by decide) (-1) (IsPrimitiveRoot.neg_one 0 (by decide)) X ⟨monic_X, irreducible_X⟩
    (1 / 24) (by norm_num)
  refine ⟨B, fun m hm => ?_⟩
  have h := hb (2 * m) (by omega)
  have hpow : (-1 : ℂ) ^ (2 * m) = 1 := by simp [pow_mul]
  simpa [Finset.sum_range_succ, hpow, residueFactor, pole, ZMod.card, Nat.cast_mul,
    Real.rpow_natCast, show (2 : ℝ) + 1 = 3 by norm_num] using h

end MathlibExtTest.NumberTheory.FunctionFieldMultiplicityCardHFullHFreeCoprimeAsymptotic
