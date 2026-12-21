/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.Polynomial.PairwiseProductResultant

namespace MetaMathlibExt

open Polynomial

/-- Over the integers, which do not form a field, one pair gives the single factor `1 - abx`. -/
example (a b : ℤ) :
    1 - C (a * b) * X = -resultant (1 - C (C a) * X) (X - C (C b * X)) 1 1 := by
  simpa [resultant] using prod_one_sub_mul_eq_resultant_of_commRing 1 1 (fun _ ↦ a) (fun _ ↦ b)

/-- Computed entry by entry, the Sylvester determinant of one pair of linear factors is `abx - 1`
over every commutative ring, as the identity says. -/
example {R : Type*} [CommRing R] (a b : R) :
    resultant (1 - C (C a) * X) (X - C (C b * X)) 1 1 = C (a * b) * X - 1 := by
  rw [resultant, Matrix.det_fin_two]
  simp [sylvester, Fin.addCases, coeff_one, coeff_X, coeff_C]
  ring

/-- In characteristic `3`, outside the field statement's setting, three equal second roots give a
cubed factor and an odd sign. -/
example (a b : ZMod 3) :
    (1 - C (a * b) * X) ^ 3 =
      -resultant (1 - C (C a) * X) ((X - C (C b * X)) ^ 3) 1 3 := by
  simpa [resultant, Finset.prod_const, pow_succ] using
    prod_one_sub_mul_eq_resultant_of_commRing 1 3 (fun _ ↦ a) (fun _ ↦ b)

/-- An empty first family gives the unit polynomial over any commutative ring. -/
example {R : Type*} [CommRing R] (n : ℕ) (β : Fin n → R) :
    1 = resultant 1 (∏ j, (X - C (C (β j) * X))) 0 n := by
  simpa only [resultant, Finset.prod_of_isEmpty, Nat.zero_mul, pow_zero, one_mul] using
    prod_one_sub_mul_eq_resultant_of_commRing 0 n Fin.elim0 β

/-- The field statement over the rationals: with two roots on each side the sign is `+1`. -/
example (α β : Fin 2 → ℚ) :
    ∏ i, ∏ j, (1 - C (α i * β j) * X) =
      resultant (∏ i, (1 - C (C (α i)) * X)) (∏ j, (X - C (C (β j) * X))) 2 2 := by
  have h := prod_one_sub_mul_eq_resultant 2 2 α β
  rwa [Even.neg_one_pow ⟨2, rfl⟩, one_mul] at h

end MetaMathlibExt
