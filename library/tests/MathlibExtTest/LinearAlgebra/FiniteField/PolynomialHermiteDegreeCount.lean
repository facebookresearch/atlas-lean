/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.FiniteField.PolynomialHermiteDegreeCount
import Mathlib.Algebra.Field.ZMod

namespace Matrix.PolynomialHermiteTests

open Polynomial

-- A binary coefficient list (constant term first) is encoded by its bits. The two nonzero pivot
-- codes run from 1 to 7. The entry below the diagonal runs from 0 to 3 and is reduced in row 2
-- exactly when its code is less than 2^j. The entry above the diagonal is zero.
private def binaryCount (i j : ℕ) : ℕ :=
  (Finset.univ.filter fun v : Fin 7 × Fin 7 × Fin 4 =>
    (v.1.val + 1).log2 = i ∧ (v.2.1.val + 1).log2 = j ∧ v.2.2.val < 2 ^ j).card

private theorem enumerated : binaryCount 2 0 = 4 ∧ binaryCount 1 1 = 8 ∧ binaryCount 0 2 = 16 := by
  decide

example : Nat.card {A : Matrix (Fin 2) (Fin 2) (ZMod 2)[X] // A.IsPolynomialRowHermite ∧
    A.det.natDegree = 2} = binaryCount 2 0 + binaryCount 1 1 + binaryCount 0 2 := by
  rw [natCard_rowHermite_det_natDegree (ZMod 2) 2 2 (by decide), Nat.card_eq_fintype_card,
    ZMod.card, enumerated.1, enumerated.2.1, enumerated.2.2]
  decide

example : Nat.card {A : Matrix (Fin 2) (Fin 2) (ZMod 2)[X] // A.IsPolynomialRowHermite ∧
    A.det.natDegree = 2} = 28 := by
  rw [natCard_rowHermite_det_natDegree (ZMod 2) 2 2 (by decide),
    Nat.card_eq_fintype_card, ZMod.card]
  decide

-- Apply the profile theorem itself: the two rows have different numbers of free entries.
example : Nat.card {A : Matrix (Fin 2) (Fin 2) (ZMod 2)[X] // A.IsPolynomialRowHermite ∧
    ∀ i, (A i i).natDegree = ![2, 0] i} = 4 := by
  rw [(natCard_rowHermite_pivotDegrees (ZMod 2) ![2, 0]).2, Nat.card_eq_fintype_card, ZMod.card]
  decide

example : Nat.card {A : Matrix (Fin 2) (Fin 2) (ZMod 2)[X] // A.IsPolynomialRowHermite ∧
    ∀ i, (A i i).natDegree = ![0, 2] i} = 16 := by
  rw [(natCard_rowHermite_pivotDegrees (ZMod 2) ![0, 2]).2, Nat.card_eq_fintype_card, ZMod.card]
  decide

end Matrix.PolynomialHermiteTests
