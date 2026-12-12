/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Matrix.AlternatingDeterminant
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.NormNum

open Matrix Finset
open scoped ComplexOrder

namespace AlternatingDeterminantTest

-- A fourth difference of the order-three determinant vanishes for any four PSD summands;
-- they need not coincide or commute.
example (A : Fin 4 → Matrix (Fin 3) (Fin 3) ℂ) (ha : ∀ i, (A i).PosSemidef) :
    ∑ S : Finset (Fin 4), (-1 : ℝ) ^ (4 - S.card) * (∑ i ∈ S, A i).det.re = 0 :=
  (PosSemidef.alternating_det_sum A ha).2 (by decide)

-- At the dimension threshold the sum can be strictly positive. Four copies of the order-four
-- identity give 4^4 - 4·3^4 + 6·2^4 - 4 = 24, so the signs and subset multiplicities matter.
example : (∑ S : Finset (Fin 4), (-1 : ℝ) ^ (4 - S.card) *
    (∑ _i ∈ S, (1 : Matrix (Fin 4) (Fin 4) ℂ)).det.re) = 24 := by
  have hdet (S : Finset (Fin 4)) :
      (∑ _i ∈ S, (1 : Matrix (Fin 4) (Fin 4) ℂ)).det.re = (S.card : ℝ) ^ 4 := by
    rw [sum_const, ← Nat.cast_smul_eq_nsmul ℂ, det_smul]
    simp only [Fintype.card_fin, det_one, mul_one]
    rw [show (S.card : ℂ) = ((S.card : ℝ) : ℂ) by simp, ← Complex.ofReal_pow, Complex.ofReal_re]
  simp only [hdet]
  rw [← powerset_univ, sum_powerset_apply_card (fun k ↦ (-1 : ℝ) ^ (4 - k) * (k : ℝ) ^ 4)]
  norm_num [sum_range_succ, Nat.choose]

-- In order zero every subset determinant is one. Keeping the empty subset is essential:
-- with one input the two terms cancel, rather than giving one.
example (A : Fin 1 → Matrix (Fin 0) (Fin 0) ℂ) (ha : ∀ i, (A i).PosSemidef) :
    ∑ S : Finset (Fin 1), (-1 : ℝ) ^ (1 - S.card) * (∑ i ∈ S, A i).det.re = 0 :=
  (PosSemidef.alternating_det_sum A ha).2 (by decide)

end AlternatingDeterminantTest
