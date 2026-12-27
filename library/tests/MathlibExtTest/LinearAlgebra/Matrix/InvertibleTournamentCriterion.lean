/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.InvertibleTournamentCriterion
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormCharpoly
import Mathlib.Tactic.NormDet

/-!
# Examples of inverses of tournament matrices

Reversing the edge from 0 to 3 in the transitive tournament on six vertices gives a
matrix with determinant one whose inverse has an entry equal to three. The corresponding
complementary principal minor has determinant nine.
-/

namespace TournamentInverse.Examples

open Matrix Polynomial
open MathlibExt.GraphTheory.TournamentScoreSequenceWanted (IsTournament)

/- The transitive tournament on `Fin 6` with the edge between `0` and `3` reversed. -/
private def six : Matrix (Fin 6) (Fin 6) ℤ :=
  !![ 0,  1,  1, -1,  1,  1;
     -1,  0,  1,  1,  1,  1;
     -1, -1,  0,  1,  1,  1;
      1, -1, -1,  0,  1,  1;
     -1, -1, -1, -1,  0,  1;
     -1, -1, -1, -1, -1,  0]

/- An integral right inverse for `six`. -/
private def sixRightInverse : Matrix (Fin 6) (Fin 6) ℤ :=
  !![ 0,  1, -1,  1, -1,  1;
     -1,  0, -1, -1,  3, -3;
      1,  1,  0,  1, -3,  3;
     -1,  1, -1,  0,  1, -1;
      1, -3,  3, -1,  0, -1;
     -1,  3, -3,  1,  1,  0]

private def sixTournament (i j : Fin 6) : Bool := decide (six i j = 1)

private lemma six_isTournament : IsTournament sixTournament := by
  constructor <;> decide

private lemma six_matrix : skewAdjacency sixTournament = six := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem six_mul_rightInverse : six * sixRightInverse = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

private theorem six_inv : six⁻¹ = sixRightInverse := Matrix.inv_eq_right_inv six_mul_rightInverse

private theorem six_inv_one_four : six⁻¹ 1 4 = 3 := by rw [six_inv]; rfl

private theorem six_det : six.det = 1 := by
  unfold six
  eval_det

/- The vertices complementary to the inverse entry at `(1, 4)`, in increasing order. -/
private def remainingFour : Fin 4 → Fin 6 := ![0, 2, 3, 5]

private theorem six_complementary_det : (six.submatrix remainingFour remainingFour).det = 9 := by
  have h : six.submatrix remainingFour remainingFour =
      !![0, 1, -1, 1; -1, 0, 1, 1; 1, -1, 0, 1; -1, -1, -1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [h]
  eval_det

/- The same principal minor indexed by the actual complement of the pair. -/
private theorem six_det_compl_one_four :
    (six.submatrix (Subtype.val : ({1, 4}ᶜ : Finset (Fin 6)) → Fin 6) Subtype.val).det = 9 := by
  let s := ({1, 4}ᶜ : Finset (Fin 6))
  let e : Fin 4 ≃ s :=
    { toFun := fun i ↦ ⟨remainingFour i, by fin_cases i <;> decide⟩
      invFun := fun i ↦ ![0, 0, 1, 2, 0, 3] i.val
      left_inv := by intro i; fin_cases i <;> rfl
      right_inv := by
        rintro ⟨i, hi⟩
        apply Subtype.ext
        fin_cases i <;> first | rfl | exact absurd hi (by decide) }
  rw [← Matrix.det_submatrix_equiv_self e]
  exact six_complementary_det

private theorem six_charpoly : six.charpoly = X ^ 6 + 15 * X ^ 4 + 47 * X ^ 2 + 1 := by
  unfold six
  eval_charpoly

private theorem six_charpoly_coeff_two : six.charpoly.coeff 2 = 47 := by
  rw [six_charpoly]
  norm_num [coeff_X_pow, coeff_one]

private theorem six_charpoly_coeff_two_gt : 15 < six.charpoly.coeff 2 := by
  rw [six_charpoly_coeff_two]
  decide

/- A tournament whose inverse is again a tournament. -/
private def two : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; -1, 0]

private theorem two_det : two.det = 1 := by
  unfold two
  eval_det

private theorem two_charpoly : two.charpoly = X ^ 2 + 1 := by
  unfold two
  eval_charpoly

private theorem two_charpoly_coeff_two : two.charpoly.coeff 2 = 1 := by
  rw [two_charpoly]
  norm_num [coeff_one]

private theorem two_inv : two⁻¹ = -two := by
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;> decide

-- Disproving the coefficient condition rules out *every* possible inverse tournament.
example : ¬ ∃ U : Fin 6 → Fin 6 → Bool, IsTournament U ∧ six⁻¹ = skewAdjacency U := by
  have h := invertible_tournament_criterion (by norm_num : 2 ≤ 6) sixTournament six_isTournament
    (by rw [six_matrix]; exact six_det)
  dsimp only at h
  rw [six_matrix] at h
  intro hu
  have hc := h.2.2.mp (h.2.1.mp hu)
  rw [six_charpoly_coeff_two] at hc
  norm_num [Nat.choose] at hc

-- On two vertices, reversing the unique edge realizes the inverse.
example : ∃ U : Fin 2 → Fin 2 → Bool, IsTournament U ∧ two⁻¹ = skewAdjacency U := by
  let U : Fin 2 → Fin 2 → Bool := fun i j ↦ decide (j < i)
  refine ⟨U, ⟨by decide, by decide⟩, ?_⟩
  rw [two_inv]
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

end TournamentInverse.Examples
