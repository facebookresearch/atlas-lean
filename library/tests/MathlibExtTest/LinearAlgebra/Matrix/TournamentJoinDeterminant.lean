/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.TournamentJoinDeterminant
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Small tournament joins

The directed triangle has skew determinant zero, but adjoining a sink gives determinant nine.
Joining two triangles gives nine squared. We compute these values without using a join formula.
-/

namespace TournamentJoinExamples

open TournamentJoin

private abbrev Orientation (n : ℕ) := Fin n → Fin n → Bool

open Matrix MathlibExt.GraphTheory.TournamentScoreSequenceWanted

/- The directed triangle `0 → 1 → 2 → 0`. -/
private def cycle₃ : Orientation 3 := fun i j ↦ decide (j = i + 1)

/- The two-vertex tournament `0 → 1`. -/
private def transitivePair : Orientation 2 := fun i j ↦ decide (i < j)

/- The one-vertex tournament has no arcs. -/
private def oneVertex : Orientation 1 := fun _ _ ↦ false

private theorem isTournament_cycle₃ : IsTournament cycle₃ := by
  unfold IsTournament
  decide

private theorem isTournament_transitivePair : IsTournament transitivePair := by
  unfold IsTournament
  decide

/- Vertex `2` is in the left triangle and vertex `3` is in the right pair. -/
example : join cycle₃ transitivePair 2 3 = true ∧ join cycle₃ transitivePair 3 2 = false := by
  decide

/- Checking the skew entries also fixes the sign, which an even-order determinant cannot see. -/
example : skew (join cycle₃ transitivePair) 2 3 = 1 ∧
    skew (join cycle₃ transitivePair) 3 2 = -1 := by
  decide

private theorem det_skew_cycle₃ : (skew cycle₃).det = 0 := by
  rw [det_fin_three]
  decide

private theorem det_skew_transitivePair : (skew transitivePair).det = 1 := by
  rw [det_fin_two]
  decide

/- Expand the four-by-four determinant along row zero, then evaluate its three-by-three minors. -/
private theorem det_skew_sinkExtension_cycle₃ : (skew (sinkExtension cycle₃)).det = 9 := by
  rw [det_succ_row_zero]
  simp_rw [det_fin_three]
  decide

private theorem join_cycle₃_oneVertex : join cycle₃ oneVertex = sinkExtension cycle₃ := rfl

private theorem det_skew_join_cycle₃_oneVertex : (skew (join cycle₃ oneVertex)).det = 9 := by
  rw [join_cycle₃_oneVertex, det_skew_sinkExtension_cycle₃]

/- Odd–odd: two triangles give `9 * 9`, not the product of their own determinants. -/
private theorem det_skew_join_cycle₃_cycle₃ : (skew (join cycle₃ cycle₃)).det = 81 := by
  rw [det_succ_row_zero (n := 5)]
  simp_rw [det_succ_row_zero (n := 4), det_succ_row_zero (n := 3), det_fin_three]
  decide

/- Even–even: the triangle with a sink, followed by the transitive pair. -/
private theorem det_skew_join_sinkExtension_cycle₃_transitivePair :
    (skew (join (sinkExtension cycle₃) transitivePair)).det = 9 := by
  rw [det_succ_row_zero (n := 5)]
  simp_rw [det_succ_row_zero (n := 4), det_succ_row_zero (n := 3), det_fin_three]
  decide

/- Mixed parity: the five-vertex join has determinant zero. -/
private theorem det_skew_join_cycle₃_transitivePair :
    (skew (join cycle₃ transitivePair)).det = 0 := by
  rw [det_succ_row_zero (n := 4)]
  simp_rw [det_succ_row_zero (n := 3), det_fin_three]
  decide

/- In odd–odd order the factors are the determinants of the sink extensions. -/
example : (skew (join cycle₃ cycle₃)).det =
    (skew (sinkExtension cycle₃)).det * (skew (sinkExtension cycle₃)).det := by
  norm_num [det_skew_join_cycle₃_cycle₃, det_skew_sinkExtension_cycle₃]

/- In even–even order the factors are the determinants of the tournaments themselves. -/
example : (skew (join (sinkExtension cycle₃) transitivePair)).det =
    (skew (sinkExtension cycle₃)).det * (skew transitivePair).det := by
  simp [det_skew_join_sinkExtension_cycle₃_transitivePair, det_skew_sinkExtension_cycle₃,
    det_skew_transitivePair]

/- The determinant convention for an empty tournament is one. -/
private theorem det_skew_empty (T : Orientation 0) : (skew T).det = 1 := det_fin_zero

/- The empty block leaves the pair unchanged on either side of a join. -/
example (E : Orientation 0) : join E transitivePair = transitivePair ∧
    join transitivePair E = transitivePair := by
  constructor <;> funext i j <;> fin_cases i <;> fin_cases j <;> rfl

-- The independently computed values above also follow from the three public cases.
example : IsTournament (join cycle₃ cycle₃) ∧ (skew (join cycle₃ cycle₃)).det = 81 := by
  have h := determinant_join cycle₃ cycle₃ isTournament_cycle₃ isTournament_cycle₃
  refine ⟨h.1, ?_⟩
  rw [h.2.2.1 (by decide) (by decide), det_skew_sinkExtension_cycle₃]
  norm_num

example : (skew (join (sinkExtension cycle₃) transitivePair)).det = 9 := by
  have h₁ : IsTournament oneVertex := by unfold IsTournament; decide
  have hc := (determinant_join cycle₃ oneVertex isTournament_cycle₃ h₁).1
  have h := determinant_join (sinkExtension cycle₃) transitivePair hc isTournament_transitivePair
  rw [h.2.1 (by decide) (by decide), det_skew_sinkExtension_cycle₃,
    det_skew_transitivePair, mul_one]

example : (skew (join cycle₃ transitivePair)).det = 0 :=
  (determinant_join _ _ isTournament_cycle₃ isTournament_transitivePair).2.2.2 (by decide)

end TournamentJoinExamples
