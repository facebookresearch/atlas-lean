/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Numerical.TwoGrid
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open scoped Matrix

namespace Matrix

private noncomputable def exampleLevel : TwoGridLevel ℝ (Fin 3) (Fin 1) where
  A := 1
  B := 0
  Q := linearProlongation1D 1
  P := fullWeighting1D 1

-- Both odd fine nodes are adjacent to the only coarse node, including the boundary cells.
example : linearProlongation1D 1 0 0 = (1 / 2 : ℝ) ∧
    linearProlongation1D 1 1 0 = (1 : ℝ) ∧ linearProlongation1D 1 2 0 = (1 / 2 : ℝ) := by
  norm_num [linearProlongation1D]

example : fullWeighting1D 1 0 0 = (1 / 4 : ℝ) ∧
    fullWeighting1D 1 0 1 = (1 / 2 : ℝ) ∧ fullWeighting1D 1 0 2 = (1 / 4 : ℝ) := by
  norm_num [fullWeighting1D, linearProlongation1D]

-- Columns more than one fine node away vanish; no boundary basis column is included.
example : linearProlongation1D 2 0 1 = (0 : ℝ) ∧ linearProlongation1D 2 4 0 = (0 : ℝ) := by
  norm_num [linearProlongation1D]

-- For identity fine operator the two nontrivial transfers give a nonidentity coarse solve.
example : exampleLevel.coarseMatrix 0 0 = (3 / 4 : ℝ) := by
  norm_num [TwoGridLevel.coarseMatrix, exampleLevel, Matrix.mul_apply, Fin.sum_univ_succ,
    fullWeighting1D, linearProlongation1D]

example (f u : Fin 3 → ℝ) :
    f - exampleLevel.step f u = exampleLevel.errorMatrix *ᵥ (f - u) := by
  exact exampleLevel.sub_step_eq_mulVec (by simp [exampleLevel]) u

-- The coarsest cycle ignores the initial guess and recovers the exact solution.
example (f u : Fin 1 → ℝ) :
    (MultigridHierarchy.base (1 : Matrix (Fin 1) (Fin 1) ℝ) (by simp)).vCycle f u = f := by
  simpa using MultigridHierarchy.base_mulVec_vCycle (1 : Matrix (Fin 1) (Fin 1) ℝ)
    (by simp) f u

private noncomputable def coordinateLevel : TwoGridLevel ℝ (Fin 2) (Fin 1) where
  A := 1
  B := 0
  Q := !![1; 0]
  P := !![1, 0]

private theorem coordinateLevel_coarse : coordinateLevel.coarseMatrix = 1 := by
  ext i j
  fin_cases i
  fin_cases j
  norm_num [TwoGridLevel.coarseMatrix, coordinateLevel, Matrix.mul_apply, Fin.sum_univ_succ]

private noncomputable def coordinateCycle : MultigridHierarchy ℝ coordinateLevel.A :=
  .finer coordinateLevel (by decide)
    (.base coordinateLevel.coarseMatrix (by simp [coordinateLevel_coarse]))

-- A genuine recursive call replaces the first entry with the coarse solve and leaves
-- the second entry of the fine guess unchanged; dropping the coarse call fails this test.
example : coordinateCycle.vCycle ![2, 3] ![0, 7] = (![2, 7] : Fin 2 → ℝ) := by
  have hinv : coordinateLevel.coarseMatrix⁻¹ = 1 := by rw [coordinateLevel_coarse, inv_one]
  simp only [coordinateCycle, MultigridHierarchy.vCycle, hinv, one_mulVec]
  funext i
  fin_cases i <;>
    norm_num [TwoGridLevel.stepWith, TwoGridLevel.smootherUpdate, coordinateLevel, Matrix.mulVec,
      dotProduct, Fin.sum_univ_succ]

-- A nonsymmetric smoother distinguishes the transpose post-update from a second pre-update.
example :
    ({ coordinateLevel with B := !![0, 1; 0, 0] }).stepWith (fun _ ↦ 0) ![2, 3] 0 =
      (![3, -1] : Fin 2 → ℝ) := by
  funext i
  fin_cases i <;>
    norm_num [TwoGridLevel.stepWith, TwoGridLevel.smootherUpdate, coordinateLevel, Matrix.mulVec,
      dotProduct, Fin.sum_univ_succ, Function.comp_def, Matrix.vecHead, Matrix.vecTail,
      Pi.smul_apply]

private noncomputable def middleLevel : TwoGridLevel ℝ (Fin 1) (Fin 0) where
  A := coordinateLevel.coarseMatrix
  B := (1 / 2 : ℝ) • 1
  Q := 0
  P := 0

private noncomputable def threeLevelCycle : MultigridHierarchy ℝ coordinateLevel.A :=
  .finer coordinateLevel (by decide)
    (.finer middleLevel (by decide) (.base middleLevel.coarseMatrix (by simp)))

-- The fine residual restricts to 1. Two half-residual updates from zero contribute 3/4,
-- giving 7/4 at the first fine coordinate; starting the coarse cycle from the restricted
-- fine guess 1 would instead give 2, as would using an exact coarse solve at that level.
example : threeLevelCycle.vCycle ![2, 3] ![1, 7] = (![7 / 4, 7] : Fin 2 → ℝ) := by
  simp only [threeLevelCycle, MultigridHierarchy.vCycle]
  funext i
  fin_cases i <;>
    norm_num [TwoGridLevel.stepWith, TwoGridLevel.smootherUpdate, TwoGridLevel.coarseMatrix,
      coordinateLevel, middleLevel, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
      Function.comp_def, Matrix.vecHead, Matrix.vecTail, Pi.smul_apply]

-- The six-interval fine mesh has five interior nodes and both coarse basis columns.
example : linearProlongation1D 2 = !![1 / 2, 0; 1, 0; 1 / 2, 1 / 2; 0, 1; 0, 1 / 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [linearProlongation1D]

example : fullWeighting1D 2 = !![1 / 4, 1 / 2, 1 / 4, 0, 0; 0, 0, 1 / 4, 1 / 2, 1 / 4] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [fullWeighting1D, linearProlongation1D]

private noncomputable def modelLevel : TwoGridLevel ℝ (Fin 5) (Fin 2) where
  A := !![2, -1, 0, 0, 0; -1, 2, -1, 0, 0; 0, -1, 2, -1, 0;
    0, 0, -1, 2, -1; 0, 0, 0, -1, 2]
  B := 0
  Q := linearProlongation1D 2
  P := fullWeighting1D 2

-- For the unscaled second-difference operator the coarse factor is one quarter.
example : modelLevel.coarseMatrix = (1 / 4 : ℝ) • !![2, -1; -1, 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [TwoGridLevel.coarseMatrix, modelLevel, fullWeighting1D, linearProlongation1D,
      Matrix.mul_apply, Fin.sum_univ_succ]

-- Unit determinant is enough for the exact bottom-level solve over the integers.
example : let A : Matrix (Fin 1) (Fin 1) ℤ := !![-1]
    let hA : IsUnit A.det := by
      rw [Matrix.det_fin_one]
      norm_num [A]
    (MultigridHierarchy.base A hA).vCycle ![6] ![99] = ![-6] := by
  dsimp only
  let A : Matrix (Fin 1) (Fin 1) ℤ := !![-1]
  have hA : IsUnit A.det := by
    rw [Matrix.det_fin_one]
    norm_num [A]
  let u := (MultigridHierarchy.base A hA).vCycle ![6] ![99]
  have he := MultigridHierarchy.base_mulVec_vCycle A hA ![6] ![99]
  have h₀ := congrFun he (0 : Fin 1)
  change (A *ᵥ u) (0 : Fin 1) = 6 at h₀
  funext i
  fin_cases i
  change u 0 = -6
  simpa [A, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] using congrArg Neg.neg h₀

end Matrix
