/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.ClassicalMechanics.Se3Twists
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests for twists in se(3) -/

namespace PhyslibExtTest.ClassicalMechanics.Se3Twists

open ClassicalMechanics.RobotKinematics Matrix
open scoped Matrix Matrix.Norms.Elementwise

-- Check the hat equivalence against the explicit angular matrix and all translation entries.
example : (twistHatEquiv (Sum.elim ![1, 2, 3] ![4, 5, 6])).val =
    fromBlocks (!![0, -3, 2; 3, 0, -1; -2, 1, 0] : Matrix (Fin 3) (Fin 3) ℝ)
      (replicateCol Unit ![4, 5, 6]) 0 0 := by
  change twistHat _ = _
  ext (i | i) (j | j)
  · fin_cases i <;> fin_cases j <;> norm_num [twistHat, velocityMatrix, crossProductMatrix]
  · fin_cases i <;> norm_num [twistHat, velocityMatrix]
  · simp [twistHat, velocityMatrix]
  · simp [twistHat, velocityMatrix]

-- A z-axis angular twist acting on an x-axis translation produces a y-axis translation.
example : adMatrix (Sum.elim ![0, 0, 1] 0) *ᵥ (Sum.elim 0 ![1, 0, 0] : Twist) =
    Sum.elim (0 : Fin 3 → ℝ) ![0, 1, 0] := by
  rw [adMatrix_mulVec]
  funext i
  rcases i with i | i <;> fin_cases i <;> norm_num [twistBracket, cross_apply]

-- Switching the two inputs makes the lower-left block act, reversing the sign.
example : twistBracket (Sum.elim 0 ![1, 0, 0]) (Sum.elim ![0, 0, 1] 0) =
    Sum.elim (0 : Fin 3 → ℝ) ![0, -1, 0] := by
  funext i
  rcases i with i | i <;> fin_cases i <;> norm_num [twistBracket, cross_apply]

-- The constant-orientation translation `p(t) = t · v` has both twists `(0, v)`.
example (v : Fin 3 → ℝ) (t : ℝ) :
    let R : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun _ => 1
    let p : ℝ → Fin 3 → ℝ := fun s => s • v
    spaceTwist R p t = Sum.elim (0 : Fin 3 → ℝ) v ∧
      bodyTwist R p t = Sum.elim (0 : Fin 3 → ℝ) v := by
  dsimp only
  have hR : deriv (fun _ : ℝ => (1 : Matrix (Fin 3) (Fin 3) ℝ)) t = 0 :=
    (hasDerivAt_const t _).deriv
  have h : deriv (fun s : ℝ => s • v) t = v := by
    simpa using ((hasDerivAt_id t).smul_const v).deriv
  have hv : crossProductVee (0 : Matrix (Fin 3) (Fin 3) ℝ) = 0 := by
    funext i
    fin_cases i <;> simp [crossProductVee]
  simp [spaceTwist, bodyTwist, h, hR, hv]

end PhyslibExtTest.ClassicalMechanics.Se3Twists
