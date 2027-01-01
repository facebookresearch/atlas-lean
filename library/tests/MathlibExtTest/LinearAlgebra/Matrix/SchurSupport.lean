/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.SchurSupport
import Mathlib.Tactic.NormNum

/-! # Directed reachability and elimination tests for effective networks -/

open Matrix Relation MathlibExt.LinearAlgebra.Matrix.BlockSolutionEquiv

-- The lower off-diagonal entry gives reachability from 0 to 1, not from 1 to 0.
example : ReflTransGen (fun a b => (!![1, 0; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ) b a ≠ 0) 0 1 := by
  let W : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 1, 1]
  let := W.invertibleOfIsUnitDet (by norm_num [W, det_fin_two])
  apply inverseSupport_and_effectiveNetwork.1 2 W 1 0
  norm_num [W, inv_def, adjugate_fin_two, det_fin_two]

-- A single hidden vertex supplies both endpoints of the interior path.
example :
    ∃ l k : Fin 1, (!![1, 0] : Matrix (Fin 1) (Fin 2) ℝ) l 0 ≠ 0 ∧
      ReflTransGen (fun a b => (1 : Matrix (Fin 1) (Fin 1) ℝ) b a ≠ 0) l k ∧
      (!![0; 1] : Matrix (Fin 2) (Fin 1) ℝ) 1 k ≠ 0 := by
  let : Invertible (1 : Matrix (Fin 1) (Fin 1) ℝ) := invertibleOne
  have h := (inverseSupport_and_effectiveNetwork.2.1 2 1 1 !![0; 1] !![1, 0] 1).2 1 0
  exact (h (by norm_num [schur, Matrix.mul_apply, one_apply])).resolve_left (by simp)

-- With no hidden coordinates, the observed relation determines the original matrix.
example (A K : Matrix (Fin 2) (Fin 2) ℝ) :
    (∀ x u, A *ᵥ x = u ↔ K *ᵥ x = u) ↔ K = A := by
  let : Invertible (1 : Matrix (Fin 0) (Fin 0) ℝ) := invertibleOne
  simpa [schur] using
    (inverseSupport_and_effectiveNetwork.2.1 2 0 A 0 0 1).1 K
