/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.PlanarShearDirections
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NormNum

open scoped Matrix

private abbrev U : Matrix (Fin 2) (Fin 2) ℝ := Matrix.transvection 0 1 1
private abbrev L : Matrix (Fin 2) (Fin 2) ℝ := Matrix.transvection 1 0 1

-- Upper powers alone cannot establish the theorem on the horizontal axis.
example (n : ℕ) : U ^ n *ᵥ (![1, 0] : Fin 2 → ℝ) = ![1, 0] := by
  have h : U *ᵥ (![1, 0] : Fin 2 → ℝ) = ![1, 0] := by
    simp [Matrix.transvection, Matrix.add_mulVec, Matrix.single_mulVec_eq]
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ih, h]

-- Conversely lower powers alone fix the vertical axis.
example (n : ℕ) : L ^ n *ᵥ (![0, 1] : Fin 2 → ℝ) = ![0, 1] := by
  have h : L *ᵥ (![0, 1] : Fin 2 → ℝ) = ![0, 1] := by
    simp [Matrix.transvection, Matrix.add_mulVec, Matrix.single_mulVec_eq]
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ih, h]

-- The exact normalized orbit nevertheless is infinite on either coordinate axis.
example (j : Fin 2) :
    ((fun P : Matrix (Fin 2) (Fin 2) ℝ ↦
      let y := P *ᵥ Pi.single j 1
      fun i ↦ y i / ‖WithLp.toLp 2 y‖) ''
      (Submonoid.closure {U, L} : Set (Matrix (Fin 2) (Fin 2) ℝ))).Infinite := by
  apply Matrix.infinite_normalized_directions_planar_shears (Pi.single j 1)
  intro h
  have hj := congrFun h j
  simp at hj
