/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NormNum
import MathlibExt.RingTheory.DetectionSize

open DetectionSize

-- The outer indices select 2 and the inner indices select 7, not the other way around.
example : block (fun _ : Fin 1 => !![(0 : ℚ), 2; 3, 0]) (fun _ => !![0, 5; 7, 0])
    (0, 1) (1, 0) = 14 := by
  rw [(rules ℚ le_rfl le_rfl).1 2 (by decide)]
  norm_num [Fin.sum_univ_one]

-- A witness of size one at the identity tuple.
example : (block (fun _ : Fin 1 => (1 : Matrix (Fin 2) (Fin 2) ℚ))
    (fun _ => (1 : Matrix (Fin 1) (Fin 1) ℚ))).det = 1 := by
  rw [block, Fin.sum_univ_one, Matrix.one_kronecker_one, Matrix.det_one]

-- A bound of two permits a different choice of size for each tuple.
example (h : 2 ∈ bounds ℚ le_rfl le_rfl) (X : Fin 1 → Matrix (Fin 2) (Fin 2) ℚ)
    (hX : X ∉ Matrix.leftRightNullCone ℚ 2 1 le_rfl le_rfl) :
    (∃ T : Fin 1 → Matrix (Fin 1) (Fin 1) ℚ, (block X T).det ≠ 0) ∨
    (∃ T : Fin 1 → Matrix (Fin 2) (Fin 2) ℚ, (block X T).det ≠ 0) := by
  obtain ⟨d, hd, hd', hT⟩ := (((rules ℚ le_rfl le_rfl).2.1 2).mp h).2 X hX
  rcases show d = 1 ∨ d = 2 by omega with rfl | rfl
  · exact Or.inl hT
  · exact Or.inr hT

example : 1 ≤ delta ℚ le_rfl le_rfl := (rules ℚ le_rfl le_rfl).2.2.2.2
