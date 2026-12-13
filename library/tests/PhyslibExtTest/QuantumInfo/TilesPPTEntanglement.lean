/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.QuantumInfo.TilesPPTEntanglement
import Mathlib.Tactic.NormNum.RealSqrt

noncomputable section

open Matrix Complex TilesUPB
open scoped Matrix

namespace TilesExamples

-- The centre cell is orthogonal to all four difference tiles. It is not an extension:
-- its overlap with the fifth column, the uniform stopper, is 1/3.
example : (∀ i : Fin 5, i ≠ 4 → tilesMatrix (1, 1) i = 0) ∧ tilesMatrix (1, 1) 4 = 1/3 := by
  constructor
  · intro i; fin_cases i <;> norm_num [tilesMatrix, localFactor]
  · norm_num [tilesMatrix, localFactor, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt]

-- The stopper removes some weight from every coordinate, including the centre. The positive
-- coherence between 00 and 01 comes from subtracting the signed difference tile.
example : complementState.m (1, 1) (1, 1) = 2/9 ∧ complementState.m (0, 0) (0, 1) = 7/72 := by
  rw [complement_support.2.2.1]
  norm_num [complementProjector, tilesMatrix, localFactor, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.one_apply, Fin.sum_univ_succ, Complex.star_def,
    ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt]

-- A nonzero vector in the four-dimensional support: it is constant on all four tiles and
-- has total sum zero. Its centre amplitude is eight, so the support is not the zero space.
example : let v := fun p : Fin 3 × Fin 3 ↦ if p = (1,1) then (8 : ℂ) else -1
    v (1,1) = 8 ∧ v ∈ LinearMap.range complementState.m.mulVecLin := by
  intro v; refine ⟨by simp [v], (complement_support.2.2.2.1 v).mpr ?_⟩
  funext i; fin_cases i <;>
    norm_num [v, tilesMatrix, localFactor, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type, Fin.sum_univ_three, Complex.star_def, ← mul_inv,
      ← Complex.ofReal_mul, Real.mul_self_sqrt]

-- Bob's transpose relocates the matrix unit (00,12) to (02,10) without conjugating i.
example : let A : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ := Matrix.single (0,0) (1,2) I
    let Γ := Matrix.of fun i j : Fin 3 × Fin 3 ↦ A (i.1, j.2) (j.1, i.2)
    Γ (0,2) (1,0) = I ∧ Γ (0,0) (1,2) = 0 := by
  norm_num [Matrix.single]

-- The actual Tiles state has equal matrix entries under the same Bob-index swap.
example : complementState.m (0,0) (1,2) = complementState.m (0,2) (1,0) :=
  congrFun₂ ppt_entangled.2.2.1 (0,2) (1,0)

end TilesExamples
