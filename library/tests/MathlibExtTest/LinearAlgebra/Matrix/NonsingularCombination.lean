/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.NonsingularCombination
import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.Algebra.Rat

@[expose] public section

open Matrix

-- A field extension: a complex combination of rational matrices with nonzero determinant
-- yields a rational one.
example (f : Fin 3 → Matrix (Fin 2) (Fin 2) ℚ) (c : Fin 3 → ℂ)
    (hc : (∑ i, c i • (f i).map (algebraMap ℚ ℂ)).det ≠ 0) :
    ∃ t : Fin 3 → ℚ, (∑ i, t i • f i).det ≠ 0 :=
  Matrix.exists_det_sum_smul_ne_zero f c hc

-- The base ring need only be an infinite domain: integer matrices with a rational combination
-- of nonzero determinant, here `(1 / 2) • !![2] = !![1]`.
example : ∃ t : Fin 1 → ℤ, (∑ i, t i • ![!![(2 : ℤ)]] i).det ≠ 0 := by
  refine Matrix.exists_det_sum_smul_ne_zero ![!![(2 : ℤ)]] ![(1 / 2 : ℚ)] ?_
  rw [Fin.sum_univ_one, det_fin_one]
  norm_num

-- The algebra need not be a field or a domain: a combination over `K × K` suffices.
example (f : Fin 2 → Matrix (Fin 3) (Fin 3) ℚ) (c : Fin 2 → ℚ × ℚ)
    (hc : (∑ i, c i • (f i).map (algebraMap ℚ (ℚ × ℚ))).det ≠ 0) :
    ∃ t : Fin 2 → ℚ, (∑ i, t i • f i).det ≠ 0 :=
  Matrix.exists_det_sum_smul_ne_zero f c hc
