/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.CurvatureIndexContractions

open MathlibExt.AlgebraicGeometry.HarmonicChernWeilFormulas
open scoped Matrix

-- A non-diagonal integral change of basis in degree two.
example {V : Type} (F : V → V → Matrix (Fin 2) (Fin 2) ℤ) (v : Fin (2 * 2) → V) :
    chernWeilSum 2 2 (fun a b => !![1, -1; 0, 1] * F a b * !![1, 1; 0, 1]) v =
      chernWeilSum 2 2 F v := by
  apply chernWeilSum_conjugate !![1, 1; 0, 1] !![1, -1; 0, 1] _ (fun _ _ => rfl)
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]

example {V : Type} (F : V → V → Matrix (Fin 0) (Fin 0) ℂ) (v : Fin (2 * 1) → V) :
    chernWeilPolynomial 0 1 (fun a b => 1 * F a b) v = chernWeilPolynomial 0 1 F v := by
  apply chernWeilPolynomial_intertwine (Q := 1) (by simp)
  simp
