/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.TriangleScoreResidual
import Mathlib.Tactic

open Finset InformationTheory

-- For the displayed unit three-cycle with both vertices sampled independently and uniformly
-- (repetitions allowed) every row averages to zero. Any scalar rating incurs mean squared
-- mismatch at least 2/3.
example (v : Fin 3 → ℝ) : let L : Fin 3 → Fin 3 → ℝ :=
      ![![0,1,-1],![-1,0,1],![1,-1,0]]
    (2:ℝ)/3 ≤ ∑ i, (1/3:ℝ)*(∑ j, (1/3:ℝ)*(L i j-(v i-v j))^2) := by
  intro L
  let p := fun _ : Fin 3 => (1/3:ℝ)
  have sk : ∀ i j,L i j = -L j i := by intro i j; fin_cases i <;> fin_cases j <;> norm_num [L]
  have h := triangle_score_residual p L (by intros; norm_num [p])
    (by norm_num [p,Fin.sum_univ_succ]) sk
  have le := (h.2 v).1
  exact le_trans (by norm_num [p,L,Fin.sum_univ_succ]) le
