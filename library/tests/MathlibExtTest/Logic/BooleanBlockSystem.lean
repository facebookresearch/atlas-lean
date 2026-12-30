/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Logic.BooleanBlockSystem
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

namespace BooleanBlockSystemTest

open BooleanBlockSystem MvPolynomial

-- One zero and a single one give a solution in a single block.
example : eval (fun k ↦ if k.val = 0 then 1 else 0) (objective 1) = 1 / 4 := by
  apply eval_objective_of_solution
  apply (solutions_iff _).mpr
  constructor
  · intro k
    split <;> simp
  · intro i
    rw [Finset.card_filter]
    norm_num [Fin.sum_univ_two, finProdFinEquiv_apply_val, Fin.eq_zero i]

-- Two halves have the right sum but violate the Boolean equations.
example : ¬ ∀ t, eval (fun _ ↦ (1 / 2 : ℝ)) (equations 1 t) = 0 := by
  intro h
  have hb := ((solutions_iff _).mp h).1 0
  norm_num at hb

-- With both entries one the centered sum is one. There is no self-transition.
example : eval (fun _ ↦ (1 : ℝ)) (equations 1 (Fin.natAdd 2 0)) = 1 := by
  rw [equations, Fin.append_right]
  norm_num [eval_centeredSum]

-- Both centered sums are -2. The transition and the terminal square differ.
example : eval (fun _ ↦ (0 : ℝ)) (equations 2 (Fin.natAdd 8 0)) = 6 ∧
    eval (fun _ ↦ (0 : ℝ)) (equations 2 (Fin.natAdd 8 1)) = 4 := by
  simp only [equations, Fin.append_right, apply_dite (eval _), map_pow, map_sub, eval_centeredSum]
  norm_num

end BooleanBlockSystemTest
