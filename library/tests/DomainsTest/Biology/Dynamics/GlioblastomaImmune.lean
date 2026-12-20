/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.GlioblastomaImmune
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open Domains.Biology.Dynamics.GlioblastomaImmune

-- A point off the tumour-free face exercises all three coupled rates.
example : field 4 6 2 2 5 1 2 3 1 7 9 4 5 ![2, 1, 3] = ![4 / 3, -8, 2] := by
  funext i
  fin_cases i <;> norm_num [field]

-- At the threshold, the positive cubic root is one and still gives the only tumour-free state.
example (x : Fin 3 → ℝ) :
    x 0 = 0 ∧ field 2 6 2 2 5 1 2 3 1 7 9 4 5 x = 0 ↔ x = ![0, 1, 0] := by
  obtain ⟨t, -, -, hroot, heq, -⟩ := tumourFree_equilibrium 2 6 2 2 5 1 2 3 1 7 9 4 5
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  rw [heq x, ← hroot 1 one_pos (by norm_num)]
