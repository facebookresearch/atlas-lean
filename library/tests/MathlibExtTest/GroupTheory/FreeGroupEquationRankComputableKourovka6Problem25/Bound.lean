/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.FreeGroupEquationRankComputableKourovka6Problem25.Bound
import Mathlib.Tactic.FinCases

namespace MathlibExt.GroupTheory.WordCompression

example : parity 0 [([true], false), ([false], true)] = true := by decide
example : parity 1 [([true], true)] = false := by decide
example : parity 0 [([true], true), ([true], false)] = false := by decide

-- The solution x = y with one nontrivial value distinguishes two characters.
example : ∃ s ∈ ranks [(0, true), (1, false)], 1 ≤ s := by
  let y (_ : ℕ) : Word (List Bool) := [([false, true], true)]
  apply columns_sound (y := y)
  · simp only [FreeGroup.lift_mk, y, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one, Bool.cond_true, Bool.cond_false, mul_inv_cancel]
  · intro a b h
    have hh := h 0 true (by simp)
    have hinj : Function.Injective (fun j : Fin (2 ^ 1) => parity j.val (y 0)) := by
      intro i j
      fin_cases i <;> fin_cases j <;> decide
    exact hinj hh

example : ¬ DistinctColumns [] (fun _ => []) 1 := by
  intro h
  have he := h 0 1 (by simp)
  exact (by decide : (0 : Fin (2 ^ 1)) ≠ 1) he

end MathlibExt.GroupTheory.WordCompression
