/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import MathlibExt.Algebra.Polynomial.BackwardSymbol

open Polynomial BackwardSymbol

example (j : ℕ) (p : ℝ[X]) : shift j p = p.comp (X - C (j : ℝ)) := by
  rw [shift, taylor_apply, map_neg, sub_eq_add_neg]

-- With weights (2, 1), evaluating at 2 gives 2 · 2 + (2 − 1) = 5.
example : ((pair ![2, 1] one_ne_zero).1 X).eval 2 = 5 := by
  rw [(rules ![2, 1] one_ne_zero).1, Fin.sum_univ_two]
  norm_num

example (b : Fin 1 → ℝ) (hb : b (Fin.last 0) ≠ 0) :
    pair b hb = (b 0 • LinearMap.id, C (b 0)) := by
  obtain ⟨hop, hsym⟩ := (rules b hb).2.2.2.2 b hb
  exact Prod.ext (LinearMap.ext hop) hsym
