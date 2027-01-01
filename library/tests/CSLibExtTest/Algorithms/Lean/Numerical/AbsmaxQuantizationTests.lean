/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Numerical.AbsmaxQuantization
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for absmax quantization

Examples for the vector $x = (60, 1/5, -23/100, 1)$, whose largest absolute entry is $M = 60$.

* With $Q = 127$ (8 bits), the second and third entries become $0$, since their absolute values are
  at most $60/254 = 30/127$; the first entry stays $60$; the last one becomes $120/127$; and every
  entry moves by at most $30/127$.
* With $Q = 7$ (4 bits), the last entry also becomes $0$, since $1 \le 60/14$.

The examples have no hypothesis.
-/

namespace CSLibExtTest.Algorithms.Lean.AbsmaxQuantization

open Cslib.Algorithms.Lean.FloatingPoint Cslib.Algorithms.Lean.AbsmaxQuantization

-- The largest absolute entry of `(60, 1/5, -23/100, 1)` is `60`.
private theorem norm_example : ‖(![60, 1 / 5, -23 / 100, 1] : Fin 4 → ℝ)‖ = 60 := by
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i => ?_
    fin_cases i <;> norm_num [Real.norm_eq_abs, abs_of_neg]
  · have h := norm_le_pi_norm (![60, 1 / 5, -23 / 100, 1] : Fin 4 → ℝ) 0
    simpa [Real.norm_eq_abs] using h

/-- With $Q = 127$, the entries $1/5$ and $-23/100$ become $0$. -/
example : quantize 127 (![60, 1 / 5, -23 / 100, 1] : Fin 4 → ℝ) 1 = 0 ∧
    quantize 127 (![60, 1 / 5, -23 / 100, 1] : Fin 4 → ℝ) 2 = 0 := by
  refine ⟨(quantize_eq_zero_iff (by norm_num) _ 1).2 ?_,
    (quantize_eq_zero_iff (by norm_num) _ 2).2 ?_⟩ <;>
  · rw [norm_example]
    norm_num [abs_of_neg]

/-- With $Q = 127$, the entry $60$ is kept. -/
example : quantize 127 (![60, 1 / 5, -23 / 100, 1] : Fin 4 → ℝ) 0 = 60 := by
  have h := quantize_eq_self_of_abs_eq (Q := 127) (by norm_num)
    (![60, 1 / 5, -23 / 100, 1] : Fin 4 → ℝ) 0 (by rw [norm_example]; norm_num)
  simpa using h

/-- With $Q = 127$, the entry $1$ becomes $120/127$. -/
example : quantize 127 (![60, 1 / 5, -23 / 100, 1] : Fin 4 → ℝ) 3 = 120 / 127 := by
  have hr : rne ((127 : ℝ) / 60) = 2 := by
    have hfl : ⌊(127 : ℝ) / 60⌋ = 2 := by
      rw [Int.floor_eq_iff]
      norm_num
    unfold rne
    rw [hfl]
    norm_num
  unfold quantize
  rw [norm_example]
  norm_num
  rw [hr]
  norm_num

/-- With $Q = 127$, every entry moves by at most $30/127$. -/
example (i : Fin 4) :
    |quantize 127 (![60, 1 / 5, -23 / 100, 1] : Fin 4 → ℝ) i - ![60, 1 / 5, -23 / 100, 1] i| ≤
      30 / 127 := by
  have h := abs_quantize_sub_le (Q := 127) (by norm_num) (![60, 1 / 5, -23 / 100, 1] : Fin 4 → ℝ) i
  rw [norm_example] at h
  norm_num at h ⊢
  exact h

/-- With $Q = 7$, the entry $1$ becomes $0$ as well. -/
example : quantize 7 (![60, 1 / 5, -23 / 100, 1] : Fin 4 → ℝ) 3 = 0 := by
  refine (quantize_eq_zero_iff (by norm_num) _ 3).2 ?_
  rw [norm_example]
  norm_num

end CSLibExtTest.Algorithms.Lean.AbsmaxQuantization
