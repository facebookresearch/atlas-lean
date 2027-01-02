/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import MathlibExt.Analysis.Complex.ZeroFreeEntireLinearIndependence

open Complex

/-- In two variables, `exp z₀`, `exp z₁` and `1` are linearly independent. -/
example : LinearIndependent ℂ
    (![fun z => exp (z 0), fun z => exp (z 1), fun _ => 1] : Fin 3 → (Fin 2 → ℂ) → ℂ) := by
  refine linearIndependent_of_differentiable_of_ne_zero (fun i => ?_) (fun i z => ?_) ?_
  · fin_cases i <;> dsimp <;> fun_prop
  · fin_cases i <;> simp
  · -- The values at `0` force the ratio `1`, which fails at `(1, 0)` or `(0, 1)`.
    intro i j hij c hc
    have h0 := congrFun hc 0
    have h1 := congrFun hc ![1, 0]
    have h2 := congrFun hc ![0, 1]
    have he : exp 1 ≠ 1 := by
      rw [← ofReal_one, ← ofReal_exp]
      exact_mod_cast (Real.one_lt_exp_iff.2 one_pos).ne'
    fin_cases i <;> fin_cases j <;> simp at hij h0 h1 h2 <;> grind

/-- Zeros must be excluded: the entire functions `1`, `z` and `1 + z` are pairwise not proportional,
but they are linearly dependent. -/
example : let g : Fin 3 → ℂ → ℂ := ![fun _ => 1, fun z => z, fun z => 1 + z]
    (∀ i, Differentiable ℂ (g i)) ∧ (Pairwise fun i j => ∀ c : ℂ, g i ≠ c • g j) ∧
      ¬ LinearIndependent ℂ g := by
  refine ⟨fun i => ?_, fun i j hij c hc => ?_, fun h => ?_⟩
  · fin_cases i <;> dsimp <;> fun_prop
  · have h0 := congrFun hc 0
    have h1 := congrFun hc 1
    fin_cases i <;> fin_cases j <;> simp at hij h0 h1 <;> grind
  · have h1 := Fintype.linearIndependent_iff.1 h ![1, 1, -1] (by
      ext z
      simp [Fin.sum_univ_three]) 0
    simp at h1
