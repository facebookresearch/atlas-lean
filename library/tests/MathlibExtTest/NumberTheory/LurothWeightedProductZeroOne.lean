/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.LurothWeightedProductZeroOne
import Mathlib.Analysis.PSeries
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# One-digit instances of the weighted Lüroth zero–one law

The square threshold gives a null set; the linear threshold gives full measure.
-/

open Filter MeasureTheory MetaMathlibExt

private theorem oneWeight (Ψ : ℕ → ℝ) (hΨ : ∀ n, 2 ≤ Ψ n) :
    let E := {x ∈ Set.Ioc (0 : ℝ) 1 | ∃ᶠ n in atTop, Ψ n ≤ (lurothDigitSeq x n : ℝ)}
    (Summable (fun n => (Ψ n)⁻¹) → volume E = 0) ∧
      (¬ Summable (fun n => (Ψ n)⁻¹) → volume E = 1) := by
  have h := volume_lurothWeightedProduct_ge_zero_one (m := 1) (by decide) ![(1 : ℝ)]
    (fun i => by fin_cases i; norm_num) Ψ (fun n => by linarith [hΨ n])
    ⟨2, by norm_num, .of_forall hΨ⟩
  have hw : ![(1 : ℝ)] = fun _ : Fin 1 => (1 : ℝ) := funext fun i => by fin_cases i; rfl
  simpa [hw, Fin.prod_univ_one, one_div] using h

example : volume {x ∈ Set.Ioc (0 : ℝ) 1 |
    ∃ᶠ n : ℕ in atTop, ((n : ℝ) + 2) ^ 2 ≤ lurothDigitSeq x n} = 0 := by
  apply (oneWeight (fun n => ((n : ℝ) + 2) ^ 2)
    (fun n => by nlinarith [Nat.cast_nonneg (α := ℝ) n])).1
  have h : Summable (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) :=
    Real.summable_nat_pow_inv.mpr (by norm_num)
  simpa using (summable_nat_add_iff (f := fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) 2).2 h

example : volume {x ∈ Set.Ioc (0 : ℝ) 1 |
    ∃ᶠ n : ℕ in atTop, (n : ℝ) + 2 ≤ lurothDigitSeq x n} = 1 := by
  apply (oneWeight (fun n => (n : ℝ) + 2) (fun n => by linarith [Nat.cast_nonneg (α := ℝ) n])).2
  simpa using mt (summable_nat_add_iff (f := fun n : ℕ => (n : ℝ)⁻¹) 2).1
    Real.not_summable_natCast_inv
