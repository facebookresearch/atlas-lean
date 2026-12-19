/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Calculus.FoldZeros
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Positivity

/-! Tests for `MathlibExt.Analysis.Calculus.FoldZeros`, on the fold of `x² - μ` at `c = 0`
(`F₀ x = x²`, `B = 1`): near `0`, the zeros are `-√μ` and `√μ` for small `μ > 0`, `0` alone for
`μ = 0`, and none for small `μ < 0`. The two zeros are identified from the theorem's conclusion,
so a wrong sign condition in the theorem would make the test fail. -/

@[expose] public section

open Set

namespace MathlibExtTest.Analysis.Calculus.FoldZeros

open MathlibExt.Analysis.Calculus.FoldZeros

private theorem deriv_sq : deriv (fun x : ℝ => x ^ 2) = fun x => 2 * x := by
  funext x
  simp

private theorem deriv_deriv_sq : deriv (deriv fun x : ℝ => x ^ 2) 0 = 2 := by
  rw [deriv_sq]
  simp

-- The fold of `x² - μ` near `0`.
example : ∃ δ > 0, ∃ η > 0, {x ∈ Ioo (-δ) δ | x ^ 2 = 0} = {0} ∧
    (∀ μ, 0 < μ → μ < η → {x ∈ Ioo (-δ) δ | x ^ 2 - μ = 0} = {-√μ, √μ}) ∧
    (∀ μ, -η < μ → μ < 0 → {x ∈ Ioo (-δ) δ | x ^ 2 - μ = 0} = ∅) := by
  obtain ⟨δ, hδ, -, η, hη, hsingle, h⟩ := saddle_node_zeros (F₀ := fun x : ℝ => x ^ 2)
    (B := fun _ => 1) (c := 0) one_pos (contDiff_id.pow 2) contDiff_const (by simp)
    (by simp) (by rw [deriv_deriv_sq]; norm_num) one_ne_zero
  simp only [zero_sub, zero_add, mul_one, deriv_deriv_sq] at hsingle h
  refine ⟨δ, hδ, η, hη, hsingle, fun μ hμ hμη => ?_, fun μ hμ hμ0 => ?_⟩
  · obtain ⟨a, ha, b, hb, hab, -⟩ :=
      (h μ (by rw [abs_of_pos hμ]; exact hμη) hμ.ne').1 (by positivity)
    have hza : a ^ 2 - μ = 0 := by
      have : a ∈ {x ∈ Ioo (-δ) δ | x ^ 2 - μ = 0} := by rw [hab]; exact Or.inl rfl
      exact this.2
    have hzb : b ^ 2 - μ = 0 := by
      have : b ∈ {x ∈ Ioo (-δ) δ | x ^ 2 - μ = 0} := by rw [hab]; exact Or.inr rfl
      exact this.2
    have ha' : a = -√μ := by
      have : √μ = -a := by
        rw [show μ = a ^ 2 by linarith, Real.sqrt_sq_eq_abs, abs_of_neg ha.2]
      linarith
    have hb' : b = √μ := by
      rw [show μ = b ^ 2 by linarith, Real.sqrt_sq_eq_abs, abs_of_pos hb.1]
    rw [hab, ha', hb']
  · exact (h μ (by rw [abs_of_neg hμ0]; linarith) hμ0.ne).2 (by nlinarith)

end MathlibExtTest.Analysis.Calculus.FoldZeros
