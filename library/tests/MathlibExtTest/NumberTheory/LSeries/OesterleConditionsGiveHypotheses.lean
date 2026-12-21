/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LSeries.OesterleConditionsGiveHypotheses

/-! Tests for `MathlibExt.NumberTheory.LSeries.OesterleConditionsGiveHypotheses`. -/

open MetaMathlibExt MetaMathlibExt.OesterleFundamentalIdentity
open scoped LSeries.notation

namespace OesterleConditionsGiveHypothesesTest

#check @oesterle_conditions_give_hypotheses

/-- Applied to `F(s) = (s - 1)³`, whose value and first two derivatives at `s = 1` vanish, the
theorem gives an entire `F₁` with `(s - 1)³ = (s - 1)³ F₁(s)`. -/
example {M : ℝ} {ψ : ℕ → ℂ}
    (hC1ψ : ∀ n : ℕ, n ≠ 0 → ‖ψ n‖ ≤ √(n : ℝ) * zetaTwoSqCoeffs n)
    (hC4 : ∃ (V : Set ℂ) (Ψ' : ℂ → ℂ), IsOpen V ∧ {s : ℂ | 1 ≤ s.re} ⊆ V ∧
      DifferentiableOn ℂ Ψ' V ∧ (∀ s : ℂ, 1 < s.re → Ψ' s = LSeries ψ s) ∧
      RapidDecayInStrips (fun s => (M : ℂ) ^ s * Complex.Gamma s ^ 2 * Ψ' s) (Set.Ici 1) ∧
      Ψ' 1 = 0 ∧ deriv Ψ' 1 ≠ 0)
    {d : ℕ}
    (hD : ImaginaryQuadraticDiscriminant.IsFundamentalImaginaryQuadraticDiscriminant (-(d : ℤ)))
    (hd : 4 < d) {g : ℕ → ℂ}
    (hC1g : ∀ n : ℕ, n ≠ 0 → ‖g n‖ ≤ √(n : ℝ) *
      ((AbsMoebiusKronecker.nu (-(d : ℤ)) ⍟ AbsMoebiusKronecker.nu (-(d : ℤ))) n : ℝ)) :
    ∃ F₁ : ℂ → ℂ, Differentiable ℂ F₁ ∧ ∀ s : ℂ, (s - 1) ^ 3 = (s - 1) ^ 3 * F₁ s :=
  ((oesterle_conditions_give_hypotheses hC1ψ hC4).2 d hD hd g (fun s => (s - 1) ^ 3) hC1g
    (by fun_prop) (by
      intro k hk
      interval_cases k
      · simp
      · simp
      · have h : deriv (fun s : ℂ => (s - 1) ^ 3) = fun s => 3 * (s - 1) ^ 2 := by
          funext s; simp
        simp [iteratedDeriv_succ, h])).2.2.2

end OesterleConditionsGiveHypothesesTest
