/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.StatisticalGenetics.ExpressionLevelGeneticCorrelation
import Mathlib.Tactic.NormNum

/-!
# Tests for the expression-level genetic correlation between traits

With no genes the trait model is its non-mediated part plus the residual. Welch's statistic of the
estimates three and one with standard errors zero and two is one, and it is zero for equal
standard errors of zero. A zero correlation estimate gives a zero `t` statistic. The values of the
bundle are the Pearson correlation of the gene effects and Welch's statistic of the two
ascertained estimates.
-/

public section

namespace DomainsTest.Biology.StatisticalGenetics.ExpressionLevelGeneticCorrelation

open Matrix
open WantedExt.Biology.GeneticEffectImpactCorrelationWanted (snpCorrelation)
open Domains.Biology.StatisticalGenetics.ExpressionLevelCorrelation

example {n q : ℕ} (X : (i : Fin 0) → Matrix (Fin n) (Fin 0) ℝ) (βGE : (i : Fin 0) → Fin 0 → ℝ)
    (α : Fin 0 → ℝ) (Xalt : Matrix (Fin n) (Fin q) ℝ) (βalt : Fin q → ℝ) (ε : Fin n → ℝ) :
    traitModel (p := fun _ => 0) X βGE α Xalt βalt ε = Xalt *ᵥ βalt + ε := by
  simp [traitModel]

example : welchStatistic 3 1 0 2 = 1 := by
  have h : Real.sqrt ((0 : ℝ) ^ 2 + 2 ^ 2) = 2 := by
    rw [show (0 : ℝ) ^ 2 + 2 ^ 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [welchStatistic, h]
  norm_num

example (θ₁ θ₂ : ℝ) : welchStatistic θ₁ θ₂ 0 0 = 0 := by
  simp [welchStatistic]

example (M : ℕ) : correlationTStatistic M 0 = 0 := by
  simp [correlationTStatistic]

example {k n₁ n₂ q₁ q₂ M : ℕ} {p : Fin k → ℕ}
    (X₁ : (i : Fin k) → Matrix (Fin n₁) (Fin (p i)) ℝ)
    (X₂ : (i : Fin k) → Matrix (Fin n₂) (Fin (p i)) ℝ)
    (hX₁ : ∀ i, MathlibExt.Biology.StatisticalGenetics.LDScore.IsStandardized (X₁ i))
    (hX₂ : ∀ i, MathlibExt.Biology.StatisticalGenetics.LDScore.IsStandardized (X₂ i))
    (βGE : (i : Fin k) → Fin (p i) → ℝ) (α₁ α₂ : Fin k → ℝ)
    (Xalt₁ : Matrix (Fin n₁) (Fin q₁) ℝ) (Xalt₂ : Matrix (Fin n₂) (Fin q₂) ℝ)
    (βalt₁ : Fin q₁ → ℝ) (βalt₂ : Fin q₂ → ℝ) (ε₁ : Fin n₁ → ℝ) (ε₂ : Fin n₂ → ℝ)
    (a₁ a₂ : Fin M → ℝ) (S₁ S₂ : Finset (Fin M)) (s₂₁ s₁₂ : ℝ) :
    let r := (expressionLevelGeneticCorrelation X₁ X₂ hX₁ hX₂ βGE α₁ α₂ Xalt₁ Xalt₂ βalt₁ βalt₂
      ε₁ ε₂ a₁ a₂ S₁ S₂ s₂₁ s₁₂).1
    r.rhoGE = snpCorrelation k α₁ α₂ ∧
      r.welch = welchStatistic (ascertainedCorrelation S₁ a₁ a₂)
        (ascertainedCorrelation S₂ a₁ a₂) s₂₁ s₁₂ :=
  ⟨rfl, rfl⟩

end DomainsTest.Biology.StatisticalGenetics.ExpressionLevelGeneticCorrelation
