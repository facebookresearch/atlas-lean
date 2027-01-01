/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.MvPolynomial.CountableNonvanishing
import Mathlib.Analysis.Real.Cardinality

/-!
# Tests for the common points of nonvanishing

Some real point lies on no hyperplane with rational coefficients, and over the rational numbers, a
countable field, the conclusion fails.
-/

@[expose] public section

namespace MvPolynomial

-- Some point of the real plane lies on no line with rational coefficients.
example : ∃ x y : ℝ, ∀ a b c : ℚ, ¬(a = 0 ∧ b = 0) → (a : ℝ) * x + b * y ≠ c := by
  let p (t : ℚ × ℚ × ℚ) : MvPolynomial (Fin 2) ℝ :=
    C (t.1 : ℝ) * X 0 + C (t.2.1 : ℝ) * X 1 - C (t.2.2 : ℝ)
  have hp (t : ℚ × ℚ × ℚ) (a : Fin 2 → ℝ) : eval a (p t) = t.1 * a 0 + t.2.1 * a 1 - t.2.2 := by
    simp [p]
  obtain ⟨a, ha⟩ := exists_forall_eval_ne_zero_of_countable
    (S := p '' {t | ¬(t.1 = 0 ∧ t.2.1 = 0)}) ((Set.to_countable _).image p) (by
      rintro ⟨t, ht, h⟩
      have h₀ := hp t ![0, 0]
      have h₁ := hp t ![1, 0]
      have h₂ := hp t ![0, 1]
      rw [h, map_zero] at h₀ h₁ h₂
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h₀ h₁ h₂
      exact ht ⟨by exact_mod_cast (by linarith : (t.1 : ℝ) = 0),
        by exact_mod_cast (by linarith : (t.2.1 : ℝ) = 0)⟩)
  refine ⟨a 0, a 1, fun r s t h₀ h ↦ ha (p (r, s, t)) ⟨_, h₀, rfl⟩ ?_⟩
  rw [hp, h, sub_self]

-- Over the countable field of the rational numbers, every point is a zero of some `X - c`.
example : ¬∃ a : Unit → ℚ, ∀ p ∈ Set.range fun c : ℚ ↦ (X () - C c : MvPolynomial Unit ℚ),
    eval a p ≠ 0 := fun ⟨a, ha⟩ ↦ ha _ ⟨a (), rfl⟩ (by simp)

end MvPolynomial
