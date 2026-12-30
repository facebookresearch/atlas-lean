/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.WeightedRademacherFirstMoment
import Mathlib.Tactic

/-!
# Tests for the first absolute moment of a weighted Rademacher sum

* For $v = (1, 1)$ the mean of $|\varepsilon_1 + \varepsilon_2|$ is $1$, and the inequality is an
  equality.
* For two weights $a$ and $b$,
  $\sqrt{a^2 + b^2} \le \sqrt 2\, \mathbb{E}\,|\varepsilon_1 a + \varepsilon_2 b|$.
* The inequality holds with no signs at all, $k = 0$.

Every hypothesis is proved.
-/

namespace MathlibExtTest.WeightedRademacherFirstMoment

open MeasureTheory
open MathlibExt.Analysis.RademacherEnfloTypeWanted.RademacherEnfloType
open MathlibExt.Probability.WeightedRademacherFirstMoment

-- The two signs, listed as Boolean values.
private def bs : Bool ≃ ({-1, 1} : Set ℤ) where
  toFun b := if b then ⟨1, by simp⟩ else ⟨-1, by simp⟩
  invFun s := decide ((s : ℤ) = 1)
  left_inv b := by cases b <;> rfl
  right_inv s := by
    obtain ⟨s, hs | hs⟩ := s
    · subst hs
      rfl
    · rw [Set.mem_singleton_iff] at hs
      subst hs
      rfl

-- A sum over the two signs.
private lemma sum_signs {M : Type*} [AddCommMonoid M] (g : ({-1, 1} : Set ℤ) → M) :
    ∑ s, g s = g ⟨1, by simp⟩ + g ⟨-1, by simp⟩ := by
  rw [← Fintype.sum_equiv bs (fun b => g (bs b)) g (fun _ => rfl), Fintype.sum_bool]
  rfl

-- The mean of the absolute sum of two signs is 1.
private lemma integral_abs_two :
    ∫ ε, |∑ j, signReal (ε j) * (![1, 1] : Fin 2 → ℝ) j|
      ∂rademacherProductDistribution (Fin 2) = 1 := by
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ => abs_nonneg _)
    Measurable.of_discrete.aestronglyMeasurable, lintegral_rademacherProductDistribution,
    ← Fintype.sum_equiv (piFinTwoEquiv fun _ => ({-1, 1} : Set ℤ)).symm _ _ (fun _ => rfl),
    Fintype.sum_prod_type, sum_signs, sum_signs, sum_signs]
  simp only [piFinTwoEquiv_symm_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, signReal]
  norm_num

/-- For $v = (1, 1)$ both sides are equal to $\sqrt 2$: the constant $\sqrt 2$ cannot be lowered. -/
example :
    √(∑ j, (![1, 1] : Fin 2 → ℝ) j ^ 2) =
      √2 * ∫ ε, |∑ j, signReal (ε j) * (![1, 1] : Fin 2 → ℝ) j|
        ∂rademacherProductDistribution (Fin 2) := by
  rw [integral_abs_two, Fin.sum_univ_two]
  norm_num

/-- For two weights $a$ and $b$,
$\sqrt{a^2 + b^2} \le \sqrt 2\, \mathbb{E}\,|\varepsilon_1 a + \varepsilon_2 b|$. -/
example (a b : ℝ) :
    √(a ^ 2 + b ^ 2) ≤
      √2 * ∫ ε, |signReal (ε 0) * a + signReal (ε 1) * b|
        ∂rademacherProductDistribution (Fin 2) := by
  have h := sqrt_sum_sq_le_sqrt_two_mul_integral_abs ![a, b]
  simpa [Fin.sum_univ_two] using h

/-- With no signs, $k = 0$, the inequality holds. -/
example (v : Fin 0 → ℝ) :
    √(∑ j, v j ^ 2) ≤
      √2 * ∫ ε, |∑ j, signReal (ε j) * v j| ∂rademacherProductDistribution (Fin 0) :=
  sqrt_sum_sq_le_sqrt_two_mul_integral_abs v

end MathlibExtTest.WeightedRademacherFirstMoment
