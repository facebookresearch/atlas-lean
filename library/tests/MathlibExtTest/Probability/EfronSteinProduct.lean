/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.EfronSteinProduct

/-! # Tests for `MathlibExt.Probability.EfronSteinProduct`

* Bounded differences: if changing the coordinate `i` changes `f` by at most `c i`, then the
  variance of `f` is at most `∑ i, c i ^ 2`.
* Every function of two Boolean coordinates satisfies the inequality, under any product of laws.
-/

namespace MathlibExtTest.EfronSteinProduct

open MeasureTheory ProbabilityTheory

-- Test section: the bounded-differences consequence, each coordinate variance being at most
-- `c i ^ 2` because `y ↦ f (update x i y)` takes values in `[f x - c i, f x + c i]`.
example {n : ℕ} {Ω : Fin n → Type*} [∀ i, MeasurableSpace (Ω i)] (μ : ∀ i, Measure (Ω i))
    [∀ i, IsProbabilityMeasure (μ i)] {f : (∀ i, Ω i) → ℝ} (hf : Measurable f)
    (hf2 : MemLp f 2 (Measure.pi μ)) (c : Fin n → ℝ)
    (hfc : ∀ x i y, |f (Function.update x i y) - f x| ≤ c i) :
    variance f (Measure.pi μ) ≤ ∑ i, c i ^ 2 := by
  refine (variance_le_sum_integral_variance_update μ hf hf2).trans
    (Finset.sum_le_sum fun i _ => ?_)
  have hbound : ∀ x, variance (fun y => f (Function.update x i y)) (μ i) ≤ c i ^ 2 := by
    intro x
    have h := variance_le_sq_of_bounded (μ := μ i) (X := fun y => f (Function.update x i y))
      (a := f x - c i) (b := f x + c i)
      (ae_of_all _ fun y => ⟨by linarith [(abs_le.1 (hfc x i y)).1],
        by linarith [(abs_le.1 (hfc x i y)).2]⟩)
      (hf.comp (measurable_update x)).aemeasurable
    calc _ ≤ ((f x + c i - (f x - c i)) / 2) ^ 2 := h
      _ = c i ^ 2 := by ring
  calc ∫ x, variance (fun y => f (Function.update x i y)) (μ i) ∂Measure.pi μ
      ≤ ∫ _x, c i ^ 2 ∂Measure.pi μ :=
        integral_mono_of_nonneg (ae_of_all _ fun x => variance_nonneg _ _) (integrable_const _)
          (ae_of_all _ hbound)
    _ = c i ^ 2 := by simp

-- Test section: two Boolean coordinates with arbitrary laws, and any real function.
example (μ : Fin 2 → Measure Bool) [∀ i, IsProbabilityMeasure (μ i)]
    (f : (Fin 2 → Bool) → ℝ) :
    variance f (Measure.pi μ) ≤
      ∑ i, ∫ x, variance (fun y => f (Function.update x i y)) (μ i) ∂Measure.pi μ := by
  have hf : Measurable f := measurable_of_countable f
  have hf2 : MemLp f 2 (Measure.pi μ) := by
    refine memLp_of_bounded (a := -∑ x, |f x|) (b := ∑ x, |f x|) (ae_of_all _ fun x => ?_)
      hf.aestronglyMeasurable 2
    have h := Finset.single_le_sum (f := fun x => |f x|) (fun x _ => abs_nonneg (f x))
      (Finset.mem_univ x)
    exact ⟨by linarith [neg_abs_le (f x)], by linarith [le_abs_self (f x)]⟩
  exact variance_le_sum_integral_variance_update μ hf hf2

end MathlibExtTest.EfronSteinProduct
