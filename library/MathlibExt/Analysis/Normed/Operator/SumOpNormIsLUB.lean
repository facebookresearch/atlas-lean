/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Operator.NNNorm
public import Mathlib.Analysis.Normed.Module.RCLike.Real

/-!
# The sum of operator norms of finitely many functionals as a least upper bound

For continuous linear functionals `f 0, …, f (n-1)` on a real normed space, `∑ i, ‖f i‖` is the least
upper bound of `|∑ i, f i (x i)|` over all families `x` of vectors in the closed unit ball. This is the
operator norm of `(x i) ↦ ∑ i, f i (x i)` on the `ℓ^∞`-product.

## Main declarations

* `ContinuousLinearMap.isLUB_abs_sum_apply_sum_opNorm`
-/

@[expose] public section

open Finset ContinuousLinearMap

namespace ContinuousLinearMap

/-- For real continuous linear functionals `f i`, the least upper bound of `|∑ i, f i (x i)|` over
`‖x i‖ ≤ 1` is `∑ i, ‖f i‖`. -/
theorem isLUB_abs_sum_apply_sum_opNorm {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {n : ℕ} (f : Fin n → (X →L[ℝ] ℝ)) :
    IsLUB {t : ℝ | ∃ x : Fin n → X, (∀ i, ‖x i‖ ≤ 1) ∧
      t = |∑ i : Fin n, (f i) (x i)|} (∑ i : Fin n, ‖f i‖) := by
  refine ⟨fun t ht => ?_, fun b hb => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := ht
    calc |∑ i : Fin n, (f i) (x i)|
        ≤ ∑ i : Fin n, |(f i) (x i)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin n, ‖f i‖ * ‖x i‖ := by
          gcongr with i _
          exact_mod_cast (f i).le_opNorm (x i)
      _ ≤ ∑ i : Fin n, ‖f i‖ := by
          gcongr with i _
          exact mul_le_of_le_one_right (norm_nonneg _) (hx i)
  · apply le_of_forall_pos_lt_add
    intro ε hε
    have hδ : (0 : ℝ) < ε / (↑n + 1) := div_pos hε (by positivity)
    have key : ∀ i : Fin n, ∃ y : X, ‖y‖ ≤ 1 ∧
        (f i) y ≥ ‖f i‖ - ε / (↑n + 1) ∧ (f i) y ≥ 0 := by
      intro i
      have hr : ‖f i‖ - ε / (↑n + 1) < ‖f i‖ := sub_lt_self _ hδ
      obtain ⟨x, hxn, hxv⟩ := exists_lt_apply_of_lt_opNorm (f i) hr
      rw [Real.norm_eq_abs] at hxv
      by_cases hge : 0 ≤ (f i) x
      · exact ⟨x, le_of_lt hxn, by linarith [abs_of_nonneg hge], hge⟩
      · have hge : (f i) x < 0 := not_le.mp hge
        refine ⟨-x, by simp [norm_neg]; linarith, ?_, ?_⟩
        · rw [map_neg]
          have := abs_of_neg hge
          linarith
        · rw [map_neg]
          linarith
    choose y hy using key
    have hmem : |∑ i : Fin n, (f i) (y i)| ∈
        {t : ℝ | ∃ x : Fin n → X, (∀ i, ‖x i‖ ≤ 1) ∧
          t = |∑ i : Fin n, (f i) (x i)|} :=
      ⟨y, fun i => (hy i).1, rfl⟩
    have hle := hb hmem
    have hnn : (0 : ℝ) ≤ ∑ i : Fin n, (f i) (y i) :=
      Finset.sum_nonneg fun i _ => (hy i).2.2
    rw [abs_of_nonneg hnn] at hle
    have hlow : ∑ i : Fin n, (‖f i‖ - ε / (↑n + 1)) ≤ ∑ i : Fin n, (f i) (y i) :=
      Finset.sum_le_sum fun i _ => (hy i).2.1
    have hsub : ∑ i : Fin n, (‖f i‖ - ε / (↑n + 1)) =
        ∑ i : Fin n, ‖f i‖ - ↑n * (ε / (↑n + 1)) := by
      rw [Finset.sum_sub_distrib]
      congr 1
      simp [Finset.sum_const]
    rw [hsub] at hlow
    have hfrac : ↑n * (ε / (↑n + 1)) < ε := by
      have hn1 : (0 : ℝ) < ↑n + 1 := by positivity
      calc (↑n : ℝ) * (ε / (↑n + 1)) = ↑n * ε / (↑n + 1) := by ring
        _ < (↑n + 1) * ε / (↑n + 1) := by
            apply div_lt_div_of_pos_right _ hn1
            nlinarith
        _ = ε := by field_simp
    linarith

end ContinuousLinearMap
