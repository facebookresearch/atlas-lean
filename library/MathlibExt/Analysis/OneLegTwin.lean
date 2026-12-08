/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Numerical.LinearMultistep
import Mathlib.Algebra.BigOperators.Field

/-!
# One-leg twin of a linear multistep method

For the autonomous equation `y' = f(y)`, the one-leg twin of a linear `k`-step method
evaluates `f` once per step, at the weighted mean of the window when `σ(1) ≠ 0`.
This module defines the one-leg step relation `IsOneLegStep` and proves
`oneLegTwin_normalization_and_scaling`: when `σ(1) ≠ 0`, dividing both coefficient
lists by `s = σ(1)` preserves admissibility and makes the right-hand weight sum `1`,
giving the normalized step equation; the step is unchanged by simultaneous nonzero
scaling of both lists; and both presentations of the trapezium rule give the
implicit midpoint rule.

## References

* E. Süli, *Numerical Solution of Ordinary Differential Equations*, Oxford lecture notes,
  2 March 2022, §5, (95)–(96) and the trapezium example,
  <https://people.maths.ox.ac.uk/suli/nsodes.pdf>
* E. Hairer and G. Wanner, *Solving Ordinary Differential Equations II*, 2nd edition,
  Springer, 1996, §V.6, (6.5)–(6.6), <https://doi.org/10.1007/978-3-642-05221-7>
-/

@[expose] public section

namespace MathlibExt.Analysis.Numerical

open scoped BigOperators

/-- The one-leg step relation for the autonomous equation `y' = f(y)`, with
normalizing weight sum `s = ∑ j, β j`. Writing `A = ∑ j, α j * y (n + j)` and
`B = ∑ j, β j * y (n + j)`, the window `y n, …, y (n + k)` is a step exactly when
`A = h * s * f (B / s)`. It evaluates `f` once, at `B / s`, a normalized weighted combination
when `s ≠ 0`. At `s = 0`, Lean uses `0` for `B / s` by convention. -/
def IsOneLegStep (k : ℕ) (α β : Fin (k + 1) → ℝ) (f : ℝ → ℝ) (h : ℝ)
    (y : ℕ → ℝ) (n : ℕ) : Prop :=
  (∑ j, α j * y (n + j.val)) =
    h * (∑ j, β j) * f ((∑ j, β j * y (n + j.val)) / (∑ j, β j))

/-- **One-leg twin of a linear multistep method.** For admissible coefficients of a
linear `k`-step method and `s = σ(1) ≠ 0`, dividing both coefficient lists by `s`
preserves admissibility and makes the right-hand weight sum `1`. The one-leg step is
`∑ α_j y_{n+j} = h s f((∑ β_j y_{n+j}) / s)`, equivalently the normalized equation
`∑ (α_j / s) y_{n+j} = h f(∑ (β_j / s) y_{n+j})`. It contains a single evaluation
point for `f`. For `s = 1` the divisions and the factor `s` disappear.

Simultaneous multiplication of both coefficient lists by any nonzero real number
preserves the step relation. Trapezium with coefficients `(-1, 1)`, `(1/2, 1/2)`,
and its scaled presentation `(-2, 2)`, `(1, 1)`, both give implicit midpoint.
No positivity of `s` or the weights, regularity of `f`, or implicit solvability is assumed.

See E. Süli, *Numerical Solution of Ordinary Differential Equations*, Oxford lecture notes,
2 March 2022, §5, (95)–(96) and the trapezium example,
<https://people.maths.ox.ac.uk/suli/nsodes.pdf>; E. Hairer and G. Wanner,
*Solving Ordinary Differential Equations II*, 2nd edition, Springer, 1996,
§V.6, (6.5)–(6.6), <https://doi.org/10.1007/978-3-642-05221-7>. -/
public theorem oneLegTwin_normalization_and_scaling
    (k : ℕ) (hk : 0 < k) (α β : Fin (k + 1) → ℝ)
    (hα : α (Fin.last k) ≠ 0) (h₀ : α 0 ≠ 0 ∨ β 0 ≠ 0)
    (hs : (linearMultistepMethod k hk α β hα h₀).sigma.eval 1 ≠ 0) :
    let s := (linearMultistepMethod k hk α β hα h₀).sigma.eval 1
    (∑ j, β j / s) = 1 ∧
    α (Fin.last k) / s ≠ 0 ∧ (α 0 / s ≠ 0 ∨ β 0 / s ≠ 0) ∧
    ∀ (f : ℝ → ℝ) (h : ℝ) (y : ℕ → ℝ) (n : ℕ),
      (IsOneLegStep k α β f h y n ↔
        (∑ j, (α j / s) * y (n + j.val)) =
          h * f (∑ j, (β j / s) * y (n + j.val))) ∧
      (IsOneLegStep k (fun j => α j / s) (fun j => β j / s) f h y n ↔
        IsOneLegStep k α β f h y n) ∧
      (s = 1 → (IsOneLegStep k α β f h y n ↔
        (∑ j, α j * y (n + j.val)) = h * f (∑ j, β j * y (n + j.val)))) ∧
      (∀ (c : ℝ), c ≠ 0 →
        (∑ j, c * β j) ≠ 0 ∧
        (IsOneLegStep k (fun j => c * α j) (fun j => c * β j) f h y n ↔
          IsOneLegStep k α β f h y n)) ∧
      (IsOneLegStep 1 (fun j => if j = 0 then -1 else 1)
        (fun _ => (1 / 2 : ℝ)) f h y n ↔
        y (n + 1) - y n = h * f ((1 / 2 : ℝ) * (y (n + 1) + y n))) ∧
      (IsOneLegStep 1 (fun j => if j = 0 then -2 else 2)
        (fun _ => (1 : ℝ)) f h y n ↔
        y (n + 1) - y n = h * f ((1 / 2 : ℝ) * (y (n + 1) + y n)))
    := by
  intro s
  have hSe : (linearMultistepMethod k hk α β hα h₀).sigma.eval 1 = ∑ j, β j :=
    LinearMultistepData.sigma_eval_one
  have hSs : s = ∑ j, β j := LinearMultistepData.sigma_eval_one
  have hs0 : s ≠ 0 := hs
  have hS0 : (∑ j, β j) ≠ 0 := by
    rw [← hSe]
    exact hs
  have hsum1 : (∑ j, β j / s) = 1 := by
    rw [← Finset.sum_div, ← hSs, div_self hs0]
  refine ⟨hsum1, div_ne_zero hα hs0, ?_, ?_⟩
  · exact h₀.imp (fun h => div_ne_zero h hs0) (fun h => div_ne_zero h hs0)
  · intro f h y n
    have hA : (∑ j, (α j / s) * y (n + j.val)) =
        (∑ j, α j * y (n + j.val)) / s := by
      simp only [div_mul_eq_mul_div, ← Finset.sum_div]
    have hB : (∑ j, (β j / s) * y (n + j.val)) =
        (∑ j, β j * y (n + j.val)) / s := by
      simp only [div_mul_eq_mul_div, ← Finset.sum_div]
    have ha : IsOneLegStep k α β f h y n ↔
        (∑ j, (α j / s) * y (n + j.val)) =
          h * f (∑ j, (β j / s) * y (n + j.val)) := by
      rw [hA, hB]
      simp only [IsOneLegStep]
      rw [← hSs, div_eq_iff hs0]
      constructor <;> intro hxy <;> rw [hxy] <;> ring
    have hb : IsOneLegStep k (fun j => α j / s) (fun j => β j / s) f h y n ↔
        IsOneLegStep k α β f h y n := by
      have hnorm : IsOneLegStep k (fun j => α j / s) (fun j => β j / s) f h y n ↔
          (∑ j, (α j / s) * y (n + j.val)) =
            h * f (∑ j, (β j / s) * y (n + j.val)) := by
        simp only [IsOneLegStep, hsum1, mul_one, div_one]
      exact hnorm.trans ha.symm
    have hc : s = 1 →
        (IsOneLegStep k α β f h y n ↔
          (∑ j, α j * y (n + j.val)) = h * f (∑ j, β j * y (n + j.val))) := by
      intro hs1
      have hS1 : (∑ j, β j) = 1 := hSs.symm.trans hs1
      simp only [IsOneLegStep, hS1, mul_one, div_one]
    have hd : ∀ (c : ℝ), c ≠ 0 →
        (∑ j, c * β j) ≠ 0 ∧
        (IsOneLegStep k (fun j => c * α j) (fun j => c * β j) f h y n ↔
          IsOneLegStep k α β f h y n) := by
      intro c hc0
      have hSc : (∑ j, c * β j) = c * (∑ j, β j) := (Finset.mul_sum _ _ _).symm
      have hSc0 : (∑ j, c * β j) ≠ 0 := by
        rw [hSc]
        exact mul_ne_zero hc0 hS0
      have hAc : (∑ j, (c * α j) * y (n + j.val)) =
          c * (∑ j, α j * y (n + j.val)) := by
        simp only [Finset.mul_sum, mul_assoc]
      have hBc : (∑ j, (c * β j) * y (n + j.val)) =
          c * (∑ j, β j * y (n + j.val)) := by
        simp only [Finset.mul_sum, mul_assoc]
      have hfactor : h * (c * (∑ j, β j)) *
          f ((∑ j, β j * y (n + j.val)) / (∑ j, β j)) =
          c * (h * (∑ j, β j) * f ((∑ j, β j * y (n + j.val)) / (∑ j, β j))) := by
        ring
      have hscaled : IsOneLegStep k (fun j => c * α j) (fun j => c * β j) f h y n ↔
          c * (∑ j, α j * y (n + j.val)) =
            c * (h * (∑ j, β j) * f ((∑ j, β j * y (n + j.val)) / (∑ j, β j))) := by
        simp only [IsOneLegStep, hAc, hBc, hSc, mul_div_mul_left _ _ hc0, hfactor]
      refine ⟨hSc0, hscaled.trans ?_⟩
      exact (mul_right_injective₀ hc0).eq_iff.trans Iff.rfl
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    have he : IsOneLegStep 1 (fun j => if j = 0 then -1 else 1)
        (fun _ => (1 / 2 : ℝ)) f h y n ↔
        y (n + 1) - y n = h * f ((1 / 2 : ℝ) * (y (n + 1) + y n)) := by
      have hAe : (∑ j : Fin (1 + 1), (if j = 0 then (-1 : ℝ) else 1) * y (n + j.val)) =
          y (n + 1) - y n := by
        change (∑ j : Fin 2, (if j = 0 then (-1 : ℝ) else 1) * y (n + j.val)) = _
        rw [Fin.sum_univ_two]
        simp only [ite_true, h10, ite_false, Fin.val_zero, Fin.val_one, add_zero]
        ring
      have hSe2 : (∑ _ : Fin (1 + 1), (1 / 2 : ℝ)) = 1 := by
        change (∑ _ : Fin 2, (1 / 2 : ℝ)) = _
        rw [Fin.sum_univ_two]
        norm_num
      have hBe : (∑ j : Fin (1 + 1), (1 / 2 : ℝ) * y (n + j.val)) =
          (1 / 2 : ℝ) * (y (n + 1) + y n) := by
        change (∑ j : Fin 2, (1 / 2 : ℝ) * y (n + j.val)) = _
        rw [Fin.sum_univ_two]
        simp only [Fin.val_zero, Fin.val_one, add_zero]
        ring
      simp only [IsOneLegStep, hAe, hSe2, hBe, mul_one, div_one]
    have hf : IsOneLegStep 1 (fun j => if j = 0 then -2 else 2)
        (fun _ => (1 : ℝ)) f h y n ↔
        y (n + 1) - y n = h * f ((1 / 2 : ℝ) * (y (n + 1) + y n)) := by
      have hAf : (∑ j : Fin (1 + 1), (if j = 0 then (-2 : ℝ) else 2) * y (n + j.val)) =
          2 * (y (n + 1) - y n) := by
        change (∑ j : Fin 2, (if j = 0 then (-2 : ℝ) else 2) * y (n + j.val)) = _
        rw [Fin.sum_univ_two]
        simp only [ite_true, h10, ite_false, Fin.val_zero, Fin.val_one, add_zero]
        ring
      have hSf : (∑ _ : Fin (1 + 1), (1 : ℝ)) = 2 := by
        change (∑ _ : Fin 2, (1 : ℝ)) = _
        rw [Fin.sum_univ_two]
        norm_num
      have hBf : (∑ j : Fin (1 + 1), (1 : ℝ) * y (n + j.val)) = y n + y (n + 1) := by
        change (∑ j : Fin 2, (1 : ℝ) * y (n + j.val)) = _
        rw [Fin.sum_univ_two]
        simp only [one_mul, Fin.val_zero, Fin.val_one, add_zero]
      have hM : (y n + y (n + 1)) / 2 = (1 / 2 : ℝ) * (y (n + 1) + y n) := by ring
      have hR : h * 2 * f ((1 / 2 : ℝ) * (y (n + 1) + y n)) =
          2 * (h * f ((1 / 2 : ℝ) * (y (n + 1) + y n))) := by ring
      have h2 : (2 : ℝ) ≠ 0 := by norm_num
      simp only [IsOneLegStep, hAf, hSf, hBf, hM, hR, (mul_right_injective₀ h2).eq_iff]
    exact ⟨ha, hb, hc, hd, he, hf⟩

end MathlibExt.Analysis.Numerical
