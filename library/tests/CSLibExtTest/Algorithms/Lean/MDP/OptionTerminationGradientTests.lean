/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.OptionTerminationGradient
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for the gradient of an option's final state

* One state with a self-loop, `γ = 1/2` and termination probability `θ` at `θ = 1/2`. With
  termination on arrival the final-state probability is `γθ / (1 - γ(1 - θ)) = 1/3`, with
  derivative `γ(1 - γ) / (1 - γ(1 - θ))² = 4/9`. When the option may stop in its start state it is
  `θ / (1 - γ(1 - θ)) = 2/3`, with derivative `8/9`. The logarithmic formula with the factor
  `1 / (1 - θ)` gives `8/9` for both models: it is the derivative for the second, not for the
  first.
* Four states `0, 1, 2, 3` with `γ = 1`, termination probability `1/2` everywhere and moves
  `0 → 3`, `1 → 2`, `2 → 3`, `3 → 3`, started in `0` or `1` with weight `1/2` each. When the
  option may stop in its start state, the law of the final state is `(1/4, 1/4, 1/8, 3/8)`, and
  state `0` cannot be reached from the start state `1`. At `y = 0` the expanded second term of the
  gradient of the entropy has mean zero, while the sum of its quotient form over the start states
  that reach `0` is `1/24`. With termination on arrival the law is `(0, 0, 1/4, 3/4)`, and at
  `y = 2` the expanded term has mean zero while the quotient form gives `1/6`.
* With one state the entropy of the final state is constant, and both formulas for its
  derivative give `0`.
-/

open Matrix Finset

namespace Cslib.Algorithms.Lean.MarkovDecision.OptionTermination

/-! ### One state -/

-- A single state that moves to itself.
private def p₁ : Matrix Unit Unit ℝ := fun _ _ => 1

private theorem det₁ (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    (1 - (1 / 2 : ℝ) • p₁ * diagonal (1 - fun _ => t)).det ≠ 0 :=
  det_ne_zero_of_lt_one p₁ (1 / 2) (fun _ => t) (fun _ _ => zero_le_one)
    (fun _ => by simp [p₁]) (by norm_num) (fun _ => h1) (fun _ => by nlinarith)

private theorem arrival₁ :
    arrivalTermination p₁ (1 / 2) (fun _ => 1 / 2) = Matrix.of fun _ _ => (1 / 3 : ℝ) := by
  refine ((termination_recursion p₁ (1 / 2) _
    (det₁ (1 / 2) (by norm_num) (by norm_num))).2.1 _ ?_).symm
  ext i j
  simp [p₁, Matrix.mul_apply]
  norm_num

private theorem start₁ :
    startTermination p₁ (1 / 2) (fun _ => 1 / 2) = Matrix.of fun _ _ => (2 / 3 : ℝ) := by
  rw [(termination_recursion p₁ (1 / 2) _ (det₁ (1 / 2) (by norm_num) (by norm_num))).2.2.2.2,
    arrival₁]
  ext i j
  simp [Matrix.mul_apply]
  norm_num

private theorem visits₁ (x y : Unit) : arrivalVisits p₁ (1 / 2) (fun _ => 1 / 2) x y = 2 / 3 := by
  cases x
  cases y
  have h : arrivalTermination p₁ (1 / 2) (fun _ => 1 / 2) () () =
      arrivalVisits p₁ (1 / 2) (fun _ => 1 / 2) () () * (1 / 2) := by
    simp [arrivalTermination, Matrix.mul_diagonal]
  rw [arrival₁, Matrix.of_apply] at h
  linarith

private theorem startVisits₁ (x y : Unit) :
    startVisits p₁ (1 / 2) (fun _ => 1 / 2) x y = 4 / 3 := by
  cases x
  cases y
  have h : startTermination p₁ (1 / 2) (fun _ => 1 / 2) () () =
      startVisits p₁ (1 / 2) (fun _ => 1 / 2) () () * (1 / 2) := by
    simp [startTermination, Matrix.mul_diagonal]
  rw [start₁, Matrix.of_apply] at h
  linarith

-- With termination on arrival the derivative is `4/9`.
private theorem deriv_arrival₁ :
    HasDerivAt (fun t => arrivalTermination p₁ (1 / 2) (fun _ => t) () ()) (4 / 9) (1 / 2) := by
  convert (hasDerivAt_termination p₁ (1 / 2) (fun t _ => t) (fun _ => 1) (1 / 2)
    (fun _ => hasDerivAt_id' _) (det₁ (1 / 2) (by norm_num) (by norm_num)) () ()).1 using 1
  simp only [Finset.univ_unique, Finset.sum_singleton, visits₁, arrival₁, Matrix.of_apply]
  norm_num

-- When the option may stop in its start state the derivative is `8/9`.
example :
    HasDerivAt (fun t => startTermination p₁ (1 / 2) (fun _ => t) () ()) (8 / 9) (1 / 2) := by
  convert (hasDerivAt_termination p₁ (1 / 2) (fun t _ => t) (fun _ => 1) (1 / 2)
    (fun _ => hasDerivAt_id' _) (det₁ (1 / 2) (by norm_num) (by norm_num)) () ()).2.1 using 1
  simp only [Finset.univ_unique, Finset.sum_singleton, startVisits₁, arrival₁, Matrix.of_apply]
  norm_num

-- The logarithmic formula with the factor `1 / (1 - θ)` gives `8/9` from the start model, as
-- item 4 of `hasDerivAt_termination` says, and also `8/9` from the arrival model, which is not
-- the derivative `4/9` of the arrival model.
example : ∑ y : Unit, startTermination p₁ (1 / 2) (fun _ => 1 / 2) () y * (1 / (1 / 2)) *
      ((if y = () then 1 else 0) - startTermination p₁ (1 / 2) (fun _ => 1 / 2) y ()) /
        (1 - 1 / 2) = (8 / 9 : ℝ) ∧
    ∑ y : Unit, arrivalTermination p₁ (1 / 2) (fun _ => 1 / 2) () y * (1 / (1 / 2)) *
      ((if y = () then 1 else 0) - arrivalTermination p₁ (1 / 2) (fun _ => 1 / 2) y ()) /
        (1 - 1 / 2) = (8 / 9 : ℝ) ∧
    ¬ HasDerivAt (fun t => arrivalTermination p₁ (1 / 2) (fun _ => t) () ()) (8 / 9) (1 / 2) := by
  refine ⟨?_, ?_, fun h => ?_⟩
  · simp only [Finset.univ_unique, Finset.sum_singleton, start₁, Matrix.of_apply]
    norm_num
  · simp only [Finset.univ_unique, Finset.sum_singleton, arrival₁, Matrix.of_apply]
    norm_num
  · have := h.unique deriv_arrival₁
    norm_num at this

-- With one state, `γ = 1` and termination probability `θ`, the final state is always the start
-- state, the entropy of its law is `0`, and the formula of `hasDerivAt_final_entropy` gives `0`.
example : HasDerivAt (fun t => -∑ f : Unit,
    (∑ x : Unit, 1 * arrivalTermination p₁ 1 (fun _ => t) x f) *
      Real.log (∑ x : Unit, 1 * arrivalTermination p₁ 1 (fun _ => t) x f)) 0 (1 / 2) := by
  have h := (hasDerivAt_final_entropy p₁ (fun _ _ => zero_le_one) (fun _ => by simp [p₁])
    (fun t _ => t) (fun _ => 1) (1 / 2) (fun _ => hasDerivAt_id' _) (fun _ => by norm_num)
    (fun _ => by norm_num) (fun _ => 1) (fun _ => zero_le_one)
    (fun t f => ∑ x : Unit, 1 * arrivalTermination p₁ 1 (fun _ => t) x f)
    (fun t f => ∑ x : Unit, 1 * startTermination p₁ 1 (fun _ => t) x f)
    (fun _ _ => rfl) (fun _ _ => rfl)).1
  have hP : ∀ x f, arrivalTermination p₁ 1 (fun _ => 1 / 2) x f = 1 := by
    intro x f
    have hrow := sum_arrivalTermination p₁ (fun _ => by simp [p₁]) (fun _ => 1 / 2)
      (det_ne_zero_of_lt_one p₁ 1 (fun _ => 1 / 2) (fun _ _ => zero_le_one)
        (fun _ => by simp [p₁]) zero_le_one (fun _ => by norm_num) (fun _ => by norm_num)) x
    simpa only [Finset.univ_unique, Finset.sum_singleton] using hrow
  convert h using 1
  simp only [Finset.univ_unique, Finset.sum_singleton, hP, one_mul, Real.log_one, sub_self,
    mul_zero, neg_zero]

/-! ### Four states -/

-- Moves `0 → 3`, `1 → 2`, `2 → 3` and `3 → 3`.
private def p₄ : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![0, 0, 0, 1], ![0, 0, 1, 0], ![0, 0, 0, 1], ![0, 0, 0, 1]]

private theorem p₄_nonneg : ∀ x y, 0 ≤ p₄ x y := by
  intro x y
  fin_cases x <;> fin_cases y <;> simp [p₄]

private theorem p₄_sum : ∀ x, ∑ y, p₄ x y = 1 := by
  intro x
  fin_cases x <;> simp [p₄, Fin.sum_univ_four]

-- The final-state probabilities with termination on arrival, `γ = 1` and termination probability
-- `1/2` everywhere.
private noncomputable def P₄ : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![0, 0, 0, 1], ![0, 0, 1 / 2, 1 / 2], ![0, 0, 0, 1], ![0, 0, 0, 1]]

private theorem arrival₄ : arrivalTermination p₄ 1 (fun _ => 1 / 2) = P₄ := by
  have hdet := det_ne_zero_of_lt_one p₄ 1 (fun _ => 1 / 2) p₄_nonneg (fun x => (p₄_sum x).le)
    zero_le_one (fun _ => by norm_num) (fun _ => by norm_num)
  refine ((termination_recursion p₄ 1 _ hdet).2.1 _ ?_).symm
  ext i j
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, Fin.sum_univ_four,
    smul_eq_mul, one_mul]
  fin_cases i <;> fin_cases j <;> norm_num [p₄, P₄]

-- Weight `1/2` on the start states `0` and `1`.
private noncomputable def d₄ : Fin 4 → ℝ := ![1 / 2, 1 / 2, 0, 0]

-- The law of the final state: `(0, 0, 1/4, 3/4)`.
private noncomputable def m₄ (f : Fin 4) : ℝ := ∑ x, d₄ x * P₄ x f

private theorem m₄_eq (f : Fin 4) : m₄ f = ![0, 0, 1 / 4, 3 / 4] f := by
  fin_cases f <;> simp [m₄, d₄, P₄, Fin.sum_univ_four] <;> norm_num

-- With termination on arrival, the expanded second term has mean zero at `y = 2`, by
-- `hasDerivAt_final_entropy`.
example : ∑ x, d₄ x * (P₄ x 2 - ∑ f, P₄ 2 f * P₄ x f * m₄ 2 / m₄ f) = 0 := by
  have h := (hasDerivAt_final_entropy p₄ p₄_nonneg p₄_sum (fun _ _ => 1 / 2) (fun _ => 0) 0
    (fun _ => hasDerivAt_const _ _) (fun _ => by norm_num) (fun _ => by norm_num) d₄
    (fun x => by fin_cases x <;> simp [d₄])
    (fun _ f => ∑ x, d₄ x * arrivalTermination p₄ 1 (fun _ => 1 / 2) x f)
    (fun _ f => ∑ x, d₄ x * startTermination p₄ 1 (fun _ => 1 / 2) x f)
    (fun _ _ => rfl) (fun _ _ => rfl)).2.2.2 2
  rw [arrival₄] at h
  exact h

-- With termination on arrival, the quotient form summed over the start states from which `2` has
-- positive probability is `1/6`: leaving out the start state `0`, from which `2` cannot be
-- reached, changes the result.
example : ∑ x, (if P₄ x 2 = 0 then 0 else
    d₄ x * P₄ x 2 * (1 - ∑ f, P₄ 2 f * P₄ x f * m₄ 2 / (m₄ f * P₄ x 2)) ) = 1 / 6 := by
  simp [Fin.sum_univ_four, m₄_eq, P₄, d₄]
  norm_num

-- The final-state probabilities when the option may stop in its start state.
private noncomputable def S₄ : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![1 / 2, 0, 0, 1 / 2], ![0, 1 / 2, 1 / 4, 1 / 4], ![0, 0, 1 / 2, 1 / 2],
    ![0, 0, 0, 1]]

private theorem start₄ : startTermination p₄ 1 (fun _ => 1 / 2) = S₄ := by
  have hdet := det_ne_zero_of_lt_one p₄ 1 (fun _ => 1 / 2) p₄_nonneg (fun x => (p₄_sum x).le)
    zero_le_one (fun _ => by norm_num) (fun _ => by norm_num)
  rw [(termination_recursion p₄ 1 _ hdet).2.2.2.2, arrival₄]
  ext i j
  simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> norm_num [P₄, S₄, diagonal_apply]

-- The law of the final state: `(1/4, 1/4, 1/8, 3/8)`.
private noncomputable def n₄ (f : Fin 4) : ℝ := ∑ x, d₄ x * S₄ x f

private theorem n₄_eq (f : Fin 4) : n₄ f = ![1 / 4, 1 / 4, 1 / 8, 3 / 8] f := by
  fin_cases f <;> simp [n₄, d₄, S₄, Fin.sum_univ_four] <;> norm_num

-- When the option may stop in its start state, the expanded second term has mean zero at `y = 0`,
-- by `hasDerivAt_final_entropy`.
example : ∑ x, d₄ x * (S₄ x 0 - ∑ f, S₄ 0 f * S₄ x f * n₄ 0 / n₄ f) = 0 := by
  have h := (hasDerivAt_final_entropy p₄ p₄_nonneg p₄_sum (fun _ _ => 1 / 2) (fun _ => 0) 0
    (fun _ => hasDerivAt_const _ _) (fun _ => by norm_num) (fun _ => by norm_num) d₄
    (fun x => by fin_cases x <;> simp [d₄])
    (fun _ f => ∑ x, d₄ x * arrivalTermination p₄ 1 (fun _ => 1 / 2) x f)
    (fun _ f => ∑ x, d₄ x * startTermination p₄ 1 (fun _ => 1 / 2) x f)
    (fun _ _ => rfl) (fun _ _ => rfl)).2.2.1 0
  rw [start₄] at h
  exact h

-- The quotient form summed over the start states from which `0` has positive probability is
-- `1/24`: leaving out the start state `1`, from which `0` cannot be reached, changes the result.
example : ∑ x, (if S₄ x 0 = 0 then 0 else
    d₄ x * S₄ x 0 * (1 - ∑ f, S₄ 0 f * S₄ x f * n₄ 0 / (n₄ f * S₄ x 0))) = 1 / 24 := by
  simp [Fin.sum_univ_four, n₄_eq, S₄, d₄]
  norm_num

end Cslib.Algorithms.Lean.MarkovDecision.OptionTermination
