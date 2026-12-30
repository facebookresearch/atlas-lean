/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.SelfPlayFineTuning

/-!
# Tests for self-play fine-tuning

Two answers, the data $p = (4/5, 1/5)$ and the start $q_0 = (1/5, 4/5)$.

* The rewards that maximize the objective are those with $f(1) - f(2) = \log 16$.
* $\beta = 1$: one step gives $p$.
* $\beta = 2$: $q_1 = (1/2, 1/2)$, $q_2 = (2/3, 1/3)$, and the iterates converge to $p$.
* $\beta = 1/2$: $q_1 = (64/65, 1/65)$, $q_2 = q_0$, and the iterates do not converge to $p$.
-/

open Finset Filter Topology Cslib.MachineLearning.SelfPlayFineTuning

namespace CSLibExtTest.MachineLearning.SelfPlayFineTuning

/-- The data of the example. -/
noncomputable def data : Fin 2 → ℝ := ![4 / 5, 1 / 5]

/-- The start of the example. -/
noncomputable def start : Fin 2 → ℝ := ![1 / 5, 4 / 5]

/-- The data have full support. -/
theorem data_pos (y : Fin 2) : 0 < data y := by fin_cases y <;> norm_num [data]

/-- The start has full support. -/
theorem start_pos (y : Fin 2) : 0 < start y := by fin_cases y <;> norm_num [start]

/-- The data sum to one. -/
theorem data_sum : ∑ y, data y = 1 := by norm_num [data, Fin.sum_univ_two]

/-- The start sums to one. -/
theorem start_sum : ∑ y, start y = 1 := by norm_num [start, Fin.sum_univ_two]

/-- **The maximizers of the objective.** For the data $(4/5, 1/5)$ and the policy $(1/5, 4/5)$,
a reward $f$ on the two answers maximizes the objective exactly when $f(1) - f(2) = \log 16$. -/
theorem maximizers (f : Fin 2 → ℝ) :
    (∀ g, objective data start g ≤ objective data start f) ↔ f 0 - f 1 = Real.log 16 := by
  rw [(spin_step data_pos start_pos).1 f]
  have h16 : Real.log 16 = Real.log (4 / 5 / (1 / 5)) - Real.log (1 / 5 / (4 / 5)) := by
    rw [← Real.log_div (by norm_num) (by norm_num)]
    norm_num
  constructor
  · rintro ⟨c, hc⟩
    rw [hc 0, hc 1, h16]
    simp [data, start]
  · intro h
    refine ⟨f 0 - Real.log (data 0 / start 0), fun y => ?_⟩
    fin_cases y
    · simp
    · simp only [Fin.mk_one]
      rw [h16] at h
      simp only [data, start, Matrix.cons_val_zero, Matrix.cons_val_one] at h ⊢
      linarith

/-- **$\beta = 1$.** One step gives the data. -/
theorem one_step : step 1 data start = data :=
  ((spin_iterates one_ne_zero data_pos data_sum start_pos start_sum).2.2.2.2.1) rfl

/-- **$\beta = 2$, first step.** One step gives $(1/2, 1/2)$. -/
theorem two_first : step 2 data start = ![1 / 2, 1 / 2] := by
  have hw : ∀ y, data y ^ (1 / (2 : ℝ)) * start y ^ (1 - 1 / (2 : ℝ)) = 2 / 5 := by
    intro y
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
      ← Real.mul_rpow (data_pos y).le (start_pos y).le]
    have h : data y * start y = (2 / 5) ^ (2 : ℝ) := by
      rw [Real.rpow_two]
      fin_cases y <;> norm_num [data, start]
    rw [h, ← Real.rpow_mul (by norm_num)]
    norm_num
  funext y
  simp only [step, hw, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  fin_cases y <;> norm_num

/-- **$\beta = 2$, second step.** Two steps give $(2/3, 1/3)$. -/
theorem two_second : (step 2 data)^[2] start = ![2 / 3, 1 / 3] := by
  rw [Function.iterate_succ_apply', Function.iterate_one, two_first]
  set a : ℝ := (1 / 5 : ℝ) ^ (1 / (2 : ℝ)) * (1 / 2 : ℝ) ^ (1 - 1 / (2 : ℝ)) with ha
  have ha0 : 0 < a := by positivity
  have h4 : (4 : ℝ) ^ (1 / (2 : ℝ)) = 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hw0 : data 0 ^ (1 / (2 : ℝ)) * (![1 / 2, 1 / 2] : Fin 2 → ℝ) 0 ^ (1 - 1 / (2 : ℝ)) =
      2 * a := by
    simp only [data, Matrix.cons_val_zero, ha]
    rw [show (4 / 5 : ℝ) = 4 * (1 / 5) by norm_num, Real.mul_rpow (by norm_num) (by norm_num),
      h4]
    ring
  have hw1 : data 1 ^ (1 / (2 : ℝ)) * (![1 / 2, 1 / 2] : Fin 2 → ℝ) 1 ^ (1 - 1 / (2 : ℝ)) =
      a := by
    simp [data, ha]
  have hs : ∀ y, step 2 data ![1 / 2, 1 / 2] y =
      data y ^ (1 / (2 : ℝ)) * (![1 / 2, 1 / 2] : Fin 2 → ℝ) y ^ (1 - 1 / (2 : ℝ)) /
        (2 * a + a) := fun y => by
    rw [step, Fin.sum_univ_two, hw0, hw1]
  funext y
  fin_cases y
  · rw [hs, Fin.zero_eta, hw0]
    simp only [Matrix.cons_val_zero]
    field_simp
    ring
  · rw [hs, Fin.mk_one, hw1]
    simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
    field_simp
    ring

/-- **$\beta = 2$: convergence.** The iterates converge to the data. -/
theorem two_converges (y : Fin 2) :
    Tendsto (fun t => (step 2 data)^[t] start y) atTop (𝓝 (data y)) :=
  (spin_iterates two_ne_zero data_pos data_sum start_pos start_sum).2.2.1 (by norm_num) y

/-- **$\beta = 1/2$, first step.** One step gives $(64/65, 1/65)$. -/
theorem half_first : step (1 / 2) data start = ![64 / 65, 1 / 65] := by
  have e1 : (1 : ℝ) / (1 / 2) = 2 := by norm_num
  funext y
  simp only [step, e1, Real.rpow_two, Fin.sum_univ_two]
  fin_cases y <;> norm_num [data, start]

/-- **$\beta = 1/2$: two steps return to the start**, so the iterates do not converge to the
data. -/
theorem half_returns :
    (step (1 / 2) data)^[2] start = start ∧
      ∃ y, ¬ Tendsto (fun t => (step (1 / 2) data)^[t] start y) atTop (𝓝 (data y)) := by
  have h := spin_iterates (by norm_num : (1 / 2 : ℝ) ≠ 0) data_pos data_sum start_pos start_sum
  refine ⟨h.2.2.2.2.2 rfl, h.2.2.2.1 le_rfl fun he => ?_⟩
  have := congrFun he 0
  norm_num [data, start] at this

end CSLibExtTest.MachineLearning.SelfPlayFineTuning
