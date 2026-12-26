/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.DeterministicPolicyGradient
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Tests for the deterministic policy gradient theorem

* One state, actions in `ℝ`, reward `-a²`, discount `1/2`, and the policy `θ`: the value is
  `-2 θ²`, and the formula gives the derivative `-4 θ₀`.
* An action-dependent absorption: in state `0` the action `a` earns `1` and keeps the process in
  state `0` with probability `1 / (1 + a²)`, else moves it to the absorbing state `1` (reward `0`);
  discount `1/2`, start in state `0`, policy `θ`. At `θ₀ = 1` the value is `4/3`, the occupancy of
  state `0` is `2/3`, and the formula gives the derivative `2 · 2/3 · (1/2 · 4/3 · (-1/2)) = -4/9`,
  which comes only from the derivative of the transition probabilities.
-/

open Cslib.Algorithms.Lean.MarkovDecision

namespace Cslib.Algorithms.Lean.MarkovDecision.Simplex

-- The discount `1/2`.
private theorem half_nonneg : (0 : ℝ) ≤ 1 / 2 := by norm_num

-- The discount `1/2` is below `1`.
private theorem half_lt_one : (1 / 2 : ℝ) < 1 := by norm_num

/-! ### A linear-quadratic problem with one state -/

-- One state, reward `-a²`.
private noncomputable def lqMDP : MDP Unit ℝ ℝ := ⟨fun _ a ↦ -a ^ 2, fun _ _ _ ↦ 1⟩

-- It is stochastic.
private theorem lqMDP_stochastic : lqMDP.Stochastic :=
  ⟨fun _ _ _ ↦ zero_le_one, fun _ _ ↦ by simp [lqMDP]⟩

-- The value of the constant policy `θ` is `-2 θ²`.
private theorem lq_value (θ : ℝ) :
    detValue lqMDP (1 / 2) lqMDP_stochastic half_nonneg half_lt_one (fun _ ↦ θ) =
      fun _ ↦ -2 * θ ^ 2 :=
  (eq_mrpValue (detKernel_mem lqMDP_stochastic _) half_nonneg half_lt_one fun _ ↦ by
    simp [lqMDP, detKernel]; ring).symm

-- The derivative of the objective is `-4 θ₀`.
example (θ₀ : ℝ) : HasDerivAt (fun θ ↦ detObjective lqMDP_stochastic half_nonneg half_lt_one
    (fun _ ↦ 1) (fun _ ↦ θ)) (-4 * θ₀) θ₀ := by
  have hr : HasFDerivAt (fun a : ℝ ↦ -a ^ 2) ((-2 * θ₀) • ContinuousLinearMap.id ℝ ℝ) θ₀ := by
    have := HasDerivAt.hasFDerivAt (HasDerivAt.neg (hasDerivAt_pow 2 θ₀))
    convert this using 1
    ext
    simp
  have h := (hasFDerivAt_detObjective lqMDP_stochastic half_nonneg half_lt_one (fun _ ↦ 1)
    (μ := fun θ _ ↦ θ) (θ₀ := θ₀) (Dμ := fun _ ↦ ContinuousLinearMap.id ℝ ℝ)
    (Dr := fun _ ↦ (-2 * θ₀) • ContinuousLinearMap.id ℝ ℝ) (DP := fun _ _ ↦ 0)
    (fun _ ↦ hasFDerivAt_id θ₀) (fun _ ↦ hr) (fun _ _ ↦ hasFDerivAt_const 1 _)).2.hasDerivAt
  have hocc : ∀ s₀ s : Unit,
      detOccupancy lqMDP_stochastic half_nonneg half_lt_one (fun _ ↦ θ₀) s₀ s = 1 := by
    intro s₀ s
    have := sum_visitation (detKernel_mem lqMDP_stochastic (fun _ ↦ θ₀)) half_nonneg half_lt_one s₀
    simpa [detOccupancy] using this
  convert h using 1
  simp only [hocc]
  simp
  ring

/-! ### An action-dependent absorption -/

-- The probability `1 / (1 + a²)` of staying in state `0` under the action `a`.
private noncomputable def stay (a : ℝ) : ℝ := (1 + a ^ 2)⁻¹

-- State `0` earns `1` and stays with probability `stay a`, else moves to the absorbing state `1`.
private noncomputable def absorbMDP : MDP (Fin 2) ℝ ℝ :=
  ⟨fun s _ ↦ if s = 0 then 1 else 0, fun s a y ↦
    if s = 0 then (if y = 0 then stay a else 1 - stay a) else (if y = 1 then 1 else 0)⟩

-- It is stochastic.
private theorem absorbMDP_stochastic : absorbMDP.Stochastic := by
  have h0 : ∀ a, 0 ≤ stay a := fun a ↦ by unfold stay; positivity
  have h1 : ∀ a, stay a ≤ 1 := fun a ↦ inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg a])
  refine ⟨fun s a y ↦ ?_, fun s a ↦ ?_⟩
  · fin_cases s <;> fin_cases y <;> simp [absorbMDP, h0, h1]
  · fin_cases s <;> simp [absorbMDP, Fin.sum_univ_two]

-- At `θ₀ = 1` the probability of staying is `1/2`, with derivative `-1/2`.
private theorem stay_one : stay 1 = 1 / 2 := by norm_num [stay]

-- The derivative of `stay` at `1`.
private theorem hasDerivAt_stay : HasDerivAt stay (-1 / 2) 1 := by
  have h := ((hasDerivAt_pow 2 (1 : ℝ)).const_add 1).inv (by norm_num)
  convert h using 1
  · funext x; rfl
  · norm_num

-- The value of the constant policy `1` is `(4/3, 0)`.
private theorem absorb_value :
    detValue absorbMDP (1 / 2) absorbMDP_stochastic half_nonneg half_lt_one (fun _ ↦ 1) =
      ![4 / 3, 0] :=
  (eq_mrpValue (detKernel_mem absorbMDP_stochastic _) half_nonneg half_lt_one fun s ↦ by
    fin_cases s <;> simp [absorbMDP, detKernel, Fin.sum_univ_two, stay_one]; norm_num).symm

-- The occupancy of state `0` from state `0` is `2/3`.
private theorem absorb_occupancy :
    detOccupancy absorbMDP_stochastic half_nonneg half_lt_one (fun _ ↦ 1) 0 0 = 2 / 3 := by
  have hW : mrpValue (detKernel absorbMDP fun _ ↦ 1) (detKernel_mem absorbMDP_stochastic _)
      half_nonneg half_lt_one (Pi.single 0 1) = ![4 / 3, 0] :=
    (eq_mrpValue (detKernel_mem absorbMDP_stochastic _) half_nonneg half_lt_one fun s ↦ by
      fin_cases s <;> simp [absorbMDP, detKernel, Fin.sum_univ_two, stay_one]; norm_num).symm
  simp only [detOccupancy, visitation, hW]
  norm_num

-- The derivative of the objective at `θ₀ = 1`, from state `0`, is `-4/9`.
example : HasDerivAt (fun θ ↦ detObjective absorbMDP_stochastic half_nonneg half_lt_one ![1, 0]
    (fun _ ↦ θ)) (-4 / 9) 1 := by
  set DP : Fin 2 → Fin 2 → ℝ →L[ℝ] ℝ := fun s y ↦
    if s = 0 then (if y = 0 then (-1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
      else (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) else 0
  have hs : HasFDerivAt stay ((-1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) 1 := by
    convert hasDerivAt_stay.hasFDerivAt using 1
    ext; simp
  have hP : ∀ s y, HasFDerivAt (fun a ↦ absorbMDP.prob s a y) (DP s y) 1 := by
    intro s y
    fin_cases s <;> fin_cases y
    · simpa [absorbMDP, DP] using hs
    · have h1 : HasFDerivAt (fun a ↦ 1 - stay a) ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) 1 :=
        ((hasFDerivAt_const (1 : ℝ) (1 : ℝ)).sub hs).congr_fderiv (by ext; norm_num)
      simpa [absorbMDP, DP] using h1
    · simpa [absorbMDP, DP] using hasFDerivAt_const (0 : ℝ) (1 : ℝ)
    · simpa [absorbMDP, DP] using hasFDerivAt_const (1 : ℝ) (1 : ℝ)
  have h := (hasFDerivAt_detObjective absorbMDP_stochastic half_nonneg half_lt_one ![1, 0]
    (μ := fun θ _ ↦ θ) (θ₀ := 1) (Dμ := fun _ ↦ ContinuousLinearMap.id ℝ ℝ)
    (Dr := fun _ ↦ 0) (DP := DP) (fun _ ↦ hasFDerivAt_id 1)
    (fun s ↦ by simpa [absorbMDP] using hasFDerivAt_const _ _) hP).2.hasDerivAt
  convert h using 1
  rw [absorb_value]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    one_mul, zero_mul, add_zero]
  rw [absorb_occupancy]
  simp [DP]
  norm_num

end Cslib.Algorithms.Lean.MarkovDecision.Simplex
