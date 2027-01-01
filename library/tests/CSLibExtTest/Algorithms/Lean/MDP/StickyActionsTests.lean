/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.StickyActions

/-!
# Tests for planning with sticky actions

* One state with the rewards `1` and `0`, `γ = ζ = 1/2`: the values of the executed actions are
  `2` and `2/3`, as in the closed form, and the optimal value after the last action `1` is `4/3`.
* The cycle of two states with `γ = 1/2`: for `ζ = 0` the values of the executed actions are the
  optimal action values; choosing `x` in the state `0` and `y` in the state `1` is optimal for `ζ =
  0` and strictly worse at `(0, b)` for `ζ = 1/2`; the optimal values `-8/15` and `0` at the state
  `0` for `ζ = 1/2`; the value `-4` of repeating `x` for `ζ = 1`; the order of the optimal values
  for `ζ = 1` and `ζ = 1/2`.
* A list of seven actions with three changes and `ζ = 1/4`: probability `27/64`.
-/

open MeasureTheory ProbabilityTheory

open Cslib.Algorithms.Lean.MarkovDecision Cslib.Algorithms.Lean.MarkovDecision.StickyActions

namespace CSLibExtTest.Algorithms.Lean.MDP.StickyActions

/-! ### One state -/

-- One state and two actions with rewards `1` and `0`.
@[nolint docBlame]
private noncomputable def oneState : MDP Unit (Fin 2) ℝ where
  reward _ a := ![1, 0] a
  prob _ _ _ := 1

private theorem stochastic_oneState : oneState.Stochastic :=
  ⟨fun _ _ _ ↦ zero_le_one, fun _ _ ↦ by simp [oneState]⟩

-- With `γ = ζ = 1/2` the values of the executed actions are `2` and `2/3`, as the closed form
-- `q(a) = (r(a) + γ (1 - ζ) r* / (1 - γ)) / (1 - γ ζ)` with `r* = 1` gives.
example : stickyQ oneState (1 / 2) (1 / 2) stochastic_oneState (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) = fun p ↦ ![2, 2 / 3] p.2 := by
  symm
  apply eq_stickyQ_of_stickyQBellman_eq
  funext ⟨s, a⟩
  have hmax : ∀ s, qMax (fun p : Unit × Fin 2 ↦ ![(2 : ℝ), 2 / 3] p.2) s = 2 := by
    intro s
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun b _ ↦ ?_
      fin_cases b <;> norm_num
    · exact Finset.le_sup' (fun b ↦ ![(2 : ℝ), 2 / 3] b) (Finset.mem_univ 0)
  fin_cases a <;> simp [stickyQBellman, oneState, hmax] <;> norm_num

-- The optimal value after the last action `1` is `(1/2) ⋅ 2 + (1/2) ⋅ (2/3) = 4/3`.
example : optimalValue (sticky oneState (1 / 2)) (1 / 2)
    (stochastic_sticky stochastic_oneState (by norm_num) (by norm_num)) (by norm_num)
    (by norm_num) ((), 1) = 4 / 3 := by
  have hq : stickyQ oneState (1 / 2) (1 / 2) stochastic_oneState (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) = fun p ↦ ![2, 2 / 3] p.2 := by
    symm
    apply eq_stickyQ_of_stickyQBellman_eq
    funext ⟨s, a⟩
    have hmax : ∀ s, qMax (fun p : Unit × Fin 2 ↦ ![(2 : ℝ), 2 / 3] p.2) s = 2 := by
      intro s
      apply le_antisymm
      · refine Finset.sup'_le _ _ fun b _ ↦ ?_
        fin_cases b <;> norm_num
      · exact Finset.le_sup' (fun b ↦ ![(2 : ℝ), 2 / 3] b) (Finset.mem_univ 0)
    fin_cases a <;> simp [stickyQBellman, oneState, hmax] <;> norm_num
  rw [optimalValue_sticky stochastic_oneState (by norm_num) (by norm_num) (by norm_num)
    (by norm_num), hq]
  have hmax : qMax (fun p : Unit × Fin 2 ↦ ![(2 : ℝ), 2 / 3] p.2) () = 2 := by
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun b _ ↦ ?_
      fin_cases b <;> norm_num
    · exact Finset.le_sup' (fun b ↦ ![(2 : ℝ), 2 / 3] b) (Finset.mem_univ 0)
  rw [hmax]
  norm_num

/-! ### The two-state cycle -/

-- For `ζ = 0` the values of the executed actions are the optimal action values.
example : stickyQ cycleMDP (1 / 2) 0 stochastic_cycleMDP (by norm_num) (by norm_num) le_rfl
    zero_le_one = optimalQ cycleMDP (1 / 2) stochastic_cycleMDP (by norm_num) (by norm_num) := by
  apply eq_optimalQ_of_qBellman_eq
  conv_rhs => rw [← stickyQBellman_stickyQ stochastic_cycleMDP (by norm_num) (by norm_num)
    le_rfl zero_le_one]
  funext p
  simp [qBellman, qValue, stickyQBellman]

-- The first two claims of the change of the best policy: choosing `x` in the state `0` and `y` in
-- the state `1` is optimal for `ζ = 0` and strictly worse at `(0, b)` for `ζ = 1/2`; every
-- hypothesis proved.
example (b : Fin 2) :
    policyValue (sticky cycleMDP 0) (1 / 2) (stochastic_sticky stochastic_cycleMDP le_rfl
        zero_le_one) (by norm_num) (by norm_num) (fun p ↦ if p.1 = 0 then 0 else 1) =
      optimalValue (sticky cycleMDP 0) (1 / 2) (stochastic_sticky stochastic_cycleMDP le_rfl
        zero_le_one) (by norm_num) (by norm_num) ∧
    policyValue (sticky cycleMDP (1 / 2)) (1 / 2) (stochastic_sticky stochastic_cycleMDP
        (by norm_num) (by norm_num)) (by norm_num) (by norm_num)
        (fun p ↦ if p.1 = 0 then 0 else 1) (0, b) <
      optimalValue (sticky cycleMDP (1 / 2)) (1 / 2) (stochastic_sticky stochastic_cycleMDP
        (by norm_num) (by norm_num)) (by norm_num) (by norm_num) (0, b) :=
  have h := cycleMDP_best_changes (stochastic_sticky stochastic_cycleMDP le_rfl zero_le_one)
    (stochastic_sticky stochastic_cycleMDP (by norm_num) (by norm_num)) (by norm_num)
    (by norm_num) b
  ⟨h.1, h.2.1⟩

-- The optimal values at the state `0` for `ζ = 1/2`: `-8/15` after `x` and `0` after `y`.
example : optimalValue (sticky cycleMDP (1 / 2)) (1 / 2) (stochastic_sticky stochastic_cycleMDP
    (by norm_num) (by norm_num)) (by norm_num) (by norm_num) (0, 0) = -8 / 15 ∧
    optimalValue (sticky cycleMDP (1 / 2)) (1 / 2) (stochastic_sticky stochastic_cycleMDP
    (by norm_num) (by norm_num)) (by norm_num) (by norm_num) (0, 1) = 0 := by
  rw [optimalValue_sticky stochastic_cycleMDP (by norm_num) (by norm_num) (by norm_num)
    (by norm_num), optimalValue_sticky stochastic_cycleMDP (by norm_num) (by norm_num)
    (by norm_num) (by norm_num), stickyQ_cycleMDP.2]
  have hmax : qMax (fun p : Fin 2 × Fin 2 ↦ ![![(-16 / 15 : ℝ), 0], ![-124 / 15, 0]] p.1 p.2) 0 =
      0 := by
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun b _ ↦ ?_
      fin_cases b <;> norm_num
    · exact Finset.le_sup' (fun b ↦ ![![(-16 / 15 : ℝ), 0], ![-124 / 15, 0]] 0 b)
        (Finset.mem_univ 1)
  rw [hmax]
  norm_num

-- For `ζ = 1`, starting at `(0, x)`, the action `x` is repeated for ever: the value is `-4`.
example : optimalValue (sticky cycleMDP 1) (1 / 2)
    (stochastic_sticky stochastic_cycleMDP zero_le_one le_rfl) (by norm_num) (by norm_num)
    (0, 0) = -4 := by
  rw [optimalValue_sticky_one stochastic_cycleMDP (by norm_num) (by norm_num)]
  have h : ![(-4 : ℝ), -10] = policyValue cycleMDP (1 / 2) stochastic_cycleMDP (by norm_num)
      (by norm_num) (fun _ ↦ 0) := by
    apply eq_policyValue_of_policyBellman_eq
    funext s
    fin_cases s <;> simp [policyBellman, qValue, cycleMDP, Fin.sum_univ_two] <;> norm_num
  rw [← h]
  rfl

-- Stickiness never helps: the optimal values for `ζ = 1` are at most those for `ζ = 1/2`.
example : optimalValue (sticky cycleMDP 1) (1 / 2)
      (stochastic_sticky stochastic_cycleMDP zero_le_one le_rfl) (by norm_num) (by norm_num) ≤
    optimalValue (sticky cycleMDP (1 / 2)) (1 / 2)
      (stochastic_sticky stochastic_cycleMDP (by norm_num) (by norm_num)) (by norm_num)
      (by norm_num) :=
  optimalValue_sticky_le stochastic_cycleMDP (by norm_num) (by norm_num) le_rfl (by norm_num)
    (by norm_num)

/-! ### A fixed list of actions -/

-- The actions `0, 0, 1, 1, 1, 0, 0, 1`: the last action `0`, then a list of seven actions.
@[nolint docBlame]
private def list : ℕ → Fin 2 := fun t ↦ if t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 7 then 1 else 0

-- Three changes among seven actions and `ζ = 1/4`: the list is executed with probability
-- `(3/4)^3 = 27/64`.
example : (Measure.infinitePi fun _ : ℕ ↦
      bernoulliMeasure true false (⟨1 / 4, by norm_num, by norm_num⟩ : unitInterval)).real
        {c | ∀ t < 7, executed list c (t + 1) = list (t + 1)} = 27 / 64 := by
  rw [measureReal_executed_eq (by norm_num) (by norm_num)]
  have : ((Finset.range 7).filter fun t ↦ list (t + 1) ≠ list t).card = 3 := by decide
  rw [this]
  norm_num

end CSLibExtTest.Algorithms.Lean.MDP.StickyActions
